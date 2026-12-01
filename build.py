#!/usr/bin/env python3
"""Rassegna di redazione NerdPool.

Legge i feed RSS in fonti.json, raggruppa gli articoli che parlano della stessa
notizia, li assegna a una sezione e scrive docs/index.html con le prime notizie
di ogni sezione. Solo libreria standard: nessuna dipendenza da installare.

Uso:
    python build.py            genera la pagina adesso
    python build.py --orario   genera solo tra le 8 e le 22 (ora italiana)
"""
import base64
import gzip
import hashlib
import html
import json
import os
import re
import sys
import threading
import time
import urllib.error
import urllib.parse
import urllib.request
import xml.etree.ElementTree as ET
from concurrent.futures import ThreadPoolExecutor
from datetime import datetime, timedelta, timezone
from email.utils import parsedate_to_datetime
from pathlib import Path

try:  # servono solo per estrarre e cifrare i testi degli articoli
    import trafilatura
    from cryptography.hazmat.primitives import hashes, serialization
    from cryptography.hazmat.primitives.asymmetric import padding
    from cryptography.hazmat.primitives.ciphers.aead import AESGCM
except ImportError:
    trafilatura = None

QUI = Path(__file__).parent
FINESTRA_ORE = 24      # quanto indietro guardare
TOP = 5                # notizie in evidenza per sezione
ALTRE = 10             # notizie in più, nascoste dietro "altre"
ORA_INIZIO, ORA_FINE = 8, 22
UA = "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 Chrome/130 Safari/537.36"

SEZIONI = [
    ("film", "Film"),
    ("serie-tv", "Serie TV"),
    ("fumetti", "Fumetti"),
    ("videogiochi", "Videogiochi"),
    ("anime-manga", "Anime e Manga"),
    ("tecnologia", "Tecnologia"),
    ("giochi-da-tavolo", "Giochi da Tavolo"),
]

# Parole che indicano la sezione. Cercate in titolo, categorie del feed e URL.
PAROLE = {
    "film": r"movies?|films?|box office|sequel|prequel|director|theaters|theatrical|mcu|dcu|"
            r"oscars?|biopic|live-action|blockbuster|cinema",
    "serie-tv": r"tv|television|series|season \d+|seasons?|episodes?|showrunner|spinoff|spin-off|"
                r"renewed|cancell?ed|streaming|hbo|netflix|disney\+|prime video|apple tv|"
                r"paramount\+|hulu|peacock|finale|sitcom",
    "fumetti": r"comics?|comic book|graphic novel|variant|one-shot|miniseries|"
               r"marvel comics|dc comics|image comics|dark horse|boom! studios|idw|"
               r"#\d+|solicitations?|solicits|writer|artist|webtoon",
    "videogiochi": r"video ?games?|gaming|games?|playstation|ps5|ps6|xbox|nintendo|switch 2|switch|"
                   r"steam|steam deck|pc gaming|dlc|gameplay|game pass|esports|"
                   r"gta|grand theft auto|call of duty|fortnite|zelda|mario|pok[eé]mon|"
                   r"elden ring|final fantasy|resident evil|rockstar|ubisoft|capcom|"
                   r"bethesda|fromsoftware|naughty dog|remake|remaster|patch|rpg|mmo",
    "anime-manga": r"anime|manga|crunchyroll|shonen|shōnen|sh[oō]nen jump|one piece|dragon ball|"
                   r"naruto|boruto|jujutsu kaisen|demon slayer|my hero academia|"
                   r"attack on titan|chainsaw man|studio ghibli|toei|mappa|isekai|"
                   r"light novel|gundam|evangelion|bleach|berserk|sailor moon|solo leveling",
    "tecnologia": r"tech|technology|iphone|ipad|macbook|apple|google|android|pixel|samsung|galaxy|"
                  r"openai|chatgpt|gemini|anthropic|claude|ai|artificial intelligence|"
                  r"nvidia|amd|intel|gpu|cpu|chip|microsoft|windows|meta|tesla|spacex|"
                  r"smartphone|laptop|wearable|vr|headset|robot|ios \d+|macos|linux",
    "giochi-da-tavolo": r"board ?games?|tabletop|ttrpg|d&d|dungeons (?:&|and) dragons|warhammer|"
                        r"40k|magic: the gathering|mtg|pok[eé]mon tcg|trading card|tcg|"
                        r"lorcana|miniatures?|games workshop|pathfinder|kickstarter|"
                        r"card game|dice|wizards of the coast",
}
PAROLE = {k: re.compile(r"(?<![\w-])(?:" + v + r")(?![\w-])", re.I) for k, v in PAROLE.items()}

# Come le fonti chiamano le proprie categorie -> sezione NerdPool.
CATEGORIE = {
    "movies": "film", "movie": "film", "film": "film", "movie news": "film",
    "tv": "serie-tv", "television": "serie-tv", "tv news": "serie-tv", "tv shows": "serie-tv",
    "streaming": "serie-tv",
    "comics": "fumetti", "comic": "fumetti", "comic news": "fumetti", "comics news": "fumetti",
    "games": "videogiochi", "gaming": "videogiochi", "video games": "videogiochi",
    "game news": "videogiochi",
    "anime": "anime-manga", "manga": "anime-manga",
    "tech": "tecnologia", "technology": "tecnologia", "ai": "tecnologia", "gadgets": "tecnologia",
    "tabletop": "giochi-da-tavolo", "board games": "giochi-da-tavolo",
}

# Marchi che interessano di più ai lettori di NerdPool.
MARCHI = re.compile(
    r"(?<![\w-])(?:marvel|mcu|avengers|spider-man|x-men|deadpool|wolverine|fantastic four|"
    r"daredevil|dc|dcu|batman|superman|joker|wonder woman|star wars|mandalorian|jedi|"
    r"lord of the rings|tolkien|rings of power|harry potter|hogwarts|wizarding world|"
    r"game of thrones|house of the dragon|stranger things|the last of us|the witcher|"
    r"doctor who|star trek|dune|avatar|jurassic|james bond|007|godzilla|alien|predator|"
    r"the boys|invincible|one piece|dragon ball|naruto|jujutsu kaisen|demon slayer|"
    r"pok[eé]mon|zelda|mario|nintendo|switch 2|playstation|ps5|ps6|xbox|gta|"
    r"grand theft auto|call of duty|fallout|cyberpunk|elden ring|final fantasy|"
    r"resident evil|halo|god of war|assassin's creed|minecraft|fortnite|"
    r"dungeons (?:&|and) dragons|d&d|warhammer|magic: the gathering|lego|pixar|disney|"
    r"netflix|hbo|apple|iphone|openai|chatgpt|nvidia|steam)(?![\w-])", re.I)

# Parole da vera notizia.
SEGNALI = re.compile(
    r"\b(?:trailer|teaser|release date|announc\w+|confirm\w+|reveal\w+|first look|"
    r"cast(?:s|ing)?|joins|renewed|cancell?ed|delayed|box office|official\w*|"
    r"leak\w*|dies|dead at|launch\w*|unveil\w*|greenlit|in the works|sets|"
    r"acquir\w+|lawsuit|layoffs|shut(?:s|ting)? down|premiere date)\b", re.I)

# Liste, guide, offerte, recensioni e opinioni: non sono notizie da riprendere.
RUMORE = re.compile(
    r"^\s*\d+\s|\branked\b|\bbest\b|\bworst\b|\breviews?\b|\bevery\b|^why\b|^how to\b|"
    r"\bdeals?\b|black friday|cyber monday|\bsale\b|% off|\bguide\b|wordle|connections|"
    r"\bquiz\b|\brecap\b|\bexplained\b|\bopinion\b|where to watch|how to watch|"
    r"\bhands-on\b|\bcheapest\b|\bdiscount\w*\b|\bgift\w*\b|\bcoupon\b|\bpodcast\b|"
    r"\bhoroscope\b|\bthings (?:we|you)\b|\bshould\b|\bcrossword\b|\bstrands\b|"
    r"\$\d+ off|\bsave \$|\bdaily:|from the archives|things to do|^forget\b|"
    r"\bperfect\b|\bunderrated\b|\bmasterpiece\b|\bgreatest\b", re.I)

VUOTE = set("""the a an and or but of to in on for with at by from as is are was were be been it its
this that these those new his her their our your you has have had will would can could not no
after before over into out up off about than then now just more most all one two first gets get
says say said here what when who how why which while amid via per isn very still back""".split())


def ora_roma(adesso_utc=None):
    """Ora italiana senza dipendere dal database dei fusi (assente su Windows)."""
    u = adesso_utc or datetime.now(timezone.utc)

    def ultima_domenica(anno, mese):
        d = datetime(anno, mese, 31, 1, tzinfo=timezone.utc)
        return d - timedelta(days=(d.weekday() + 1) % 7)

    estate = ultima_domenica(u.year, 3) <= u < ultima_domenica(u.year, 10)
    return u + timedelta(hours=2 if estate else 1)


def scarica(fonte):
    """Restituisce (fonte, lista di voci, errore)."""
    try:
        req = urllib.request.Request(fonte["url"], headers={
            "User-Agent": UA, "Accept": "application/rss+xml, application/xml, text/xml, */*",
            "Accept-Encoding": "gzip"})
        with urllib.request.urlopen(req, timeout=25) as r:
            dati = r.read()
            if r.headers.get("Content-Encoding") == "gzip" or dati[:2] == b"\x1f\x8b":
                dati = gzip.decompress(dati)
        return fonte, leggi_feed(dati, fonte), None
    except Exception as e:  # una fonte che non risponde non deve fermare le altre
        return fonte, [], f"{type(e).__name__}: {e}"[:140]


def nudo(tag):
    return tag.rsplit("}", 1)[-1].lower()


def pulisci(testo):
    testo = re.sub(r"<[^>]+>", " ", testo or "")
    return re.sub(r"\s+", " ", html.unescape(html.unescape(testo))).strip()


def leggi_data(s):
    if not s:
        return None
    s = s.strip()
    try:
        d = parsedate_to_datetime(s)
    except Exception:
        try:
            d = datetime.fromisoformat(s.replace("Z", "+00:00"))
        except Exception:
            return None
    if d.tzinfo is None:
        d = d.replace(tzinfo=timezone.utc)
    return d.astimezone(timezone.utc)


def leggi_feed(dati, fonte):
    try:
        radice = ET.fromstring(dati.lstrip())
    except ET.ParseError:
        # Feed con prefissi non dichiarati: si tolgono i prefissi e si riprova.
        dati = re.sub(rb"<(/?)[A-Za-z0-9]+:", rb"<\1", dati)
        dati = re.sub(rb"""\s[A-Za-z0-9]+:[A-Za-z0-9]+=("[^"]*"|'[^']*')""", b"", dati)
        radice = ET.fromstring(dati.lstrip())
    voci = []
    for el in radice.iter():
        if nudo(el.tag) not in ("item", "entry"):
            continue
        v = {"titolo": "", "link": "", "data": None, "categorie": [], "sommario": "", "img": ""}
        for c in el:
            t = nudo(c.tag)
            testo = (c.text or "").strip()
            if not v["img"]:  # immagine dell'articolo, se il feed la porta
                url = ""
                if t in ("enclosure", "content", "thumbnail") and c.attrib.get("url"):
                    tipo = c.attrib.get("type", "") + c.attrib.get("medium", "")
                    if t == "thumbnail" or "image" in tipo or IMG_EST.search(c.attrib["url"]):
                        url = c.attrib["url"]
                elif t in ("description", "summary", "encoded", "content") and testo:
                    m = re.search(r"""<img[^>]+src=["'](https?://[^"']+)""", testo)
                    url = m.group(1) if m else ""
                v["img"] = html.unescape(url)
            if t == "title":
                v["titolo"] = pulisci(testo)
            elif t == "link":
                href = c.attrib.get("href")
                if href and c.attrib.get("rel", "alternate") == "alternate":
                    v["link"] = href
                elif testo and not v["link"]:
                    v["link"] = testo
            elif t in ("pubdate", "published", "date") or (t == "updated" and not v["data"]):
                v["data"] = leggi_data(testo) or v["data"]
            elif t == "category":
                cat = pulisci(testo or c.attrib.get("term", ""))
                if cat:
                    v["categorie"].append(cat)
            elif t in ("description", "summary") and not v["sommario"]:
                v["sommario"] = pulisci(testo)
        if v["titolo"] and v["link"].startswith("http") and v["data"]:
            if len(v["sommario"]) > 170:
                v["sommario"] = v["sommario"][:170].rsplit(" ", 1)[0] + "…"
            v["fonte"] = fonte["nome"]
            v["generalista"] = bool(fonte.get("generalista"))
            v["predefinita"] = fonte.get("sezione")
            voci.append(v)
    return voci


def sezione_di(v):
    punti = dict.fromkeys(PAROLE, 0.0)
    for cat in v["categorie"]:
        s = CATEGORIE.get(cat.lower().strip())
        if s:
            punti[s] += 3
    percorso = re.sub(r"[-_/]", " ", v["link"].split("//", 1)[-1].split("/", 1)[-1])
    cats = " | ".join(v["categorie"])
    for s, rx in PAROLE.items():
        punti[s] += 2 * len(set(m.lower() for m in rx.findall(v["titolo"])))
        punti[s] += 1 * min(2, len(set(m.lower() for m in rx.findall(cats))))
        punti[s] += 0.5 * min(2, len(rx.findall(percorso)))
    if v["predefinita"]:
        punti[v["predefinita"]] += 2.5
    migliore = max(punti, key=punti.get)
    return migliore if punti[migliore] >= 1 else None


def parole_chiave(titolo):
    t = re.sub(r"[’']s\b", "", titolo.lower())
    return {p for p in re.findall(r"[a-z0-9][a-z0-9&+\-]*", t) if len(p) > 2 and p not in VUOTE}


def stessa_notizia(a, b):
    comuni = len(a & b)
    if comuni < 3:
        return False
    return comuni / len(a | b) >= 0.35 or (comuni >= 4 and comuni / min(len(a), len(b)) >= 0.5)


def punteggio_voce(v, adesso):
    eta = (adesso - v["data"]).total_seconds() / 3600
    p = 3 * max(0.0, 1 - eta / FINESTRA_ORE)
    testo = v["titolo"] + " " + " ".join(v["categorie"])
    marchio = bool(MARCHI.search(testo))
    if marchio:
        p += 2
    if SEGNALI.search(v["titolo"]):
        p += 1.5
    if RUMORE.search(v["titolo"]):
        p -= 4
    if v["generalista"] and not marchio:
        p -= 2
    return p


def costruisci():
    adesso = datetime.now(timezone.utc)
    fonti = json.loads((QUI / "fonti.json").read_text(encoding="utf-8"))
    with ThreadPoolExecutor(max_workers=12) as pool:
        esiti = list(pool.map(scarica, fonti))

    voci, stato, visti = [], [], set()
    for fonte, lista, errore in esiti:
        recenti = [v for v in lista
                   if timedelta(0) <= adesso - v["data"] <= timedelta(hours=FINESTRA_ORE)]
        stato.append({"nome": fonte["nome"], "voci": len(recenti), "errore": errore})
        for v in recenti:
            if v["link"] in visti:
                continue
            visti.add(v["link"])
            v["sezione"] = sezione_di(v)
            if v["sezione"]:
                v["chiavi"] = parole_chiave(v["titolo"])
                v["punti"] = punteggio_voce(v, adesso)
                voci.append(v)

    # Raggruppa gli articoli sulla stessa notizia: più fonti = notizia più importante.
    gruppi = []
    for v in sorted(voci, key=lambda v: v["data"]):
        for g in gruppi:
            if any(stessa_notizia(v["chiavi"], altra["chiavi"]) for altra in g):
                g.append(v)
                break
        else:
            gruppi.append([v])

    per_sezione = {s: [] for s, _ in SEZIONI}
    for g in gruppi:
        principale = max(g, key=lambda v: v["punti"])
        fonti_distinte = []
        for v in sorted(g, key=lambda v: -v["punti"]):
            if v["fonte"] not in [f["nome"] for f in fonti_distinte]:
                fonti_distinte.append({"nome": v["fonte"], "link": v["link"], "img": v["img"], "titolo": v["titolo"],
                                       "id": hashlib.sha1(v["link"].encode()).hexdigest()[:16]})
        voti = {}
        for v in g:
            voti[v["sezione"]] = voti.get(v["sezione"], 0) + 1
        sezione = max(voti, key=lambda s: (voti[s], s == principale["sezione"]))
        punti = principale["punti"] + 4 * min(4, len(fonti_distinte) - 1)
        # Se il gruppo è fatto soprattutto di offerte, liste o opinioni, va in fondo.
        punti -= 12 * sum(1 for v in g if RUMORE.search(v["titolo"])) / len(g)
        per_sezione[sezione].append({
            "id": fonti_distinte[0]["id"],
            "titolo": fonti_distinte[0]["titolo"],
            "link": fonti_distinte[0]["link"],
            "sommario": principale["sommario"],
            "fonti": fonti_distinte,
            "data": int(min(v["data"] for v in g).timestamp()),
            "punti": round(punti, 2),
        })

    sezioni = []
    for slug, nome in SEZIONI:
        ordinate = sorted(per_sezione[slug], key=lambda n: -n["punti"])
        # L'importanza decide quali notizie entrano; in pagina vanno dalla più recente.
        recenti = lambda gruppo: sorted(gruppo, key=lambda n: -n["data"])
        sezioni.append({"slug": slug, "nome": nome, "top": recenti(ordinate[:TOP]),
                        "altre": recenti(ordinate[TOP:TOP + ALTRE]), "totale": len(ordinate)})
    return {"aggiornato": int(adesso.timestamp()), "sezioni": sezioni, "fonti": stato}


IMG_EST = re.compile(r"\.(jpe?g|png|webp)(\?|$)", re.I)
OG_IMG = re.compile(
    r"""<meta[^>]+(?:property|name)=["']og:image(?::secure_url)?["'][^>]*content=["']([^"']+)"""
    r"""|<meta[^>]+content=["']([^"']+)["'][^>]+(?:property|name)=["']og:image["']""", re.I)


def b64(dati):
    return base64.b64encode(dati).decode()


def scarica_pagina(url):
    req = urllib.request.Request(url, headers={
        "User-Agent": UA, "Accept": "text/html,*/*", "Accept-Encoding": "gzip",
        "Accept-Language": "en-US,en;q=0.9"})
    with urllib.request.urlopen(req, timeout=20) as r:
        dati = r.read()
        if r.headers.get("Content-Encoding") == "gzip" or dati[:2] == b"\x1f\x8b":
            dati = gzip.decompress(dati)
        return dati.decode(r.headers.get_content_charset() or "utf-8", "replace")


TRADUTTORE = "https://translate.googleapis.com/translate_a/single?client=gtx&sl=auto&tl=it&dt=t"
TURNO_TRADUTTORE = threading.Semaphore(1)   # una richiesta alla volta, per non farsi limitare
TRADUTTORE_FERMO = threading.Event()        # Google ha detto "troppe richieste": per questo giro basta


def traduci(testo):
    """Traduce in italiano con Google Traduttore, a pezzi per restare nei limiti del servizio."""
    pezzi, corrente = [], ""
    for paragrafo in testo.split("\n\n"):
        if corrente and len(corrente) + len(paragrafo) > 3500:
            pezzi.append(corrente)
            corrente = ""
        corrente += ("\n\n" if corrente else "") + paragrafo
    if corrente:
        pezzi.append(corrente)
    tradotti = []
    for pezzo in pezzi:
        req = urllib.request.Request(TRADUTTORE, data=urllib.parse.urlencode({"q": pezzo}).encode(),
                                     headers={"User-Agent": UA})
        with TURNO_TRADUTTORE:
            if TRADUTTORE_FERMO.is_set():
                raise RuntimeError("traduttore in pausa")
            try:
                with urllib.request.urlopen(req, timeout=20) as r:
                    risposta = json.loads(r.read().decode("utf-8"))
            except urllib.error.HTTPError as e:
                if e.code == 429:
                    TRADUTTORE_FERMO.set()
                raise
            time.sleep(0.6)
        tradotti.append("".join(parte[0] or "" for parte in risposta[0]))
    return "\n\n".join(tradotti)


def prepara_testo(n, pubblica, cartella):
    """Scarica l'articolo una volta sola, ne estrae il testo e lo salva cifrato.

    I testi sono di altri siti: nel repository pubblico finiscono solo cifrati,
    leggibili dalla pagina dopo l'accesso con la password di redazione.
    """
    f = cartella / (n["id"] + ".json")
    d = {}
    if f.exists():
        try:
            d = json.loads(f.read_text(encoding="utf-8"))
        except ValueError:
            d = {}
        if d.get("errore", 0) >= 2:   # sito che non si lascia leggere
            return d
        # Già fatto: si rifà solo se manca la traduzione e ci sono ancora tentativi.
        if "c" in d and (d.get("tr") or d.get("tr_errore", 0) >= 3):
            return d
    try:
        pagina = scarica_pagina(n["link"])
        m = OG_IMG.search(pagina)
        if m:
            d["img"] = html.unescape(m.group(1) or m.group(2))
        testo = trafilatura.extract(pagina, include_comments=False, include_tables=False) or ""
        if len(testo) < 300:
            raise ValueError("testo troppo corto")
        testo = "\n\n".join(riga.strip() for riga in testo[:15000].splitlines() if riga.strip())
        contenuto = {"titolo": n["titolo"], "testo": testo}
        # La traduzione si prepara qui, così sul telefono la copia è immediata e non
        # dipende dal fatto che il browser del redattore raggiunga Google Traduttore.
        try:
            contenuto["tradotto"] = traduci(n["titolo"] + "\n\n" + testo)
            d["tr"] = 1
            d.pop("tr_errore", None)
        except Exception:
            d.pop("tr", None)
            if not TRADUTTORE_FERMO.is_set():   # la pausa di Google non conta come tentativo fallito
                d["tr_errore"] = d.get("tr_errore", 0) + 1
        chiaro = json.dumps(contenuto, ensure_ascii=False).encode()
        chiave, iv = AESGCM.generate_key(256), os.urandom(12)
        oaep = padding.OAEP(mgf=padding.MGF1(hashes.SHA256()), algorithm=hashes.SHA256(), label=None)
        d.update(k=b64(pubblica.encrypt(chiave, oaep)), iv=b64(iv),
                 c=b64(AESGCM(chiave).encrypt(iv, chiaro, None)))
        d.pop("errore", None)
    except Exception:
        d["errore"] = d.get("errore", 0) + 1
    f.write_text(json.dumps(d), encoding="utf-8")
    return d


def arricchisci(dati, docs):
    """Aggiunge a ogni notizia le immagini e, se possibile, il testo cifrato."""
    notizie = [n for s in dati["sezioni"] for n in s["top"] + s["altre"]]
    cartella, esiti = docs / "testi", {}
    f_chiavi = QUI / "chiavi.json"
    if trafilatura and f_chiavi.exists():
        cartella.mkdir(exist_ok=True)
        pubblica = serialization.load_pem_public_key(
            json.loads(f_chiavi.read_text(encoding="utf-8"))["pubblica"].encode())
        with ThreadPoolExecutor(max_workers=8) as pool:
            esiti = dict(zip([n["id"] for n in notizie],
                             pool.map(lambda n: prepara_testo(n, pubblica, cartella), notizie)))
        attuali = {n["id"] for n in notizie}
        for f in cartella.glob("*.json"):
            if f.stem not in attuali:
                f.unlink()
    for n in notizie:
        d = esiti.get(n["id"], {})
        n["testo"] = "c" in d
        immagini, viste = [], set()
        candidate = [(d.get("img"), n["fonti"][0]["nome"])] + [(f.get("img"), f["nome"]) for f in n["fonti"]]
        for url, fonte in candidate:
            base = (url or "").split("?")[0]   # stessa immagine in più tagli: se ne tiene una
            if url and url.startswith("http") and base not in viste and len(immagini) < 4:
                viste.add(base)
                immagini.append({"url": url, "fonte": fonte})
        n["img"] = immagini
    for s in dati["sezioni"]:   # campi di lavoro che alla pagina non servono
        for n in s["top"] + s["altre"]:
            for f in n["fonti"]:
                f.pop("img", None)
                f.pop("titolo", None)
    return (sum(n["testo"] for n in notizie), len(notizie),
            sum(1 for n in notizie if esiti.get(n["id"], {}).get("tr")))


def main():
    if "--orario" in sys.argv and not (ORA_INIZIO <= ora_roma().hour <= ORA_FINE):
        print("Fuori orario (8-22 ora italiana): nessun aggiornamento.")
        return
    dati = costruisci()
    docs = QUI / "docs"
    docs.mkdir(exist_ok=True)
    con_testo, totale, tradotti = arricchisci(dati, docs)
    chiavi = "null"
    if (QUI / "chiavi.json").exists():
        c = json.loads((QUI / "chiavi.json").read_text(encoding="utf-8"))
        chiavi = json.dumps({"privata": c["privata"], "iv": c["iv"]})
    incorporati = json.dumps(dati, ensure_ascii=False).replace("</", "<\\/")
    pagina = (QUI / "template.html").read_text(encoding="utf-8").replace("/*DATI*/null", incorporati).replace("/*CHIAVI*/null", chiavi)
    (docs / "index.html").write_text(pagina, encoding="utf-8")
    (docs / "data.json").write_text(json.dumps(dati, ensure_ascii=False, indent=1), encoding="utf-8")
    ok = sum(1 for f in dati["fonti"] if not f["errore"])
    print(f"Testi estratti: {con_testo}/{totale}")
    print(f"Testi già tradotti: {tradotti}/{con_testo}")
    print(f"Fonti lette: {ok}/{len(dati['fonti'])}")
    for f in dati["fonti"]:
        if f["errore"]:
            print(f"  ! {f['nome']}: {f['errore']}")
    for s in dati["sezioni"]:
        print(f"{s['nome']}: {s['totale']} notizie")


if __name__ == "__main__":
    main()
