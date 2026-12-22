"""Стойка библиотеки (20.12.2026): планшет у входа с USB-сканером.

Сканируют QR книги (и билет или бейдж читателя), подтверждают на экране: выдать или принять.
Два режима: библиотекарь и самообслуживание (переключаются в настройках по служебному коду или бейджу).
Без связи страница копит действия и досылает их сама, а открывается из кэша (сервис-воркер).
Планшет входит под аккаунтом персонала; чтобы вход не истекал через 7 дней, стойка его продлевает.
Вход планшета по QR (21.12.2026): планшет без входа показывает QR, библиотекарь наводит телефон,
на котором уже вошёл в УчХаб, и нажимает «Пустить». Пароль на планшете не набирают.
Подключается в конце приложение.py.
"""
import asyncio
import hashlib
import hmac
import html
import secrets
import threading
import time
import json
import os
import re
import urllib.parse
import urllib.request
from datetime import datetime, timedelta

from fastapi import HTTPException, Request, Response
from fastapi.responses import HTMLResponse, JSONResponse, RedirectResponse

import приложение as б

ДНЕЙ_ВХОДА = 30                       # на столько продлевается вход планшета при каждом открытии стойки

ВХОД_QR_ЖИВЁТ = 300                   # QR входа действует 5 минут, планшет сам берёт новый
_ВХОДЫ: dict[str, dict] = {}           # id → {qr: хеш ключа, до, user_id, устройство, адрес, когда}

б._ТОЛЬКО_ПЕРСОНАЛ.discard("/стойка")  # без входа стойка сама показывает QR для входа


# ── Поиск книги по ISBN в интернете (21.12.2026). Open Library почти не знает русские издания,
#    поэтому сначала спрашиваем Google Books (ключ не обязателен: GOOGLE_BOOKS_KEY в secrets.env поднимает лимит),
#    потом, как раньше, Open Library. Ответы кэшируем в памяти, чтобы не тратить лимит на повторы.
_GB_КЛЮЧ = os.environ.get("GOOGLE_BOOKS_KEY", "").strip()
_ПОИСК_КЭШ: dict[str, dict] = {}
_найти_ол = б.найти_карточку


def _гугл(isbn: str, название: str) -> dict:
    q = f"isbn:{isbn}" if isbn else f"intitle:{название}"
    п = {"q": q, "maxResults": 1, "printType": "books"}
    if _GB_КЛЮЧ:
        п["key"] = _GB_КЛЮЧ
    req = urllib.request.Request("https://www.googleapis.com/books/v1/volumes?" + urllib.parse.urlencode(п),
                                 headers={"User-Agent": "biblio-uchhab/1.0 (library module)"})
    with urllib.request.urlopen(req, timeout=6) as r:
        д = json.loads(r.read().decode("utf-8", "replace"))
    if not д.get("items"):
        return {}
    в = д["items"][0].get("volumeInfo") or {}
    назв = (в.get("title") or "").strip()
    if в.get("subtitle"):
        назв += ". " + в["subtitle"].strip()
    коды = {и.get("type"): и.get("identifier", "") for и in в.get("industryIdentifiers") or []}
    год = re.search(r"\d{4}", в.get("publishedDate") or "")
    return {"название": назв, "автор": ", ".join(в.get("authors") or []),
            "isbn": isbn or коды.get("ISBN_13") or коды.get("ISBN_10", ""),
            "издательство": в.get("publisher", ""), "год": год.group(0) if год else "",
            "аннотация": (в.get("description") or "")[:1500],
            "картинка": ((в.get("imageLinks") or {}).get("thumbnail") or "").replace("http://", "https://", 1)}


def _страница(url: str) -> str:
    req = urllib.request.Request(url, headers={"User-Agent": "Mozilla/5.0 (Windows NT 10.0; Win64; x64) "
                                               "AppleWebKit/537.36 (KHTML, like Gecko) Chrome/131.0 Safari/537.36",
                                               "Accept-Language": "ru-RU,ru;q=0.9"})
    with urllib.request.urlopen(req, timeout=6) as r:
        return r.read().decode("utf-8", "replace")


def _текст(s: str) -> str:
    return re.sub(r"\s+", " ", html.unescape(s or "")).strip()


def _лабиринт(isbn: str) -> dict:
    """Поиск Лабиринта по ISBN: первая карточка в выдаче. Ничего не нашлось — выдача пустая."""
    т = _страница(f"https://www.labirint.ru/search/{isbn}/")
    н = т.find('class="search-result"')
    м = re.search(r'data-name="([^"]+)"', т[н:]) if н >= 0 else None
    if not м:
        return {}
    кусок = т[н + м.end():н + м.end() + 6000]
    з = re.search(r'title="([^"]+)"\s+class="book-img-cover"', кусок)   # «Автор - Название»
    автор = _текст(з.group(1)).split(" - ", 1)[0] if з and " - " in з.group(1) else ""
    к = re.search(r'(?:data-src|src)="(https://im[a-z]*\d*\.labirint\.ru/books/[^"]+)"', кусок)
    return {"название": _текст(м.group(1)), "автор": автор, "картинка": к.group(1) if к else ""}


def _читай_город(isbn: str) -> dict:
    т = _страница("https://www.chitai-gorod.ru/search?" + urllib.parse.urlencode({"phrase": isbn}))
    м = re.search(r'class="product-card-base__title"[^>]*>([^<]+)<', т)
    if not м:
        return {}
    а = re.search(r'class="product-card-base__subtitle"[^>]*>([^<]*)<', т[м.end():м.end() + 800])
    к = re.findall(r'https://content\.img-gorod\.ru/[^"\s?]+', т[max(0, м.start() - 4000):м.end()])
    return {"название": _текст(м.group(1)), "автор": _текст(а.group(1)) if а else "", "картинка": к[-1] if к else ""}


def _isbn_формы(isbn: str) -> list[str]:
    """Обе записи одного ISBN: 13 цифр (как в штрихкоде на обложке) и старые 10. Магазины знают книгу то так, то так."""
    ц = re.sub(r"[^0-9Xx]", "", isbn or "").upper()
    if len(ц) == 13 and ц[:3] == "978":
        я = ц[3:12]
        к = sum((10 - i) * int(д) for i, д in enumerate(я)) % 11
        return [ц, я + ("X" if (11 - к) % 11 == 10 else str((11 - к) % 11))]
    if len(ц) == 10:
        я = "978" + ц[:9]
        return [я + str((10 - sum(int(д) * (3 if i % 2 else 1) for i, д in enumerate(я)) % 10) % 10), ц]
    return [ц] if len(ц) == 13 else []


def _book24(isbn: str) -> dict:
    т = _страница("https://book24.ru/search/?" + urllib.parse.urlencode({"q": isbn}))
    м = re.search(r'data-b24-name="([^"]+)"', т)
    if not м:
        return {}
    кусок = т[м.end():м.end() + 5000]
    а = re.search(r'class="author-list__item[^"]*"[^>]*>([^<]+)<', кусок)
    и = re.search(r'data-b24-brand="([^"]+)"', т[max(0, м.start() - 1500):м.end() + 1500])
    к = {"название": re.sub(r"\s*\([^()]*#\d+\)\s*$", "", _текст(м.group(1))), "автор": _текст(а.group(1)) if а else ""}
    if и:
        к["издательство"] = _текст(и.group(1))
    к_ = re.search(r'(https://cdn\.book24\.ru/[^"\s]+?\.(?:jpe?g|png|webp))', т[max(0, м.start() - 4000):м.end() + 4000])
    к["картинка"] = к_.group(1) if к_ else ""
    return к


def _магазины(isbn: str) -> dict:
    """Русские книжные магазины по ISBN: Лабиринт, потом Читай-город, обе записи номера. Только название и автор."""
    for номер in _isbn_формы(isbn):
        for где in (_лабиринт, _читай_город, _book24):
            try:
                к = где(номер)
            except Exception:                           # noqa: BLE001 — внешний источник, молчим
                continue
            if к.get("название"):
                return к
    return {}


_ОТКУДА: dict[str, str] = {}                            # isbn → откуда карточка: гугл / магазин / ол
_ПОИСК_ЗАМОК = threading.Lock()                         # /api/найти спрашивает карточку и издание разом: искать один раз


def _найти_карточку(isbn: str = "", название: str = "") -> dict:
    with _ПОИСК_ЗАМОК:
        return _найти_карточку_без_замка(isbn, название)


def _найти_карточку_без_замка(isbn: str, название: str) -> dict:
    isbn = re.sub(r"[^0-9Xx]", "", isbn or "")
    ключ = isbn or (название or "").strip().lower()
    if not ключ:
        return {}
    if ключ in _ПОИСК_КЭШ:
        return dict(_ПОИСК_КЭШ[ключ])
    к: dict = {}
    откуда = "гугл"
    try:
        к = _гугл(isbn, название)
    except Exception:                                   # noqa: BLE001 — внешний источник, молчим
        к = {}
    if not к.get("название") and isbn:                  # Google молчит → русские магазины
        к, откуда = _магазины(isbn), "магазин"
        if к:
            к["isbn"] = isbn
    if к.get("название"):
        к["обложка"] = б.обложка_url(isbn=к.get("isbn") or isbn)
    else:
        к, откуда = _найти_ол(isbn, название), "ол"
    if к.get("название") and len(_ПОИСК_КЭШ) < 5000:
        _ПОИСК_КЭШ[ключ] = dict(к)
        _ОТКУДА[ключ] = откуда
    return к


# Год и издательство /api/найти берёт отдельно из Open Library и кладёт поверх карточки. Если карточку нашли
# не там, Open Library часто отдаёт чужое издание (у «Гарри Поттера» — финское). Тогда её год не берём.
_издание_ол = б._издание_по_isbn


def _издание_по_isbn(isbn: str) -> dict:
    ц = re.sub(r"[^0-9Xx]", "", isbn or "")
    к = _найти_карточку(ц)                              # обычно уже в кэше: /api/найти спрашивает её же
    if _ОТКУДА.get(ц) == "ол" or not к.get("название"):
        return _издание_ол(isbn)
    return {п: к[п] for п in ("год", "издательство", "аннотация") if к.get(п)}


б._издание_по_isbn = _издание_по_isbn
б.найти_карточку = _найти_карточку


def _свой(u: dict | None) -> bool:
    return bool(u) and u["роль"] in б._ПЕРСОНАЛ_РОЛИ


@б.app.get("/стойка", response_class=HTMLResponse)
async def стойка_стр(request: Request):
    u = б._пользователь(request)
    if not _свой(u):
        # 401, а не 200: сервис-воркер не запомнит экран входа вместо стойки
        return HTMLResponse(_ВХОД_HTML.replace("{{читатель}}", "1" if u else ""), status_code=401,
                            headers={"Cache-Control": "no-store"})
    return HTMLResponse(б._файл("стойка.html"), headers={"Cache-Control": "no-cache"})


@б.app.get("/стойка-qr.js")
async def стойка_qr_js():
    """Рисовалка QR (qrcode-generator, MIT, Kazuhiko Arase). Своя копия: стойке не нужен чужой сайт."""
    return Response(_QR_JS, media_type="text/javascript", headers={"Cache-Control": "public, max-age=604800"})


def _хеш(с: str) -> str:
    return hashlib.sha256(с.encode()).hexdigest()


def _устройство(request: Request) -> str:
    а = request.headers.get("user-agent", "")
    ос = next((и for к, и in (("Windows", "Windows"), ("Android", "Android"), ("iPhone", "iPhone"), ("iPad", "iPad"),
                               ("Mac OS", "Mac"), ("Linux", "Linux")) if к in а), "устройство")
    бр = next((и for к, и in (("Firefox", "Firefox"), ("Edg/", "Edge"), ("YaBrowser", "Яндекс Браузер"), ("Chrome", "Chrome"),
                               ("Safari", "Safari")) if к in а), "браузер")
    return f"{ос}, {бр}"


def _адрес(request: Request) -> str:
    return (request.headers.get("x-real-ip") or request.headers.get("x-forwarded-for", "").split(",")[0].strip()
            or (request.client.host if request.client else ""))[:45]


def _почистить() -> None:
    сейчас = time.time()
    for ид in [и for и, в in _ВХОДЫ.items() if в["до"] < сейчас]:
        _ВХОДЫ.pop(ид, None)


@б.app.post("/api/стойка/вход/новый")
async def стойка_вход_новый(request: Request):
    """Планшет без входа просит QR. Ключ из QR знает только тот, кто видит экран; id — только сам планшет."""
    _почистить()
    if len(_ВХОДЫ) > 200:
        raise HTTPException(429, "слишком много попыток входа, подождите минуту")
    ид, ключ = secrets.token_urlsafe(16), secrets.token_urlsafe(24)
    _ВХОДЫ[ид] = {"qr": _хеш(ключ), "до": time.time() + ВХОД_QR_ЖИВЁТ, "user_id": 0, "кто": "",
                  "устройство": _устройство(request), "адрес": _адрес(request),
                  "когда": datetime.now(б.ЧАСПОЯС).strftime("%H:%M")}
    return {"id": ид, "ключ": ключ, "секунд": ВХОД_QR_ЖИВЁТ}


def _по_ключу(ключ: str) -> dict | None:
    х = _хеш(str(ключ or ""))
    for в in _ВХОДЫ.values():
        if hmac.compare_digest(в["qr"], х) and в["до"] > time.time():
            return в
    return None


@б.app.get("/стойка/впустить", response_class=HTMLResponse)
async def стойка_впустить_стр(request: Request, к: str = ""):
    """Телефон библиотекаря после скана QR: кого пускаем и кнопка «Пустить»."""
    u = б._пользователь(request)
    if not _свой(u):                               # телефон ещё не вошёл: на вход и обратно сюда же
        куда = urllib.parse.quote("стойка/впустить?к=" + к, safe="")
        return RedirectResponse("../вход?куда=" + куда, status_code=303)
    в = _по_ключу(к)
    if not в or в["user_id"]:
        тело = "<h1>QR уже не действует</h1><p>На планшете QR обновляется каждые 5 минут. Наведите камеру на тот, что сейчас на экране.</p>"
    elif в.get("вид") == "ключ":
        тело = (f"<h1>Сойка просит подтвердить</h1><p class=подзаг>Стойка библиотеки</p>"
                f"<p>Вы подтверждаете действие на стойке как <b>{html.escape(u['имя'] or u['логин'])}</b>. Ваш вход на стойке не нужен и не меняется.</p>"
                f"<dl><dt>Адрес</dt><dd>{html.escape(в['адрес'])}</dd><dt>QR показан</dt><dd>в {html.escape(в['когда'])}</dd></dl>"
                f"<p class=тихо>Подтверждайте, только если стоите у стойки своей библиотеки.</p>"
                f"<div class=кн><button id=да>Подтверждаю</button><button id=нет class=второй>Это не я</button></div><p id=итог></p>")
    else:
        тело = (f"<h1>Привет! Это Сойка</h1><p class=подзаг>Стойка библиотеки</p>"
                f"<p>Если пустите, я&nbsp;буду выдавать и&nbsp;принимать книги от&nbsp;вашего имени: <b>{html.escape(u['имя'] or u['логин'])}</b>. Вход на 30 дней.</p>"
                f"<dl><dt>Устройство</dt><dd>{html.escape(в['устройство'])}</dd><dt>Адрес</dt><dd>{html.escape(в['адрес'])}</dd>"
                f"<dt>QR показан</dt><dd>в {html.escape(в['когда'])}</dd></dl>"
                f"<p class=тихо>Подтверждайте вход, только если перед вами планшет вашей библиотеки.</p>"
                f"<div class=кн><button id=да>Пустить</button><button id=нет class=второй>Это не наш планшет</button></div><p id=итог></p>")
    return HTMLResponse(_ВПУСТИТЬ_HTML.replace("{{тело}}", тело).replace("{{ключ}}", html.escape(к, quote=True)),
                        headers={"Cache-Control": "no-store", "Referrer-Policy": "no-referrer"})


@б.app.post("/api/стойка/вход/впустить")
async def стойка_вход_впустить(данные: dict, request: Request):
    u = б._персонал(request)
    в = _по_ключу(данные.get("ключ"))
    if not в or в["user_id"]:
        raise HTTPException(410, "QR уже не действует. Наведите камеру на новый.")
    if not данные.get("да"):
        в["до"] = 0                                    # «не наш планшет» — этот QR больше не сработает
        return {"ок": True, "отказ": True}
    в.update(user_id=u["id"], кто=u["имя"] or u["логин"], qr="-")
    if в.get("вид") == "ключ":
        б.записать_событие("стойка", {"название": f"ключ на стойке с телефона: {u['логин']}"}, u["логин"] or "")
        return {"ок": True, "ключ": True}
    б.записать_событие("стойка-вход", {"название": "Планшет стойки вошёл", "где": в["адрес"]}, u["логин"] or "")
    return {"ок": True}


@б.app.get("/api/стойка/вход/жду")
async def стойка_вход_жду(id: str, request: Request):
    """Планшет ждёт, пока библиотекарь нажмёт «Пустить». Ответит сразу, как нажмут, иначе через 20 секунд."""
    for _ in range(100):
        в = _ВХОДЫ.get(str(id or ""))
        if not в or в["до"] < time.time() or в.get("вид") == "ключ":
            raise HTTPException(410, "QR устарел")
        if в["user_id"]:
            _ВХОДЫ.pop(str(id), None)
            о = JSONResponse({"ок": True, "имя": в["кто"]})
            б._создать_сессию(о, request, в["user_id"], дней=ДНЕЙ_ВХОДА)
            return о
        if await request.is_disconnected():
            return {}
        await asyncio.sleep(0.2)
    return {"ждём": True}


# ── Ключ с телефона: стойка показывает QR, сотрудник (уже вошедший на телефоне) нажимает «Подтверждаю».
#    Стойка получает только имя; её собственный вход не меняется.
@б.app.post("/api/стойка/ключ/новый")
async def стойка_ключ_новый(request: Request):
    б._персонал(request)                              # просить может только сама стойка
    _почистить()
    if len(_ВХОДЫ) > 200:
        raise HTTPException(429, "слишком много запросов, подождите минуту")
    ид, ключ = secrets.token_urlsafe(16), secrets.token_urlsafe(24)
    _ВХОДЫ[ид] = {"вид": "ключ", "qr": _хеш(ключ), "до": time.time() + ВХОД_QR_ЖИВЁТ, "user_id": 0, "кто": "",
                  "устройство": _устройство(request), "адрес": _адрес(request),
                  "когда": datetime.now(б.ЧАСПОЯС).strftime("%H:%M")}
    return {"id": ид, "ключ": ключ, "секунд": ВХОД_QR_ЖИВЁТ}


@б.app.get("/api/стойка/ключ/жду")
async def стойка_ключ_жду(id: str, request: Request):
    б._персонал(request)
    for _ in range(100):
        в = _ВХОДЫ.get(str(id or ""))
        if not в or в["до"] < time.time() or в.get("вид") != "ключ":
            raise HTTPException(410, "QR устарел")
        if в["user_id"]:
            _ВХОДЫ.pop(str(id), None)
            return {"ок": True, "имя": в["кто"], "одобрение": _новое_одобрение(request, в["кто"])}
        if await request.is_disconnected():
            return {}
        await asyncio.sleep(0.2)
    return {"ждём": True}


# Сервис-воркер трогает только саму страницу стойки: есть связь — свежая, нет связи — последняя сохранённая.
_SW = r"""
const КЭШ='стойка-1';
self.addEventListener('install',e=>{ self.skipWaiting(); e.waitUntil(caches.open(КЭШ).then(c=>c.add(self.registration.scope)).catch(()=>{})); });
self.addEventListener('activate',e=>e.waitUntil(self.clients.claim()));
self.addEventListener('fetch',e=>{
  if(e.request.mode!=='navigate') return;
  e.respondWith(fetch(e.request).then(r=>{
    if(r.ok&&!r.redirected){ const к=r.clone(); caches.open(КЭШ).then(c=>c.put(e.request,к)); }
    return r;
  }).catch(()=>caches.match(e.request,{ignoreSearch:true}).then(r=>r||new Response(
    '<!doctype html><meta charset=utf-8><body style="background:#101418;color:#e8edf2;font:32px sans-serif;padding:2em">'+
    'Нет связи с сервером. Страница откроется сама, когда связь вернётся.<script>setTimeout(()=>location.reload(),30000)</script>',
    {headers:{'Content-Type':'text/html; charset=utf-8'}}))));
});
"""


@б.app.post("/api/стойка/сотрудник")
async def стойка_сотрудник(данные: dict, request: Request):
    """Запасной ключ без сканера: сотрудник вводит логин и пароль на стойке.
    Сессию стойки не меняет — только отвечает, сотрудник ли это. Те же лимиты неудач, что у обычного входа."""
    б._персонал(request)                              # спрашивать может только сама стойка (она вошла как сотрудник)
    логин = (данные.get("логин") or "").strip().lower()
    адрес = б._адрес(request)
    лимиты = [("стойка-сотр:л:" + логин[:100], 10)] + ([("стойка-сотр:ip:" + адрес, 30)] if адрес else [])
    if any(б._исчерпано(к, раз, 600) for к, раз in лимиты):
        raise HTTPException(429, "слишком много неудачных попыток — подождите 10 минут")

    def неудача(текст: str) -> HTTPException:
        for к, _ in лимиты:
            б._отметить(к, 600)
        return HTTPException(400, текст)          # не 401: стойка решила бы, что её собственный вход истёк

    with б.бд() as c:
        u = c.execute("SELECT * FROM пользователи WHERE логин=? AND активен=1", (логин,)).fetchone()
    if not u or not б.лич.проверить_пароль(данные.get("пароль") or "", u["пароль"]):
        raise неудача("неверный логин или пароль")
    if u["роль"] not in б._ПЕРСОНАЛ_РОЛИ:
        raise неудача("это не сотрудник библиотеки")
    if u["totp"]:
        код = данные.get("код") or ""
        if not (б.лич.код_верный(u["totp"], код) or б._запасной_код(u["id"], код)):
            raise неудача("нужен код из аутентификатора") if not код else неудача("неверный код из аутентификатора")
    б.записать_событие("стойка", {"название": f"ключ на стойке: {u['логин']}"}, u["логин"])
    имя = u["имя"] or u["логин"]
    return {"ок": True, "имя": имя, "одобрение": _новое_одобрение(request, имя)}


@б.app.get("/стойка-sw.js")
async def стойка_sw():
    return Response(_SW, media_type="text/javascript", headers={"Cache-Control": "no-cache"})


@б.app.post("/api/стойка/продлить")
async def стойка_продлить(request: Request, response: Response):
    """Продлить вход планшета ещё на ДНЕЙ_ВХОДА дней. Только персоналу и только текущую сессию."""
    u = б._персонал(request)
    т = request.cookies.get(б.КУКА, "")
    до = (datetime.now(б.ЧАСПОЯС) + timedelta(days=ДНЕЙ_ВХОДА)).strftime("%Y-%m-%d %H:%M:%S")
    with б.бд() as c:
        c.execute("UPDATE сессии SET истекает=? WHERE токен_хеш=? AND user_id=? AND активна=1 AND истекает<?",
                  (до, б.лич.хеш_токена(т), u["id"], до))
    путь = "/" if б._на_kratkoi(request) else "/biblio"
    response.set_cookie(б.КУКА, т, max_age=ДНЕЙ_ВХОДА * 86400, httponly=True, secure=True, samesite="lax", path=путь)
    return {"ок": True, "имя": u["имя"] or u["логин"], "роль": u["роль"], "до": до}


# ── Правила выдачи на сервере (21.12.2026). Стойка и так спрашивает библиотекаря, но решает сервер:
#    в самообслуживании должнику, при чужой брони и сверх лимита книга не выдаётся без разрешения сотрудника
#    (бейдж, пароль, телефон или служебный код стойки); в режиме библиотекаря нужна причина исключения.
#    Режим стойки хранится на сервере по её сессии; уйти из самообслуживания можно только с разрешением.
ОДОБРЕНИЕ_ЖИВЁТ = 600                  # разрешение сотрудника действует 10 минут и на одно действие
ОТМЕНА_МИНУТ = 15                      # столько же, сколько в /api/отменить
_ОДОБРЕНИЯ: dict[str, dict] = {}       # токен → {кто, до, сессия}
_схема_режима = False


def _режим_схема() -> None:
    global _схема_режима
    if _схема_режима:
        return
    with б.бд() as c:
        c.execute("CREATE TABLE IF NOT EXISTS стойка_режим (сессия TEXT PRIMARY KEY, режим TEXT NOT NULL, "
                  "лимит INTEGER NOT NULL DEFAULT 0, служебный TEXT NOT NULL DEFAULT '', когда TEXT NOT NULL)")
    _схема_режима = True


def _сессия(request: Request) -> str:
    return б.лич.хеш_токена(request.cookies.get(б.КУКА, ""))


def _режим(request: Request) -> dict | None:
    """Режим этой стойки или None, если запрос не со стойки (пульт, сканер на сайте)."""
    _режим_схема()
    with б.бд() as c:
        р = c.execute("SELECT * FROM стойка_режим WHERE сессия=?", (_сессия(request),)).fetchone()
    return dict(р) if р else None


def _новое_одобрение(request: Request, кто: str) -> str:
    сейчас = time.time()
    for т in [т for т, о in _ОДОБРЕНИЯ.items() if о["до"] < сейчас]:
        _ОДОБРЕНИЯ.pop(т, None)
    т = secrets.token_urlsafe(18)
    _ОДОБРЕНИЯ[т] = {"кто": кто, "до": сейчас + ОДОБРЕНИЕ_ЖИВЁТ, "сессия": _сессия(request)}
    return т


def _одобрено(request: Request, данные: dict, р: dict | None) -> str:
    """Кто разрешил: имя сотрудника по одноразовому токену или «служебный код». Пусто — разрешения нет."""
    т = str(данные.get("одобрение") or "")
    о = _ОДОБРЕНИЯ.get(т) if т else None
    if о and о["до"] > time.time() and hmac.compare_digest(о["сессия"], _сессия(request)):
        _ОДОБРЕНИЯ.pop(т, None)
        return о["кто"]
    код = str(данные.get("служебный") or "").strip().upper()
    if код and р and р.get("служебный") and hmac.compare_digest(_хеш(код), р["служебный"]):
        return "служебный код"
    return ""


def _читатель_выдачи(c, данные: dict) -> tuple[int | None, str]:
    """Тот же разбор читателя, что в /api/выдать, но без ошибок: нам нужно только проверить правила."""
    имя = (данные.get("читатель") or "").strip()
    try:
        if (данные.get("билет") or "").strip():
            uid = б.билет_проверить(данные["билет"].strip())
        elif re.search(r"/(билет|b|%D0%B1%D0%B8%D0%BB%D0%B5%D1%82)/", имя, re.I):
            uid = б._опознать_по_коду(имя)["id"]
        elif str(данные.get("user_id") or "").isdigit():
            uid = int(данные["user_id"])
        else:
            р = c.execute("SELECT id FROM пользователи WHERE (логин=? OR имя=?) AND активен=1", (имя.lower(), имя)).fetchall()
            uid = р[0]["id"] if len(р) == 1 else None
    except HTTPException:
        uid = None
    if uid:
        ч = c.execute("SELECT имя, логин FROM пользователи WHERE id=?", (uid,)).fetchone()
        if ч:
            имя = ч["имя"] or ч["логин"] or имя
    return uid, имя


def _нарушения(данные: dict, р: dict) -> list[str]:
    return [т for _в, _к, т in _нарушения_по_видам(данные, р)]


def _нарушения_по_видам(данные: dict, р: dict) -> list[tuple[str, str, str]]:
    """(вид, код книги, текст): вид — долг, бронь или лимит. Причину библиотекарь даёт на долг одну, на каждую чужую бронь свою."""
    коды = б._коды(данные)
    сегодня = б.теперь()[:10]
    итог = []
    with б.бд() as c:
        uid, имя = _читатель_выдачи(c, данные)
        if uid:
            кто = {"id": uid, "имя": имя, "логин": ""}
            чьё, пар = б._своё(c, кто)
            чьё_в, _ = б._своё(c, кто, "в.")
        else:
            чьё, чьё_в, пар = "(user_id IS NULL AND читатель=?)", "(в.user_id IS NULL AND в.читатель=?)", (имя,)
        на_руках = c.execute(f"SELECT к.название, в.срок FROM выдачи в JOIN книги к ON к.код=в.код "
                             f"WHERE в.возвращена IS NULL AND {чьё_в}", пар).fetchall()
        долг = [r["название"] for r in на_руках if (r["срок"] or "")[:10] < сегодня]
        if долг:
            итог.append(("долг", "", "просрочено: " + ", ".join(f"«{н}»" for н in долг[:3]) + ("…" if len(долг) > 3 else "")))
        for код in коды:
            чужие = c.execute(f"SELECT читатель FROM брони WHERE код=? AND статус='активна' AND NOT {чьё}",
                              (код, *пар)).fetchall()
            if чужие:
                итог.append(("бронь", код, f"книгу {код} ждёт по брони {чужие[0]['читатель']}"))
        if р["режим"] == "сам" and р["лимит"] and len(на_руках) + len(коды) > р["лимит"]:
            итог.append(("лимит", "", f"больше {р['лимит']} книг на руках"))
    return итог


@б.app.post("/api/выдать")
async def стойка_выдать(данные: dict, request: Request):
    u = б._персонал(request)
    р = _режим(request)
    if not р:                                         # не стойка: пульт и сканер работают как раньше
        return await б.api_выдать(данные, request)
    по_видам = _нарушения_по_видам(данные, р)
    нарушения = [т for _в, _к, т in по_видам]
    кто, причина = "", str(данные.get("причина") or "").strip()[:200]
    причины = данные.get("причины") if isinstance(данные.get("причины"), dict) else None
    if нарушения:
        if р["режим"] == "сам":
            кто = _одобрено(request, данные, р)
            if not кто:
                raise HTTPException(409, "нужно разрешение библиотекаря: " + "; ".join(нарушения))
        elif причины is not None:                    # стойка шлёт причину на каждое нарушение: на долг одну, на бронь свою
            нет = [т for в, к, т in по_видам if not str(причины.get("долг" if в == "долг" else к) or "").strip()]
            if нет:
                raise HTTPException(409, "это исключение, нужна причина: " + "; ".join(нет))
            причина = "; ".join((("долг" if в == "долг" else f"бронь {к}") + ": " + str(причины.get("долг" if в == "долг" else к)).strip()[:100])
                                for в, к, т in по_видам if в != "лимит")[:400]
            кто = u["имя"] or u["логин"]
        elif not причина:
            raise HTTPException(409, "это исключение, нужна причина: " + "; ".join(нарушения))
        else:
            кто = u["имя"] or u["логин"]
    о = await б.api_выдать(данные, request)
    if нарушения:
        б.записать_событие("стойка", {"название": "исключение при выдаче: " + "; ".join(нарушения)
                                      + f". Разрешил: {кто}" + (f". Причина: {причина}" if причина else ""),
                                      "коды": б._коды(данные)}, u["логин"] or "")
    return о


@б.app.post("/api/отменить")
async def стойка_отменить(данные: dict, request: Request):
    р = _режим(request)
    if р and р["режим"] == "сам" and not _одобрено(request, данные, р):
        raise HTTPException(409, "отменить в самообслуживании может только библиотекарь")
    return await б.api_отменить(данные, request)


# Наши /api/выдать и /api/отменить должны срабатывать раньше прежних: ставим их в начало списка.
for _путь in ("/api/отменить", "/api/выдать"):
    _р = next(r for r in reversed(б.app.router.routes) if getattr(r, "path", "") == _путь)
    б.app.router.routes.remove(_р)
    б.app.router.routes.insert(0, _р)


@б.app.get("/api/стойка/режим")
async def стойка_режим_узнать(request: Request):
    б._персонал(request)
    р = _режим(request)
    return {"режим": р["режим"] if р else "", "лимит": р["лимит"] if р else 0, "отмена_минут": ОТМЕНА_МИНУТ}


@б.app.post("/api/стойка/режим")
async def стойка_режим(данные: dict, request: Request):
    """Стойка сообщает свой режим. Войти в самообслуживание можно всегда, выйти или сменить лимит — только с разрешением."""
    u = б._персонал(request)
    новый = "сам" if данные.get("режим") == "сам" else "библиотекарь"
    лимит = max(0, min(int(данные.get("лимит") or 0), 50))
    р = _режим(request)
    if р and р["режим"] == "сам" and (новый != "сам" or лимит != р["лимит"]) and not _одобрено(request, данные, р):
        # 200, а не ошибка: стойка просто возвращается к режиму, который знает сервер
        return {"режим": р["режим"], "лимит": р["лимит"], "отказ": "нужно разрешение сотрудника", "отмена_минут": ОТМЕНА_МИНУТ}
    код = str(данные.get("служебный") or "").strip().upper()
    служ = _хеш(код) if код else (р or {}).get("служебный", "")
    with б.бд() as c:
        c.execute("INSERT INTO стойка_режим(сессия,режим,лимит,служебный,когда) VALUES(?,?,?,?,?) "
                  "ON CONFLICT(сессия) DO UPDATE SET режим=excluded.режим, лимит=excluded.лимит, "
                  "служебный=excluded.служебный, когда=excluded.когда", (_сессия(request), новый, лимит, служ, б.теперь()))
    if not р or р["режим"] != новый:
        б.записать_событие("стойка", {"название": "стойка в режиме " + ("самообслуживания" if новый == "сам" else "библиотекаря")},
                           u["логин"] or "")
    return {"режим": новый, "лимит": лимит, "отмена_минут": ОТМЕНА_МИНУТ}


@б.app.post("/api/стойка/бейдж")
async def стойка_бейдж(данные: dict, request: Request):
    """Бейдж сотрудника на экране «Позовите библиотекаря»: кто это и одноразовое разрешение."""
    б._персонал(request)
    ч = б._опознать_по_коду(str(данные.get("код") or ""))
    if ч.get("роль") not in б._ПЕРСОНАЛ_РОЛИ:
        raise HTTPException(400, "это не бейдж сотрудника")
    return {"ок": True, "имя": ч["имя"], "одобрение": _новое_одобрение(request, ч["имя"])}


# ── Принтер-котик (21.12.2026): термопринтер MXW01 печатает через плату ESP32 по Bluetooth. Стойка открыта по https,
#    до платы в локальной сети по http браузер не достучится, поэтому плата сама спрашивает сайт, есть ли что печатать.
#    Ключ платы — PRINTER_KEY в secrets.env. Пока его нет, наклейки просто копятся в очереди (час) — окна печати на стойке нет нарочно.
ПРИНТЕР_КЛЮЧ = (б.СЕК.get("PRINTER_KEY") or os.environ.get("PRINTER_KEY") or "").strip()
_принтер_видели = 0.0
_схема_печати = False


def _печать_схема() -> None:
    global _схема_печати
    if _схема_печати:
        return
    with б.бд() as c:
        c.execute("CREATE TABLE IF NOT EXISTS стойка_печать (id INTEGER PRIMARY KEY AUTOINCREMENT, код TEXT NOT NULL, "
                  "название TEXT NOT NULL DEFAULT '', ссылка TEXT NOT NULL, создано REAL NOT NULL, взято REAL NOT NULL DEFAULT 0, "
                  "готово REAL NOT NULL DEFAULT 0, кто TEXT NOT NULL DEFAULT '')")
        try:                                            # сколько раз плата уже брала задание: больше трёх не отдаём
            c.execute("ALTER TABLE стойка_печать ADD COLUMN попыток INTEGER NOT NULL DEFAULT 0")
        except Exception:                               # noqa: BLE001 — колонка уже есть
            pass
    _схема_печати = True


def _плата(ключ: str) -> None:
    if not ПРИНТЕР_КЛЮЧ or not hmac.compare_digest(str(ключ or "").encode(), ПРИНТЕР_КЛЮЧ.encode()):
        raise HTTPException(403, "неверный ключ принтера")


@б.app.get("/api/стойка/принтер")
async def стойка_принтер(request: Request):
    """Есть ли принтер-котик и давно ли плата заходила за заданиями."""
    б._персонал(request)
    _печать_схема()
    with б.бд() as c:
        ждут = c.execute("SELECT COUNT(*) n FROM стойка_печать WHERE готово=0 AND создано>?", (time.time() - 7 * 86400,)).fetchone()["n"]
    return {"есть": bool(ПРИНТЕР_КЛЮЧ), "на_связи": time.time() - _принтер_видели < 30, "ждут": ждут}


@б.app.get("/api/стойка/экземпляры")
async def стойка_экземпляры(request: Request, код: str = ""):
    """Все экземпляры того же издания, что книга с этим кодом (то же название и автор): для наклеек на уже заведённые книги."""
    б._персонал(request)
    with б.бд() as c:
        к = c.execute("SELECT название, автор, isbn FROM книги WHERE код=?", (код,)).fetchone()
        if not к:
            raise HTTPException(404, "нет такой книги")
        ряды = c.execute("SELECT код, статус FROM книги WHERE списана='' AND название=? AND автор=? ORDER BY код",
                         (к["название"], к["автор"])).fetchall()
    return {"название": к["название"], "экземпляры": [dict(r) for r in ряды]}


@б.app.post("/api/стойка/печать")
async def стойка_печать(данные: dict, request: Request):
    """Наклейки в очередь принтера-котика: по одной на код. Тот же код за минуту второй раз не ставим."""
    u = б._персонал(request)
    _печать_схема()
    коды = [str(к).strip()[:40] for к in (данные.get("коды") or []) if str(к).strip()][:50]
    сейчас, поставлено, повтор = time.time(), 0, 0
    with б.бд() as c:
        for код in коды:
            к = c.execute("SELECT название FROM книги WHERE код=?", (код,)).fetchone()
            if not к and данные.get("проба"):           # пробная наклейка из настроек стойки
                к = {"название": "Пробная наклейка"}
            if not к:
                continue
            if c.execute("SELECT 1 FROM стойка_печать WHERE код=? AND создано>?", (код, сейчас - 60)).fetchone():
                повтор += 1
                continue
            c.execute("INSERT INTO стойка_печать(код,название,ссылка,создано,кто) VALUES(?,?,?,?,?)",
                      (код, к["название"] or "", f"{б.ПУБЛ_БАЗА}/book/{urllib.parse.quote(код)}", сейчас, u["логин"] or ""))
            поставлено += 1
    return {"ок": True, "поставлено": поставлено, "повтор": повтор, "на_связи": time.time() - _принтер_видели < 30}


@б.app.get("/api/принтер/задание")
@б.app.get("/api/printer/job")           # латиницей: плате проще
async def принтер_задание(ключ: str = "", key: str = ""):
    """Плата спрашивает раз в несколько секунд. Нет работы — 204. Есть — текст в формате платы:
    qr 1 / ссылка для QR / название / код книги. Номер задания — в заголовке X-Job.
    Взятое, но не подтверждённое за 2 минуты задание отдаём снова (плата могла перезагрузиться)."""
    global _принтер_видели
    _плата(ключ or key)
    _принтер_видели = time.time()
    _печать_схема()
    сейчас = time.time()
    with б.бд() as c:
        # не подтверждённое задание отдаём ещё раз, но не больше трёх раз всего: застрявшая наклейка не должна печататься бесконечно
        з = c.execute("SELECT * FROM стойка_печать WHERE готово=0 AND взято<? AND создано>? AND попыток<3 ORDER BY id LIMIT 1",
                      (сейчас - 120, сейчас - 2 * 86400)).fetchone()
        if not з:
            return Response(status_code=204)
        c.execute("UPDATE стойка_печать SET взято=?, попыток=попыток+1 WHERE id=?", (сейчас, з["id"]))
    название = re.sub(r"\s+", " ", з["название"])[:90]
    return Response(f"qr 1\n{з['ссылка']}\n{название}\n{з['код']}\n", media_type="text/plain; charset=utf-8",
                    headers={"X-Job": str(з["id"]), "Cache-Control": "no-store"})


@б.app.post("/api/принтер/готово")
@б.app.post("/api/printer/done")
async def принтер_готово(ключ: str = "", id: int = 0, key: str = ""):
    _плата(ключ or key)
    _печать_схема()
    with б.бд() as c:
        c.execute("UPDATE стойка_печать SET готово=?, ссылка='' WHERE id=?", (time.time(), id))   # в ссылке бейджа — его токен
    return {"ок": True}


# ── Бейджи на принтере-котике (21.12.2026). Только администрация: новый бейдж отменяет прежний бейдж человека.
#    Выпуск тот же, что на странице «Бейджи» сайта (/api/бейджи/выпустить), печать — через очередь котика.
@б.app.get("/стойка/бейджи", response_class=HTMLResponse)
async def стойка_бейджи_стр(request: Request):
    u = б._пользователь(request)
    if not u:
        return RedirectResponse("../вход?куда=" + urllib.parse.quote("стойка/бейджи", safe=""), status_code=303)
    if u["роль"] not in ("владелец", "админ"):
        return HTMLResponse("<p>Печать бейджей — только для администрации.</p>", status_code=403)
    return HTMLResponse(_БЕЙДЖИ_HTML, headers={"Cache-Control": "no-store"})


@б.app.get("/api/стойка/бейджи/люди")
async def стойка_бейджи_люди(request: Request, q: str = ""):
    б._админ(request)
    q = q.strip()
    if len(q) < 2:
        return []
    with б.бд() as c:                                  # lower() в SQLite не знает кириллицу — сравниваем в Python
        ряды = c.execute("SELECT id, имя, логин, группа, роль FROM пользователи WHERE активен=1 ORDER BY имя").fetchall()
    q = q.casefold()
    return [dict(r) for r in ряды if q in (r["имя"] or "").casefold() or q in (r["логин"] or "").casefold()][:20]


_РОЛИ_РУС = {"владелец": "администрация", "админ": "администрация", "библиотекарь": "библиотекарь",
             "помощник": "помощник библиотеки", "читатель": "читатель"}


@б.app.post("/api/стойка/бейджи/печать")
async def стойка_бейджи_печать(данные: dict, request: Request):
    """Выпустить новые бейджи (прежние перестают действовать) и поставить их в очередь котика."""
    б._админ(request)
    _печать_схема()
    о = await б.api_бейджи_выпустить({"ids": данные.get("ids") or []}, request)
    сейчас = time.time()
    with б.бд() as c:
        for бдж in о["бейджи"]:
            ч = c.execute("SELECT имя, логин, группа, роль FROM пользователи WHERE id=?", (бдж["id"],)).fetchone()
            кто = " · ".join(х for х in ((ч["имя"] or ч["логин"]), ч["группа"] or _РОЛИ_РУС.get(ч["роль"], "")) if х)
            c.execute("INSERT INTO стойка_печать(код,название,ссылка,создано,кто) VALUES(?,?,?,?,?)",
                      (f"БЕЙДЖ №{бдж['номер']}", кто, бдж["ссылка"], сейчас, "бейдж"))
    return {"ок": True, "напечатано": len(о["бейджи"]), "на_связи": time.time() - _принтер_видели < 30}



# ── Обложки (21.12.2026): планшет в киоске открывает только uchhab.ru, поэтому чужие картинки ему не показать.
#    Сервер сам скачивает обложку (Google Books, Лабиринт, Читай-город, Book24, Open Library) и кладёт в свою таблицу
#    обложек, как снимок с камеры. В книге остаётся своя ссылка «обложка/…». Старым книгам с ISBN — фоном, по одной.
_ОБЛОЖКИ_ХОСТЫ = re.compile(r"https://(books\.google\.com|books\.googleusercontent\.com|[a-z0-9-]+\.googleusercontent\.com|"
                            r"im[a-z]*\d*\.labirint\.ru|content\.img-gorod\.ru|cdn\.book24\.ru|covers\.openlibrary\.org)/")
_ОБЛОЖКА_МАКС = 1_000_000


def _скачать_картинку(url: str) -> str:
    """Картинка по адресу из разрешённых магазинов → data:… или пусто. Только JPG, PNG, WEBP и не больше мегабайта."""
    if not url or not _ОБЛОЖКИ_ХОСТЫ.match(url):
        return ""
    req = urllib.request.Request(url, headers={"User-Agent": "Mozilla/5.0 (Windows NT 10.0; Win64; x64) Chrome/131.0 Safari/537.36"})
    try:
        with urllib.request.urlopen(req, timeout=8) as r:
            д = r.read(_ОБЛОЖКА_МАКС + 1)
    except Exception:                                   # noqa: BLE001 — внешний источник, молчим
        return ""
    if len(д) > _ОБЛОЖКА_МАКС or len(д) < 1500:          # заглушки «нет обложки» обычно крошечные
        return ""
    тип = ("jpeg" if д[:3] == b"\xff\xd8\xff" else "png" if д[:8] == b"\x89PNG\r\n\x1a\n"
           else "webp" if д[:4] == b"RIFF" and д[8:12] == b"WEBP" else "")
    if not тип:
        return ""
    import base64
    return f"data:image/{тип};base64," + base64.b64encode(д).decode()


def _обложка_для(isbn: str, подсказка: str = "") -> str:
    """Найти и скачать обложку по ISBN: сначала то, что уже нашёл поиск, потом магазины, потом Open Library."""
    isbn = re.sub(r"[^0-9Xx]", "", isbn or "")
    пробовали = set()
    def взять(url: str) -> str:
        if not url or url in пробовали:
            return ""
        пробовали.add(url)
        return _скачать_картинку(url)
    к = dict(_ПОИСК_КЭШ.get(isbn) or {}) if isbn else {}
    for url in (подсказка, к.get("картинка", "")):
        д = взять(url)
        if д:
            return д
    if not isbn:
        return ""
    try:
        д = взять(_гугл(isbn, "").get("картинка", ""))
        if д:
            return д
    except Exception:                                   # noqa: BLE001
        pass
    for номер in _isbn_формы(isbn):
        for где in (_лабиринт, _читай_город, _book24):
            try:
                д = взять(где(номер).get("картинка", ""))
            except Exception:                           # noqa: BLE001
                continue
            if д:
                return д
    return взять(f"https://covers.openlibrary.org/b/isbn/{isbn}-M.jpg?default=false")


from starlette.concurrency import run_in_threadpool as _в_потоке   # noqa: E402


@б.app.post("/api/добавить")
async def стойка_добавить(данные: dict, request: Request):
    об = str(данные.get("обложка") or "").strip()
    isbn = str(данные.get("isbn") or "").strip()
    if isbn and not (об.startswith("data:") or (об.startswith("обложка/") and not об.startswith("обложка/ol"))):   # обложка/ol-… — лишь копия Open Library, ищем лучше
        try:
            д = await _в_потоке(_обложка_для, isbn, об if об.startswith("https://") else "")
        except Exception:                               # noqa: BLE001 — без обложки книгу всё равно заводим
            д = ""
        if д:
            данные = {**данные, "обложка": д}
    return await б.api_добавить(данные, request)


_р = next(r for r in reversed(б.app.router.routes) if getattr(r, "path", "") == "/api/добавить")
б.app.router.routes.remove(_р)
б.app.router.routes.insert(0, _р)


def _обложки_фоном() -> None:
    """Раз в сутки: книгам с ISBN без своей обложки ищем её. Не больше одной книги в 5 секунд; неудачные — раз в 30 дней."""
    time.sleep(90)
    while True:
        try:
            with б.бд() as c:
                c.execute("CREATE TABLE IF NOT EXISTS стойка_обложки_проба (isbn TEXT PRIMARY KEY, когда REAL NOT NULL)")
                isbns = [r["isbn"] for r in c.execute(
                    "SELECT DISTINCT isbn FROM книги WHERE isbn<>'' AND (обложка='' OR обложка LIKE 'https://%' OR обложка LIKE 'обложка/ol%') "
                    "AND isbn NOT IN (SELECT isbn FROM стойка_обложки_проба WHERE когда>?) LIMIT 300",
                    (time.time() - 30 * 86400,)).fetchall()]
            for isbn in isbns:
                д = _обложка_для(isbn)
                with б.бд() as c:
                    c.execute("INSERT OR REPLACE INTO стойка_обложки_проба(isbn, когда) VALUES(?,?)", (isbn, time.time()))
                    if д:
                        ссылка = б._обложка_из(c, д)
                        c.execute("UPDATE книги SET обложка=? WHERE isbn=? AND (обложка='' OR обложка LIKE 'https://%' OR обложка LIKE 'обложка/ol%')", (ссылка, isbn))
                time.sleep(5)
        except Exception:                               # noqa: BLE001 — фон не должен ронять сайт
            pass
        time.sleep(86400)


if os.environ.get("STOIKA_NO_COVERS") != "1":
    threading.Thread(target=_обложки_фоном, daemon=True, name="обложки").start()


# ── «Позвать библиотекаря» (21.12.2026): стойка шлёт вызов, он попадает в «Последние дела» на пульте
#    и на страницу /стойка/вызовы для телефона сотрудника (пищит, показывает, что на экране стойки).
_схема_вызовов = False


def _вызовы_схема() -> None:
    global _схема_вызовов
    if _схема_вызовов:
        return
    with б.бд() as c:
        c.execute("CREATE TABLE IF NOT EXISTS стойка_вызов (id INTEGER PRIMARY KEY AUTOINCREMENT, сессия TEXT NOT NULL, "
                  "когда REAL NOT NULL, что TEXT NOT NULL DEFAULT '', стойка TEXT NOT NULL DEFAULT '', "
                  "принят REAL NOT NULL DEFAULT 0, кто TEXT NOT NULL DEFAULT '', снят REAL NOT NULL DEFAULT 0)")
    _схема_вызовов = True


@б.app.post("/api/стойка/помощь")
async def стойка_помощь(данные: dict, request: Request):
    """Читатель нажал «Позвать библиотекаря». Повторное нажатие в течение 10 минут — тот же вызов."""
    u = б._персонал(request)
    _вызовы_схема()
    сес, сейчас = _сессия(request), time.time()
    что = str(данные.get("что") or "").strip()[:200]
    р = _режим(request) or {}
    стойка = ("самообслуживание" if р.get("режим") == "сам" else "стойка") + f" · {u['имя'] or u['логин']}"
    with б.бд() as c:
        был = c.execute("SELECT id FROM стойка_вызов WHERE сессия=? AND снят=0 AND принят=0 AND когда>? ORDER BY id DESC LIMIT 1",
                        (сес, сейчас - 600)).fetchone()
        if был:
            c.execute("UPDATE стойка_вызов SET что=? WHERE id=?", (что or "", был["id"]))
            return {"ок": True, "id": был["id"]}
        c.execute("INSERT INTO стойка_вызов(сессия,когда,что,стойка) VALUES(?,?,?,?)", (сес, сейчас, что, стойка))
        ид = c.execute("SELECT last_insert_rowid() i").fetchone()["i"]
    б.записать_событие("стойка", {"название": "На стойке зовут библиотекаря" + (f": {что}" if что else "")}, u["логин"] or "")
    return {"ок": True, "id": ид}


@б.app.get("/api/стойка/помощь")
async def стойка_помощь_узнать(request: Request, id: int = 0):
    б._персонал(request)
    _вызовы_схема()
    with б.бд() as c:
        в = c.execute("SELECT принят, кто, снят FROM стойка_вызов WHERE id=? AND сессия=?", (id, _сессия(request))).fetchone()
    if not в:
        raise HTTPException(404, "нет такого вызова")
    return {"принят": bool(в["принят"]), "кто": в["кто"], "снят": bool(в["снят"])}


@б.app.post("/api/стойка/помощь/снять")
async def стойка_помощь_снять(данные: dict, request: Request):
    """Читатель разобрался сам (или ушёл): вызов снимается."""
    б._персонал(request)
    _вызовы_схема()
    with б.бд() as c:
        c.execute("UPDATE стойка_вызов SET снят=? WHERE id=? AND сессия=? AND снят=0", (time.time(), int(данные.get("id") or 0), _сессия(request)))
    return {"ок": True}


@б.app.get("/api/стойка/вызовы")
async def стойка_вызовы(request: Request):
    """Для телефона сотрудника: открытые вызовы, отложенные брони и исключения за сегодня."""
    б._персонал(request)
    _вызовы_схема()
    сейчас, сегодня = time.time(), б.теперь()[:10]
    with б.бд() as c:
        вызовы = [dict(r) for r in c.execute(
            "SELECT id, когда, что, стойка, принят, кто FROM стойка_вызов WHERE снят=0 AND когда>? ORDER BY id DESC LIMIT 20",
            (сейчас - 3600,)).fetchall()]
        брони = [dict(r) for r in c.execute(
            "SELECT б.код, б.читатель, б.создана, к.название FROM брони б JOIN книги к ON к.код=б.код "
            "WHERE б.статус='активна' AND к.статус='на полке' ORDER BY б.создана LIMIT 50").fetchall()]
        искл = []
        for r in c.execute("SELECT при, данные, кто FROM события WHERE вид='стойка' AND при>=? ORDER BY id DESC LIMIT 50", (сегодня,)).fetchall():
            try:
                д = json.loads(r["данные"] or "{}")
            except ValueError:
                continue
            if str(д.get("название", "")).startswith("исключение"):
                искл.append({"при": r["при"], "что": д["название"], "кто": r["кто"]})
    for в in вызовы:
        в["минут"] = int((сейчас - в.pop("когда")) // 60)
        в["принят"] = bool(в["принят"])
    return {"вызовы": вызовы, "брони": брони, "исключения": искл}


@б.app.post("/api/стойка/вызовы/принять")
async def стойка_вызов_принять(данные: dict, request: Request):
    u = б._персонал(request)
    _вызовы_схема()
    with б.бд() as c:
        c.execute("UPDATE стойка_вызов SET принят=?, кто=? WHERE id=? AND принят=0", (time.time(), u["имя"] or u["логин"], int(данные.get("id") or 0)))
    return {"ок": True}


@б.app.get("/стойка/вызовы", response_class=HTMLResponse)
async def стойка_вызовы_стр(request: Request):
    u = б._пользователь(request)
    if not u:
        return RedirectResponse("../вход?куда=" + urllib.parse.quote("стойка/вызовы", safe=""), status_code=303)
    if not _свой(u):
        return HTMLResponse("<p>Страница для сотрудников библиотеки.</p>", status_code=403)
    return HTMLResponse(_ВЫЗОВЫ_HTML, headers={"Cache-Control": "no-store"})


@б.app.get("/api/стойка/сводка")
async def стойка_сводка(request: Request):
    """Полоска на главном экране стойки у библиотекаря: что отложено, кто просрочил, кто зовёт.
    В самообслуживании пусто: там чужие фамилии видны всем."""
    б._персонал(request)
    р = _режим(request)
    if р and р["режим"] == "сам":
        return {"отложено": [], "ждут": [], "просрочено": [], "зовут": []}
    _вызовы_схема()
    сегодня = б.теперь()[:10]
    with б.бд() as c:
        брони = [dict(r) for r in c.execute(
            "SELECT б.код, б.читатель, б.user_id, б.создана, к.название, к.автор, к.статус FROM брони б JOIN книги к ON к.код=б.код "
            "WHERE б.статус='активна' ORDER BY б.создана LIMIT 200").fetchall()]
        у_кого = {r["код"]: dict(r) for r in c.execute(
            "SELECT код, читатель, срок FROM выдачи WHERE возвращена IS NULL AND код IN (SELECT код FROM брони WHERE статус='активна')").fetchall()}
        просрочено = [dict(r) for r in c.execute(
            "SELECT в.код, в.читатель, в.user_id, в.срок, к.название, п.группа FROM выдачи в JOIN книги к ON к.код=в.код "
            "LEFT JOIN пользователи п ON п.id=в.user_id WHERE в.возвращена IS NULL AND в.срок < ? ORDER BY в.срок LIMIT 200",
            (сегодня,)).fetchall()]
        зовут = [dict(r) for r in c.execute(
            "SELECT id, когда, что, стойка, принят, кто FROM стойка_вызов WHERE снят=0 AND принят=0 AND когда>? ORDER BY id DESC LIMIT 20",
            (time.time() - 3600,)).fetchall()]
    сег = datetime.strptime(сегодня, "%Y-%m-%d")
    for п in просрочено:
        try:
            п["дней"] = (сег - datetime.strptime(п["срок"][:10], "%Y-%m-%d")).days
        except ValueError:
            п["дней"] = 0
    for в in зовут:
        в["минут"] = int((time.time() - в.pop("когда")) // 60)
    отложено = [б_ for б_ in брони if б_["статус"] == "на полке"]
    ждут = [{**б_, "у_кого": у_кого.get(б_["код"], {}).get("читатель", ""), "срок": у_кого.get(б_["код"], {}).get("срок", "")}
            for б_ in брони if б_["статус"] != "на полке"]
    return {"отложено": отложено, "ждут": ждут, "просрочено": просрочено, "зовут": зовут}


@б.app.post("/api/продлить")
async def стойка_продлить_книги(данные: dict, request: Request):
    """На стойке не продлеваем книгу, которую ждут по брони, а в самообслуживании ещё и просроченную без библиотекаря."""
    б._персонал(request)
    р = _режим(request)
    if р:
        коды, сегодня = б._коды(данные), б.теперь()[:10]
        with б.бд() as c:
            for код in коды:
                в = c.execute("SELECT в.user_id, в.читатель, в.срок, к.название FROM выдачи в JOIN книги к ON к.код=в.код "
                              "WHERE в.код=? AND в.возвращена IS NULL ORDER BY в.id DESC LIMIT 1", (код,)).fetchone()
                if not в:
                    continue
                if c.execute("SELECT 1 FROM брони WHERE код=? AND статус='активна' AND NOT (COALESCE(user_id,0)=? AND (user_id IS NOT NULL OR читатель=?))",
                             (код, в["user_id"] or 0, в["читатель"])).fetchone():
                    raise HTTPException(409, f"«{в['название']}» ждут по брони, продлить нельзя: сдайте её, пожалуйста")
                if р["режим"] == "сам" and (в["срок"] or "")[:10] < сегодня and not _одобрено(request, данные, р):
                    raise HTTPException(409, f"срок «{в['название']}» уже вышел: продлить может только библиотекарь")
    return await б.api_продлить(данные, request)


_р = next(r for r in reversed(б.app.router.routes) if getattr(r, "path", "") == "/api/продлить")
б.app.router.routes.remove(_р)
б.app.router.routes.insert(0, _р)


@б.app.post("/api/вернуть")
async def стойка_вернуть(данные: dict, request: Request):
    """На стойке книгу, которая и так на полке, «возвратом» не принимаем: это лишняя запись в журнале и путаница."""
    б._персонал(request)
    когда = _когда_сдали(данные)
    if когда:
        return await _вернуть_из_очереди(данные, request, когда)
    if _режим(request):
        коды = б._коды(данные)
        with б.бд() as c:
            for код in коды:
                к = c.execute("SELECT название, статус FROM книги WHERE код=?", (код,)).fetchone()
                if к and к["статус"] == "на полке":
                    raise HTTPException(409, f"«{к['название']}» уже в библиотеке, сдавать не нужно" + (f" ({код})" if len(коды) > 1 else ""))
    return await б.api_вернуть(данные, request)



def _когда_сдали(данные: dict) -> str:
    """Возврат, который стойка копила без связи, приходит с «когда» (мс): тогда книгу на самом деле и сдали.
    Будущее и старше 30 дней не принимаем — считаем, что сдали сейчас."""
    try:
        т = float(данные.get("когда") or 0) / 1000
    except (TypeError, ValueError):
        return ""
    if not т or т > time.time() + 60 or т < time.time() - 30 * 86400 or time.time() - т < 60:
        return ""
    return datetime.fromtimestamp(т, б.ЧАСПОЯС).strftime("%Y-%m-%d %H:%M:%S")


async def _вернуть_из_очереди(данные: dict, request: Request, когда: str):
    """Досылаем возврат, сделанный без связи. Закрываем только ту выдачу, что была открыта в момент сдачи:
    если книгу с тех пор уже приняли и выдали другому (например, на пульте), чужую выдачу не трогаем."""
    коды, брать, пропущены = б._коды(данные), [], []
    with б.бд() as c:
        for код in коды:
            в = c.execute("SELECT в.id, в.выдана, к.название, к.статус FROM выдачи в JOIN книги к ON к.код=в.код "
                          "WHERE в.код=? AND в.возвращена IS NULL ORDER BY в.id DESC LIMIT 1", (код,)).fetchone()
            if в and (в["выдана"] or "") <= когда:
                брать.append(код)
            else:
                к = c.execute("SELECT название FROM книги WHERE код=?", (код,)).fetchone()
                пропущены.append({"код": код, "название": к["название"] if к else "",
                                  "почему": "её уже выдали снова после сдачи" if в else "её уже приняли раньше"})
    if not брать:
        return {"ок": True, "ждут": [], "пропущены": пропущены, "отмена": None}
    о = await б.api_вернуть({**данные, "коды": брать}, request)
    ид = [в["выдача"] for в in (о.get("отмена") or {}).get("возвраты", []) if в.get("выдача")]
    if ид:
        with б.бд() as c:                               # в учёте — день и время, когда книгу реально сдали
            c.execute(f"UPDATE выдачи SET возвращена=? WHERE id IN ({','.join('?' * len(ид))})", (когда, *ид))
    return {**о, "пропущены": пропущены, "отмена": None}     # досланное без связи отменять со стойки уже поздно


_р = next(r for r in reversed(б.app.router.routes) if getattr(r, "path", "") == "/api/вернуть")
б.app.router.routes.remove(_р)
б.app.router.routes.insert(0, _р)


# ── Политика для окна на экране входа (22.12.2026): /privacy ведёт на другой домен, а в окно стойки чужой сайт не открываем.
#    Сервер сам берёт текст политики (по тому же адресу, куда ведёт /privacy) и отдаёт его со своего адреса, простой страницей.
_ПОЛИТИКА = {"когда": 0.0, "html": ""}


def _политика_текст() -> str:
    if _ПОЛИТИКА["html"] and time.time() - _ПОЛИТИКА["когда"] < 86400:
        return _ПОЛИТИКА["html"]
    т = ""
    for адрес in (f"{б.ПУБЛ_БАЗА.split('/biblio')[0]}/privacy", "https://vrz-rasp.ru/privacy"):
        try:
            т = _страница(адрес)
            if len(т) > 500:
                break
        except Exception:                               # noqa: BLE001 — источник может не ответить
            т = ""
    if not т:
        return _ПОЛИТИКА["html"]
    т = re.sub(r"(?is)<(script|style|noscript|svg|nav|header|footer|form|iframe)\b.*?</\1>", " ", т)
    м = re.search(r"(?is)<main\b[^>]*>(.*?)</main>", т) or re.search(r"(?is)<body\b[^>]*>(.*)</body>", т)
    тело = м.group(1) if м else т
    части = []
    for тег, внутри in re.findall(r"(?is)<(h1|h2|h3|p|li)\b[^>]*>(.*?)</\1>", тело):
        текст = _текст(re.sub(r"(?s)<[^>]+>", " ", внутри))
        if текст:
            части.append(f"<{тег.lower()}>{html.escape(текст)}</{тег.lower()}>")
    if len(части) < 3:
        return _ПОЛИТИКА["html"]
    _ПОЛИТИКА.update(когда=time.time(), html=re.sub(r"((?:<li>.*?</li>\n?)+)", r"<ul>\1</ul>", "\n".join(части)))
    return _ПОЛИТИКА["html"]


@б.app.get("/стойка/политика", response_class=HTMLResponse)
async def стойка_политика():
    from starlette.concurrency import run_in_threadpool
    тело = await run_in_threadpool(_политика_текст)
    if not тело:
        тело = ("<h1>Политика конфиденциальности</h1><p>Сейчас текст политики не загрузился. Он опубликован на сайте "
                "vrz-rasp.ru в разделе «Политика конфиденциальности». Спросите библиотекаря, если нужен печатный экземпляр.</p>")
    return HTMLResponse('<!doctype html><html lang="ru"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1">'
                        '<title>Политика конфиденциальности</title><style>body{font:18px/1.55 system-ui,sans-serif;max-width:760px;margin:0 auto;padding:28px 24px 60px;color:#101315;background:#fff}'
                        'h1{font-weight:400;font-size:30px;line-height:1.15}h2{font-weight:500;font-size:22px;margin-top:28px}h3{font-size:19px}li{margin:4px 0}</style></head><body>'
                        + тело + "</body></html>", headers={"Cache-Control": "no-cache"})


_ВЫЗОВЫ_HTML = r"""<!doctype html><html lang="ru"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1">
<title>Стойка зовёт</title><style>
:root{color-scheme:light dark;--bg:#F6F5F1;--fg:#101315;--card:#fff;--hair:#0001;--acc:#2F5BFF;--red:#D9343A;--ok:#1F8A5B}
@media (prefers-color-scheme:dark){:root{--bg:#0E1113;--fg:#ECE9E2;--card:#181C1F;--hair:#fff1}}
*{box-sizing:border-box}body{margin:0;font:17px/1.4 system-ui,sans-serif;background:var(--bg);color:var(--fg);padding:18px;max-width:640px;margin:auto}
h1{font-weight:400;font-size:26px;margin:4px 0 14px}h2{font-weight:500;font-size:15px;text-transform:uppercase;letter-spacing:.06em;opacity:.6;margin:22px 0 8px}
.к{background:var(--card);border-radius:16px;padding:14px 16px;margin:8px 0;box-shadow:inset 0 0 0 1px var(--hair)}
.к.зов{box-shadow:inset 0 0 0 2px var(--red)}.к b{font-weight:600}.м{opacity:.65;font-size:14px}
button{font:inherit;border:0;border-radius:12px;padding:12px 18px;background:var(--acc);color:#fff;margin-top:10px;width:100%}
.пусто{opacity:.55}#звук{background:transparent;color:var(--acc);box-shadow:inset 0 0 0 1px var(--acc)}
</style></head><body>
<h1>Стойка зовёт</h1>
<button id="звук" type="button">Включить звук вызова</button>
<h2>Вызовы</h2><div id="вызовы"><p class="пусто">Пока никто не зовёт.</p></div>
<h2>Отложены по брони, лежат на полке</h2><div id="брони"></div>
<h2>Исключения сегодня</h2><div id="искл"></div>
<script>
(()=>{
const э=s=>String(s==null?'':s).replace(/[&<>"']/g,c=>({'&':'&amp;','<':'&lt;','>':'&gt;','"':'&quot;',"'":'&#39;'}[c]));
let звук=false, ак=null, знаем=new Set(), первый=true;
document.getElementById('звук').addEventListener('click',e=>{ звук=true; ак=ак||new (window.AudioContext||window.webkitAudioContext)(); пик(); e.target.textContent='Звук включён'; });
function пик(){ if(!звук||!ак) return; [0,.35].forEach(т=>{ const о=ак.createOscillator(), г=ак.createGain(); о.frequency.value=880; о.connect(г); г.connect(ак.destination);
  г.gain.setValueAtTime(.25,ак.currentTime+т); г.gain.exponentialRampToValueAtTime(.001,ак.currentTime+т+.3); о.start(ак.currentTime+т); о.stop(ак.currentTime+т+.3); }); }
async function обновить(){
  let д; try{ const r=await fetch('../api/стойка/вызовы',{credentials:'same-origin',cache:'no-store'}); if(!r.ok) throw 0; д=await r.json(); }catch(_){ return; }
  const нов=д.вызовы.filter(в=>!в.принят&&!знаем.has(в.id)); д.вызовы.forEach(в=>знаем.add(в.id));
  if(нов.length&&!первый){ пик(); if(navigator.vibrate) navigator.vibrate([300,150,300]); }
  первый=false;
  document.title=д.вызовы.some(в=>!в.принят)?'● Стойка зовёт':'Стойка зовёт';
  document.getElementById('вызовы').innerHTML=д.вызовы.length?д.вызовы.map(в=>'<div class="к'+(в.принят?'':' зов')+'"><b>'+э(в.стойка)+'</b> <span class="м">'+(в.минут?в.минут+' мин назад':'только что')+'</span>'+
    (в.что?'<div>На экране: '+э(в.что)+'</div>':'')+(в.принят?'<div class="м">Идёт: '+э(в.кто)+'</div>':'<button type="button" data-ид="'+в.id+'">Иду</button>')+'</div>').join(''):'<p class="пусто">Пока никто не зовёт.</p>';
  document.getElementById('брони').innerHTML=д.брони.length?д.брони.map(б=>'<div class="к"><b>«'+э(б.название)+'»</b> <span class="м">'+э(б.код)+'</span><div>Ждёт: '+э(б.читатель)+'</div></div>').join(''):'<p class="пусто">Нет.</p>';
  document.getElementById('искл').innerHTML=д.исключения.length?д.исключения.map(и=>'<div class="к"><span class="м">'+э(String(и.при).slice(11,16))+'</span> '+э(и.что.replace(/^исключение при выдаче: /,''))+'</div>').join(''):'<p class="пусто">Не было.</p>';
}
document.addEventListener('click',async e=>{ const б=e.target.closest('[data-ид]'); if(!б) return; б.disabled=true;
  await fetch('../api/стойка/вызовы/принять',{method:'POST',credentials:'same-origin',headers:{'Content-Type':'application/json'},body:JSON.stringify({id:+б.dataset.ид})}).catch(()=>{}); обновить(); });
обновить(); setInterval(обновить,5000);
})();
</script></body></html>"""


_БЕЙДЖИ_HTML = r"""<!doctype html><html lang="ru"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1">
<title>Бейджи на принтере-котике</title><meta name="robots" content="noindex">
<style>body{font:17px/1.45 system-ui,sans-serif;max-width:640px;margin:24px auto;padding:0 16px;color:#16191b}
h1{font-size:26px;margin:0 0 6px}p{margin:6px 0}.тихо{opacity:.65;font-size:15px}input{width:100%;font:inherit;padding:10px 12px;border:1px solid #bbb;border-radius:10px;box-sizing:border-box}
ul{list-style:none;padding:0;margin:10px 0}li{display:flex;gap:10px;align-items:center;padding:8px 0;border-top:1px solid #e3e3e3}li label{flex:1}
li small{opacity:.6}button{font:inherit;padding:10px 18px;border-radius:999px;border:0;background:#326acf;color:#fff;cursor:pointer}
button:disabled{opacity:.4}#выбраны li{border:0;padding:2px 0}.итог{margin-top:12px;font-weight:600}.ош{color:#b3261e}</style></head><body>
<h1>Бейджи на принтере-котике</h1>
<p class="тихо">Найдите людей, отметьте и нажмите «Напечатать». Каждому выпускается новый бейдж, <b>прежний перестаёт действовать</b>.</p>
<input id="q" placeholder="Фамилия или логин" autocomplete="off"><ul id="список"></ul>
<p><b>Выбраны:</b></p><ul id="выбраны"><li class="тихо">пока никого</li></ul>
<button id="печать" disabled>Напечатать на котике</button><p id="итог" class="итог"></p>
<script>
const $=s=>document.querySelector(s), выбор=new Map(); let т=0;
const э=s=>String(s??'').replace(/[&<>"']/g,c=>({'&':'&amp;','<':'&lt;','>':'&gt;','"':'&quot;',"'":'&#39;'}[c]));
function рисоватьВыбор(){ $('#выбраны').innerHTML=выбор.size?[...выбор.values()].map(ч=>'<li>'+э(ч.имя||ч.логин)+' <small>'+э(ч.группа||ч.роль)+'</small></li>').join(''):'<li class="тихо">пока никого</li>'; $('#печать').disabled=!выбор.size; }
$('#q').addEventListener('input',()=>{ clearTimeout(т); т=setTimeout(async()=>{ const q=$('#q').value.trim(); if(q.length<2){ $('#список').innerHTML=''; return; }
  const r=await fetch('../api/стойка/бейджи/люди?q='+encodeURIComponent(q),{credentials:'same-origin'}); const л=r.ok?await r.json():[];
  $('#список').innerHTML=л.map(ч=>'<li><input type="checkbox" id="ч'+ч.id+'" data-id="'+ч.id+'"'+(выбор.has(ч.id)?' checked':'')+' style="width:auto"><label for="ч'+ч.id+'">'+э(ч.имя||ч.логин)+' <small>'+э([ч.группа,ч.роль,ч.логин].filter(Boolean).join(' · '))+'</small></label></li>').join('')||'<li class="тихо">никого не нашёл</li>';
  $('#список').querySelectorAll('input').forEach(и=>{ const ч=л.find(х=>х.id==и.dataset.id); и.addEventListener('change',()=>{ и.checked?выбор.set(ч.id,ч):выбор.delete(ч.id); рисоватьВыбор(); }); });
},250); });
$('#печать').addEventListener('click',async()=>{
  if(!confirm('Выпустить новые бейджи ('+выбор.size+')? Прежние бейджи этих людей перестанут действовать.')) return;
  $('#печать').disabled=true; $('#итог').className='итог'; $('#итог').textContent='Отправляю…';
  try{ const r=await fetch('../api/стойка/бейджи/печать',{method:'POST',credentials:'same-origin',headers:{'Content-Type':'application/json'},body:JSON.stringify({ids:[...выбор.keys()]})});
    const j=await r.json(); if(!r.ok) throw new Error(j.detail||'не получилось');
    $('#итог').textContent='Готово: '+j.напечатано+'. '+(j.на_связи?'Котик сейчас напечатает.':'Котик не на связи — напечатает, как только включится.'); выбор.clear(); рисоватьВыбор(); }
  catch(e){ $('#итог').className='итог ош'; $('#итог').textContent='Ошибка: '+e.message; $('#печать').disabled=false; }
});
</script></body></html>"""


_ВХОД_HTML = r"""<!doctype html>
<html lang="ru">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>Сойка — стойка библиотеки УчХаба</title>
<meta name="robots" content="noindex">
<link rel="preload" href="static/uchhab-v4/assets/fonts/onest-cyrillic-400-normal.woff2" as="font" type="font/woff2" crossorigin>
<link rel="stylesheet" href="static/uchhab-v4/assets/styles.css?v=4-modules-16">
<link rel="stylesheet" href="static/uchhab-v4/assets/вход.css?v=5">
<link rel="icon" href="static/uchhab-v4/assets/favicon.svg" type="image/svg+xml">
<script>try{ var т=JSON.parse(localStorage.getItem('стойка-тема')); document.documentElement.dataset.theme=т==='тёмная'?'dark':'light'; }catch(e){ document.documentElement.dataset.theme='light'; }</script>
<style>
/* Стойка: тот же вход, что на сайте, но вместо заглушки «Скоро» — живой QR, и он виден и в книжной ориентации */
body{-webkit-user-select:none;user-select:none}
input{-webkit-user-select:text;user-select:text}
.vhod__qr{width:min(340px,86%);gap:12px;padding:22px 22px 20px}
.стойка-qr{width:220px;height:220px;display:grid;place-items:center;background:#fff;border-radius:14px;padding:8px}
.стойка-qr svg{width:100%;height:100%;display:block}
.стойка-qr.тускло{opacity:.25}
.vhod__qr ol{margin:8px 0 0;padding-left:1.2em;text-align:left;font-size:14px;line-height:1.45;opacity:.8}
.vhod__qr ol li{margin:2px 0}
.стойка-статус{font-size:14px;color:#326acf;min-height:1.4em;margin:2px 0 0}
.стойка-статус.нет{color:#9A6200}
.сойка{width:120px;height:120px;margin:0 0 -4px -14px;flex:none}
.тихо-кр{margin:4px 0 0;font-size:14px;opacity:.7}
#политика-окно{position:fixed;inset:0;z-index:50;background:rgba(0,0,0,.5);display:flex;flex-direction:column;padding:4vh 4vw}
#политика-окно[hidden]{display:none}
#политика-окно iframe{flex:1;border:0;border-radius:14px 14px 0 0;background:#fff}
#политика-окно button{min-height:64px;font-size:20px;border:0;border-radius:0 0 14px 14px;background:#326acf;color:#fff}
.vhod__note{max-width:420px;font-size:15px;line-height:1.45;opacity:var(--o2)}
.login__form{padding-top:84px;padding-bottom:28px;gap:8px}
.login__form h1{font-size:clamp(40px,4.4vw,60px);line-height:1.02}
.vhod__qr{top:calc(50% + 27px)}
/* планшет 1280×800 в альбомной: всё, вместе с кнопкой «Войти», должно влезать без прокрутки */
@media (min-width:901px) and (max-height:860px){
  .login__form{padding-top:64px;padding-bottom:12px;gap:4px}
  .login__form h1{font-size:clamp(34px,3.4vw,46px)}
  .сойка{width:84px;height:84px}
  .vhod__note{font-size:14px;line-height:1.35}
  .тихо-кр{display:none}
  .vhod__qr{gap:8px;padding:16px 18px 14px}
  .стойка-qr{width:180px;height:180px}
}
@media (max-width:900px){
  .login__media{height:auto;min-height:590px}
  .login__form{padding-top:20px}
  .сойка{width:100px;height:100px}
  .login__media img{object-position:50% 50%}
  .vhod__qr{display:flex}
}
</style>
</head>
<body data-page="login">
<header class="nav nav--solid is-solid">
<span class="mark" aria-label="УчХаб"><svg viewBox="0 0 32 32" aria-hidden="true"><rect x="1" y="1" width="30" height="30" rx="15" fill="currentColor"/><path d="M9 10v7a7 7 0 0 0 14 0v-7" fill="none" stroke="var(--bg)" stroke-width="2" stroke-linecap="round"/><circle cx="16" cy="17" r="2.2" fill="var(--accent)"/></svg>УчХаб<small>Сойка · стойка библиотеки</small></span>
</header>

<main class="login">
  <form class="login__form" method="post" onsubmit="войти();return false">
    <svg class="сойка" xmlns="http://www.w3.org/2000/svg" viewBox="0 0 800 800" role="img" aria-label="Сойка"><g>
<path fill="#17233D" d="M310 512 81 735 156 745 345 603Z"/><path fill="#344362" d="M327 532 137 716 195 710 371 578Z"/>
<path fill="#D95B43" d="M245 410C204 307 277 220 373 204c60-81 168-102 241-44 52 42 57 114 17 164-29 38-69 52-76 85 8 88-24 181-97 213-95 42-176-44-213-212Z"/>
<path fill="#F5865D" d="M265 400C242 322 301 240 388 220c40-57 116-93 180-52 54 34 55 101 21 137-32 36-79 31-94 65 19 71-16 162-74 190-64 31-136-39-156-160Z"/>
<path fill="#FEC9A6" d="M491 299c25 2 49-12 69-29 14 38-11 59-25 82-16 29-9 64-13 98-8 76-58 119-104 123 41-57 44-111 15-153-10-38 7-94 58-121Z"/>
<path fill="#FFE6C9" d="M493 321c24 0 51-15 67-28-9 42-43 51-50 88l-17-14-23 31 3-42-26 11 19-38Z"/>
<path fill="#D75C43" d="M362 203 291 158 369 159 311 111 415 142 389 87 486 134 501 96 580 160Z"/>
<path fill="#FCA17A" d="M340 170 421 180 373 136 480 171 455 121 550 162 581 187 516 177 449 196Z"/>
<path fill="#FFE0B6" d="M395 143c58 8 100 26 129 68-33-13-59-23-84-23l24 24-50-10 11 27-50-20 19-23-35-16Z"/>
<path fill="#17233D" d="M454 172c25 6 53 25 67 48l-30-17Zm51-17c22 10 45 32 53 52l-25-19Z"/>
<path fill="#17233D" d="M418 268c38-19 71-17 95 6-23 26-63 35-100 17l-26-16Z"/>
<circle cx="519" cy="230" r="42" fill="#F9E3D1"/><circle cx="522" cy="229" r="29" fill="#263C68"/><circle cx="526" cy="228" r="18" fill="#10182E"/><circle cx="534" cy="216" r="10" fill="white"/>
<path fill="#18223E" d="M557 245c22-22 45-17 74-8l78 30-88 12-64-9Z"/><path fill="#415173" d="M565 246c39-13 76 1 126 18l-71 1Z"/><path fill="#17233D" d="M563 277c33 0 54 14 76 34-30-4-64-12-76-34Z"/><path fill="#F88772" d="M575 281c23 2 35 9 47 17l-40-10Z"/>
<path fill="#B94C3D" d="M260 344c-46 23-102 124-111 225l103-30-41 61 91-62 78-75c31-54-21-130-120-119Z"/>
<path fill="#E96E4D" d="M268 340c-53 28-89 94-110 162l94-44-44 77 104-67 58-42c-13-66-50-89-102-86Z"/>
<path fill="#192640" d="M185 496c52-31 106-49 177-83l8 44-72 73-146 74 47-61-54 19Z"/>
<path fill="#FFFFFF" d="M183 509 339 435 324 458 190 546Zm-11 56 127-67-22 25-132 70Z"/>
<g transform="rotate(-28 290 469)"><rect x="214" y="441" width="170" height="55" rx="22" fill="#0879DB"/><rect x="214" y="442" width="170" height="22" rx="10" fill="#42AEFF"/><path d="M245 442v54m34-54v54m34-54v54m34-54v54" stroke="#123563" stroke-width="13" opacity=".92"/></g>
<path fill="#A65C5D" d="M378 586 397 658 378 678 415 679 431 657 415 584Zm69 0 32 65-6 20 35 7 9-19-34-90Z"/><path fill="#24304A" d="M389 660c-26-8-44 4-48 18 21-9 32-5 42 4l21 0 16-14c-4-8-18-14-31-8Zm94-7c-19-3-27 11-28 23 14-9 23-7 35 1l26 4 18-7c-12-16-34-20-51-21Z"/></g></svg>
    <h1>Привет! Я&nbsp;Сойка</h1>
    <p class="lead">Я&nbsp;стойка библиотеки: через меня берут и&nbsp;сдают книги. Чтобы я&nbsp;заработала, меня один раз включает сотрудник библиотеки. Читателям входить не&nbsp;нужно.</p>
    <p class="vhod__note" id="читатель" hidden>Сейчас во&nbsp;мне вошёл читатель, а&nbsp;нужен сотрудник библиотеки.</p>
    <p class="vhod__divider">Сотруднику проще всего с&nbsp;телефона: наведите камеру на&nbsp;мой QR</p>
    <p class="vhod__divider">или по&nbsp;паролю</p>
    <label class="field"><span>Логин</span><input id="логин" autocomplete="username" autocapitalize="none" spellcheck="false" oninput="сброс()"></label>
    <div class="field"><label for="пароль"><span>Пароль</span></label><div class="vhod__pass"><input id="пароль" type="password" autocomplete="current-password" oninput="сброс()"><button class="vhod__eye" type="button" onclick="показПароль(this)" aria-label="Показать пароль">Показать</button></div></div>
    <label class="field" id="поле-код" hidden><span>Код из аутентификатора</span><input id="код" autocomplete="one-time-code" autocapitalize="none" spellcheck="false" oninput="сброс()"></label>
    <p class="vhod__error" id="ошибка" role="alert" hidden></p>
    <label class="vhod__consent"><input type="checkbox" id="политика-да" onchange="сброс()"><span>Я&nbsp;прочитал(а) <a href="стойка/политика" id="политика">политику конфиденциальности</a>.</span></label>
    <label class="vhod__consent"><input type="checkbox" id="согласие" onchange="сброс()"><span>Даю <a href="согласие" id="согласие-текст">согласие на&nbsp;обработку персональных данных</a>.</span></label>
    <div class="login__alt"><button class="btn" id="кнопка-войти" type="submit"><span class="btn__fill"></span><span class="btn__label">Войти</span><svg class="btn__arrow" viewBox="0 0 24 24" aria-hidden="true"><path d="M4 12h15M13 6l6 6-6 6" fill="none" stroke="currentColor" stroke-width="1.5" stroke-linecap="round" stroke-linejoin="round"/></svg></button></div>
  </form>
  <div class="login__media">
    <img src="static/uchhab-v4/assets/img/rechnaya-900.webp" srcset="static/uchhab-v4/assets/img/rechnaya-900.webp 900w, static/uchhab-v4/assets/img/rechnaya-2000.webp 2000w" sizes="(max-width:900px) 100vw, 58vw" alt="Корпус техникума на Речной, цветущая яблоня">
    <div class="vhod__qr">
      <div class="стойка-qr" id="qr" aria-label="QR для входа"></div>
      <div><strong>Активация стойки сотрудником</strong><p class="тихо-кр">Читателям этот QR сканировать не&nbsp;нужно.</p>
        <ol><li>Возьмите телефон, где вы&nbsp;вошли в&nbsp;УчХаб как библиотекарь, и&nbsp;откройте камеру.</li><li>Наведите на&nbsp;этот QR и&nbsp;откройте ссылку.</li><li>Нажмите «Пустить». Дальше я&nbsp;сама.</li></ol>
        <p class="стойка-статус" id="статус" role="status"></p></div>
    </div>
  </div>
</main>

<div id="политика-окно" hidden><iframe title="Политика конфиденциальности"></iframe><button type="button" id="политика-закрыть">Закрыть и вернуться ко входу</button></div>
<script src="стойка-qr.js"></script>
<script>
const $=s=>document.querySelector(s);
if('{{читатель}}') $('#читатель').hidden=false;
// у стойки нет вкладок и кнопки «Назад»: политику показываем поверх входа, а не уводим со страницы
function окноДок(адрес,запасной){ const о=$('#политика-окно'); о.querySelector('iframe').src=адрес; о.hidden=false;
  if(запасной) fetch(адрес,{method:'HEAD',credentials:'same-origin'}).then(r=>{ if(!r.ok) о.querySelector('iframe').src=запасной; }).catch(()=>{}); }
$('#политика').addEventListener('click',e=>{ e.preventDefault(); окноДок('стойка/политика'); });   // /privacy ведёт на другой домен: берём текст со своего адреса
$('#согласие-текст').addEventListener('click',e=>{ e.preventDefault(); окноДок('согласие','стойка/политика'); });   // пока отдельной страницы согласия нет, показываем политику
$('#политика-закрыть').addEventListener('click',()=>{ $('#политика-окно').hidden=true; });
function сброс(){ $('#ошибка').hidden=true; ['логин','пароль','код'].forEach(i=>$('#'+i).removeAttribute('aria-invalid')); }
function показПароль(b){ const p=$('#пароль'); const v=p.type==='password'; p.type=v?'text':'password'; b.textContent=v?'Скрыть':'Показать'; b.setAttribute('aria-label',v?'Скрыть пароль':'Показать пароль'); }
function ошибкаВход(t,поля){ const о=$('#ошибка'); о.textContent=t.charAt(0).toUpperCase()+t.slice(1); о.hidden=false; (поля||['логин','пароль']).forEach(i=>$('#'+i).setAttribute('aria-invalid','true')); }
async function войти(){
  сброс();
  if(!$('#политика-да').checked||!$('#согласие').checked){ ошибкаВход(!$('#политика-да').checked?'Отметьте, что прочитали политику конфиденциальности':'Отметьте согласие на обработку персональных данных',[]); return; }
  const кн=$('#кнопка-войти'); if(кн.disabled) return; кн.disabled=true;
  try{
    const r=await fetch('api/вход',{method:'POST',credentials:'same-origin',headers:{'Content-Type':'application/json'},
      body:JSON.stringify({логин:$('#логин').value.trim(),пароль:$('#пароль').value,код:$('#код').value.trim(),согласие:true,политика:true})});
    const j=await r.json().catch(()=>({}));
    if(!r.ok){
      const т=j.detail||'Сервер не ответил. Попробуйте ещё раз.';
      if(/аутентификатор/.test(т)){ const первый=$('#поле-код').hidden; $('#поле-код').hidden=false; $('#код').focus();
        ошибкаВход(первый?'Введите код из приложения-аутентификатора или запасной код':т, первый?[]:['код']); }
      else ошибкаВход(т, r.status===401?undefined:[]);
      return;
    }
    try{ localStorage.removeItem('ух_вышел'); }catch(e){}
    location.reload();
  }catch(e){ ошибкаВход('Нет связи с сервером. Проверьте интернет и попробуйте ещё раз.',[]); }
  finally{ кн.disabled=false; }
}
(()=>{
  let ид='', ход=0;
  const стат=(т,нет)=>{ $('#статус').textContent=т; $('#статус').className='стойка-статус'+(нет?' нет':''); };
  async function новый(){
    const мой=++ход;
    try{
      const r=await fetch('api/стойка/вход/новый',{method:'POST',credentials:'same-origin'}); if(!r.ok) throw 0;
      const j=await r.json(); ид=j.id;
      const адрес=new URL('стойка/впустить?к='+encodeURIComponent(j.ключ),document.baseURI).href;
      const q=qrcode(0,'M'); q.addData(адрес); q.make();
      $('#qr').innerHTML=q.createSvgTag({cellSize:4,margin:0,scalable:true}); $('#qr').classList.remove('тускло');
      стат('Жду, когда вы нажмёте «Пустить» на телефоне…');
      setTimeout(()=>{ if(мой===ход) новый(); },(j.секунд-20)*1000);
      ждать(мой);
    }catch(_){ $('#qr').classList.add('тускло'); стат('Нет связи с сервером. Пробую снова…',true); setTimeout(()=>{ if(мой===ход) новый(); },10000); }
  }
  async function ждать(мой){
    while(мой===ход){
      try{
        const r=await fetch('api/стойка/вход/жду?id='+encodeURIComponent(ид),{credentials:'same-origin',cache:'no-store'});
        if(r.status===410) return новый();
        const j=await r.json().catch(()=>({}));
        if(j.ок){ ход++; стат('Спасибо, '+(j.имя||'')+'! Открываю выдачу и возврат…'); setTimeout(()=>location.reload(),600); return; }
      }catch(_){ стат('Нет связи с сервером. Пробую снова…',true); await new Promise(д=>setTimeout(д,5000)); }
    }
  }
  новый();
})();
</script>
</body>
</html>"""

_ВПУСТИТЬ_HTML = r"""<!doctype html><html lang="ru"><head><meta charset="utf-8">
<meta name="viewport" content="width=device-width,initial-scale=1"><title>Пустить планшет — УчХаб</title>
<link rel="preload" href="../static/uchhab-v4/assets/fonts/onest-cyrillic-300-normal.woff2" as="font" type="font/woff2" crossorigin><link rel="preload" href="../static/uchhab-v4/assets/fonts/onest-cyrillic-400-normal.woff2" as="font" type="font/woff2" crossorigin><link rel="preload" href="../static/uchhab-v4/assets/fonts/onest-latin-300-normal.woff2" as="font" type="font/woff2" crossorigin><link rel="preload" href="../static/uchhab-v4/assets/fonts/onest-latin-400-normal.woff2" as="font" type="font/woff2" crossorigin>
<style>
@font-face{font-family:Onest;font-weight:300;font-display:block;src:url(../static/uchhab-v4/assets/fonts/onest-cyrillic-300-normal.woff2) format("woff2");unicode-range:U+0301,U+0400-045F,U+0490-0491,U+04B0-04B1,U+2116}
@font-face{font-family:Onest;font-weight:300;font-display:block;src:url(../static/uchhab-v4/assets/fonts/onest-latin-300-normal.woff2) format("woff2");unicode-range:U+0000-00FF,U+0131,U+0152-0153,U+02BB-02BC,U+02C6,U+02DA,U+02DC,U+2000-206F,U+2122,U+2212,U+FEFF,U+FFFD}
@font-face{font-family:Onest;font-weight:400;font-display:block;src:url(../static/uchhab-v4/assets/fonts/onest-cyrillic-400-normal.woff2) format("woff2");unicode-range:U+0301,U+0400-045F,U+0490-0491,U+04B0-04B1,U+2116}
@font-face{font-family:Onest;font-weight:400;font-display:block;src:url(../static/uchhab-v4/assets/fonts/onest-latin-400-normal.woff2) format("woff2");unicode-range:U+0000-00FF,U+0131,U+0152-0153,U+02BB-02BC,U+02C6,U+02DA,U+02DC,U+2000-206F,U+2122,U+2212,U+FEFF,U+FFFD}
body{margin:0;background:#0B1935;color:#fff;font:400 18px/1.5 Onest,Roboto,"Segoe UI",Arial,sans-serif;padding:24px 22px 32px;text-align:center}
main{max-width:520px;margin:0 auto}
.верх{font-weight:400;font-size:22px;text-align:left;margin:0 0 8px}
.сойка{width:200px;height:200px;display:block;margin:0 auto}
h1{font-weight:400;font-size:32px;line-height:1.15;letter-spacing:-.02em;margin:4px 0 2px}
.подзаг{color:#9DB4D9;font-size:20px;margin:0 0 16px}
p{margin:0 0 14px}
dl{display:grid;grid-template-columns:auto 1fr;margin:18px 0;background:#13284D;border-radius:18px;padding:4px 18px;text-align:left;font-size:16px}
dt,dd{margin:0;padding:12px 0;border-bottom:1px solid rgba(255,255,255,.12)}dd{text-align:right}
dt:nth-last-of-type(1),dd:nth-last-of-type(1){border-bottom:0}dt{color:#B9C6DD}
.тихо{font-size:15px;color:#B9C6DD}
.кн{display:flex;flex-direction:column;gap:12px;margin-top:20px}
button{font:inherit;min-height:58px;border-radius:16px;border:0;background:#168EF1;color:#fff;font-size:19px}
button.второй{background:transparent;color:#fff;box-shadow:inset 0 0 0 1.5px rgba(157,180,217,.7)}
#итог{font-size:20px;margin-top:18px}
</style></head><body><main>
<div class="верх">УчХаб</div>
<svg class="сойка" xmlns="http://www.w3.org/2000/svg" viewBox="0 0 800 800" role="img" aria-label="Сойка"><g>
<path fill="#17233D" d="M310 512 81 735 156 745 345 603Z"/><path fill="#344362" d="M327 532 137 716 195 710 371 578Z"/>
<path fill="#D95B43" d="M245 410C204 307 277 220 373 204c60-81 168-102 241-44 52 42 57 114 17 164-29 38-69 52-76 85 8 88-24 181-97 213-95 42-176-44-213-212Z"/>
<path fill="#F5865D" d="M265 400C242 322 301 240 388 220c40-57 116-93 180-52 54 34 55 101 21 137-32 36-79 31-94 65 19 71-16 162-74 190-64 31-136-39-156-160Z"/>
<path fill="#FEC9A6" d="M491 299c25 2 49-12 69-29 14 38-11 59-25 82-16 29-9 64-13 98-8 76-58 119-104 123 41-57 44-111 15-153-10-38 7-94 58-121Z"/>
<path fill="#FFE6C9" d="M493 321c24 0 51-15 67-28-9 42-43 51-50 88l-17-14-23 31 3-42-26 11 19-38Z"/>
<path fill="#D75C43" d="M362 203 291 158 369 159 311 111 415 142 389 87 486 134 501 96 580 160Z"/>
<path fill="#FCA17A" d="M340 170 421 180 373 136 480 171 455 121 550 162 581 187 516 177 449 196Z"/>
<path fill="#FFE0B6" d="M395 143c58 8 100 26 129 68-33-13-59-23-84-23l24 24-50-10 11 27-50-20 19-23-35-16Z"/>
<path fill="#17233D" d="M454 172c25 6 53 25 67 48l-30-17Zm51-17c22 10 45 32 53 52l-25-19Z"/>
<path fill="#17233D" d="M418 268c38-19 71-17 95 6-23 26-63 35-100 17l-26-16Z"/>
<circle cx="519" cy="230" r="42" fill="#F9E3D1"/><circle cx="522" cy="229" r="29" fill="#263C68"/><circle cx="526" cy="228" r="18" fill="#10182E"/><circle cx="534" cy="216" r="10" fill="white"/>
<path fill="#18223E" d="M557 245c22-22 45-17 74-8l78 30-88 12-64-9Z"/><path fill="#415173" d="M565 246c39-13 76 1 126 18l-71 1Z"/><path fill="#17233D" d="M563 277c33 0 54 14 76 34-30-4-64-12-76-34Z"/><path fill="#F88772" d="M575 281c23 2 35 9 47 17l-40-10Z"/>
<path fill="#B94C3D" d="M260 344c-46 23-102 124-111 225l103-30-41 61 91-62 78-75c31-54-21-130-120-119Z"/>
<path fill="#E96E4D" d="M268 340c-53 28-89 94-110 162l94-44-44 77 104-67 58-42c-13-66-50-89-102-86Z"/>
<path fill="#192640" d="M185 496c52-31 106-49 177-83l8 44-72 73-146 74 47-61-54 19Z"/>
<path fill="#FFFFFF" d="M183 509 339 435 324 458 190 546Zm-11 56 127-67-22 25-132 70Z"/>
<g transform="rotate(-28 290 469)"><rect x="214" y="441" width="170" height="55" rx="22" fill="#0879DB"/><rect x="214" y="442" width="170" height="22" rx="10" fill="#42AEFF"/><path d="M245 442v54m34-54v54m34-54v54m34-54v54" stroke="#123563" stroke-width="13" opacity=".92"/></g>
<path fill="#A65C5D" d="M378 586 397 658 378 678 415 679 431 657 415 584Zm69 0 32 65-6 20 35 7 9-19-34-90Z"/><path fill="#24304A" d="M389 660c-26-8-44 4-48 18 21-9 32-5 42 4l21 0 16-14c-4-8-18-14-31-8Zm94-7c-19-3-27 11-28 23 14-9 23-7 35 1l26 4 18-7c-12-16-34-20-51-21Z"/></g><g id="tablet"><rect x="383" y="448" width="344" height="255" rx="35" fill="#168EF1"/><rect x="400" y="465" width="310" height="221" rx="23" fill="#0B1935"/><circle cx="555" cy="457" r="4" fill="#CBE9FF"/><rect x="445" y="495" width="88" height="70" rx="16" fill="#FA8C6F"/><rect x="578" y="495" width="88" height="70" rx="16" fill="#168EF1"/><rect x="445" y="584" width="88" height="70" rx="16" fill="#22BBAE"/><rect x="578" y="584" width="88" height="70" rx="16" fill="#8368E9"/><path d="m476 545 20-24 25 24Z" fill="white"/><path d="m610 513 31 17-31 17Z" fill="white"/><path d="M469 639v-17m20 17v-27m20 27v-39" stroke="white" stroke-width="10" stroke-linecap="round"/><path d="M599 631c-14-15 4-27 15-23 9-20 34-11 34 5 14 0 14 18 0 18Z" fill="white"/></g><g fill="#F7B38D" stroke="#9C5145" stroke-width="2"><path d="M425 473c8-23 18-29 34-21 11 6 15 13 16 23l-6 16-13-14-10 13-13-13-8 10Z"/><path d="M587 472c9-23 21-28 36-20 10 6 13 13 14 23l-7 16-13-14-10 13-13-13-7 10Z"/></g></svg>
{{тело}}
<script>
(()=>{ const да=document.getElementById('да'), нет=document.getElementById('нет'); if(!да) return;
  async function ответ(согласен){
    да.disabled=нет.disabled=true;
    try{ const r=await fetch('../api/стойка/вход/впустить',{method:'POST',credentials:'same-origin',headers:{'Content-Type':'application/json'},
                              body:JSON.stringify({ключ:'{{ключ}}',да:согласен})});
      const j=await r.json().catch(()=>({}));
      document.getElementById('итог').textContent=r.ok?(согласен?(j.ключ?'Готово! Стойка уже знает, что это вы.':'Спасибо! Через пару секунд на планшете откроются выдача и возврат.'):'Хорошо, этот QR больше не сработает.'):(j.detail||'Не получилось');
      document.querySelector('.кн').hidden=true;
    }catch(_){ document.getElementById('итог').textContent='Нет связи. Попробуйте ещё раз.'; да.disabled=нет.disabled=false; }
  }
  да.onclick=()=>ответ(true); нет.onclick=()=>ответ(false);
})();
</script></main></body></html>"""

_QR_JS = r'''// Copyright (c) 2009 Kazuhiko Arase
// Licensed under the MIT license:
//  http://www.opensource.org/licenses/mit-license.php
var qrcode=function(){var t=function(t,r){var e=t,n=g[r],o=null,i=0,a=null,u=[],f={},c=function(t,r){o=function(t){for(var r=new Array(t),e=0;e<t;e+=1){r[e]=new Array(t);for(var n=0;n<t;n+=1)r[e][n]=null}return r}(i=4*e+17),l(0,0),l(i-7,0),l(0,i-7),s(),h(),d(t,r),e>=7&&v(t),null==a&&(a=p(e,n,u)),w(a,r)},l=function(t,r){for(var e=-1;e<=7;e+=1)if(!(t+e<=-1||i<=t+e))for(var n=-1;n<=7;n+=1)r+n<=-1||i<=r+n||(o[t+e][r+n]=0<=e&&e<=6&&(0==n||6==n)||0<=n&&n<=6&&(0==e||6==e)||2<=e&&e<=4&&2<=n&&n<=4)},h=function(){for(var t=8;t<i-8;t+=1)null==o[t][6]&&(o[t][6]=t%2==0);for(var r=8;r<i-8;r+=1)null==o[6][r]&&(o[6][r]=r%2==0)},s=function(){for(var t=B.getPatternPosition(e),r=0;r<t.length;r+=1)for(var n=0;n<t.length;n+=1){var i=t[r],a=t[n];if(null==o[i][a])for(var u=-2;u<=2;u+=1)for(var f=-2;f<=2;f+=1)o[i+u][a+f]=-2==u||2==u||-2==f||2==f||0==u&&0==f}},v=function(t){for(var r=B.getBCHTypeNumber(e),n=0;n<18;n+=1){var a=!t&&1==(r>>n&1);o[Math.floor(n/3)][n%3+i-8-3]=a}for(n=0;n<18;n+=1){a=!t&&1==(r>>n&1);o[n%3+i-8-3][Math.floor(n/3)]=a}},d=function(t,r){for(var e=n<<3|r,a=B.getBCHTypeInfo(e),u=0;u<15;u+=1){var f=!t&&1==(a>>u&1);u<6?o[u][8]=f:u<8?o[u+1][8]=f:o[i-15+u][8]=f}for(u=0;u<15;u+=1){f=!t&&1==(a>>u&1);u<8?o[8][i-u-1]=f:u<9?o[8][15-u-1+1]=f:o[8][15-u-1]=f}o[i-8][8]=!t},w=function(t,r){for(var e=-1,n=i-1,a=7,u=0,f=B.getMaskFunction(r),c=i-1;c>0;c-=2)for(6==c&&(c-=1);;){for(var g=0;g<2;g+=1)if(null==o[n][c-g]){var l=!1;u<t.length&&(l=1==(t[u]>>>a&1)),f(n,c-g)&&(l=!l),o[n][c-g]=l,-1==(a-=1)&&(u+=1,a=7)}if((n+=e)<0||i<=n){n-=e,e=-e;break}}},p=function(t,r,e){for(var n=A.getRSBlocks(t,r),o=b(),i=0;i<e.length;i+=1){var a=e[i];o.put(a.getMode(),4),o.put(a.getLength(),B.getLengthInBits(a.getMode(),t)),a.write(o)}var u=0;for(i=0;i<n.length;i+=1)u+=n[i].dataCount;if(o.getLengthInBits()>8*u)throw"code length overflow. ("+o.getLengthInBits()+">"+8*u+")";for(o.getLengthInBits()+4<=8*u&&o.put(0,4);o.getLengthInBits()%8!=0;)o.putBit(!1);for(;!(o.getLengthInBits()>=8*u||(o.put(236,8),o.getLengthInBits()>=8*u));)o.put(17,8);return function(t,r){for(var e=0,n=0,o=0,i=new Array(r.length),a=new Array(r.length),u=0;u<r.length;u+=1){var f=r[u].dataCount,c=r[u].totalCount-f;n=Math.max(n,f),o=Math.max(o,c),i[u]=new Array(f);for(var g=0;g<i[u].length;g+=1)i[u][g]=255&t.getBuffer()[g+e];e+=f;var l=B.getErrorCorrectPolynomial(c),h=k(i[u],l.getLength()-1).mod(l);for(a[u]=new Array(l.getLength()-1),g=0;g<a[u].length;g+=1){var s=g+h.getLength()-a[u].length;a[u][g]=s>=0?h.getAt(s):0}}var v=0;for(g=0;g<r.length;g+=1)v+=r[g].totalCount;var d=new Array(v),w=0;for(g=0;g<n;g+=1)for(u=0;u<r.length;u+=1)g<i[u].length&&(d[w]=i[u][g],w+=1);for(g=0;g<o;g+=1)for(u=0;u<r.length;u+=1)g<a[u].length&&(d[w]=a[u][g],w+=1);return d}(o,n)};f.addData=function(t,r){var e=null;switch(r=r||"Byte"){case"Numeric":e=M(t);break;case"Alphanumeric":e=x(t);break;case"Byte":e=m(t);break;case"Kanji":e=L(t);break;default:throw"mode:"+r}u.push(e),a=null},f.isDark=function(t,r){if(t<0||i<=t||r<0||i<=r)throw t+","+r;return o[t][r]},f.getModuleCount=function(){return i},f.make=function(){if(e<1){for(var t=1;t<40;t++){for(var r=A.getRSBlocks(t,n),o=b(),i=0;i<u.length;i++){var a=u[i];o.put(a.getMode(),4),o.put(a.getLength(),B.getLengthInBits(a.getMode(),t)),a.write(o)}var g=0;for(i=0;i<r.length;i++)g+=r[i].dataCount;if(o.getLengthInBits()<=8*g)break}e=t}c(!1,function(){for(var t=0,r=0,e=0;e<8;e+=1){c(!0,e);var n=B.getLostPoint(f);(0==e||t>n)&&(t=n,r=e)}return r}())},f.createTableTag=function(t,r){t=t||2;var e="";e+='<table style="',e+=" border-width: 0px; border-style: none;",e+=" border-collapse: collapse;",e+=" padding: 0px; margin: "+(r=void 0===r?4*t:r)+"px;",e+='">',e+="<tbody>";for(var n=0;n<f.getModuleCount();n+=1){e+="<tr>";for(var o=0;o<f.getModuleCount();o+=1)e+='<td style="',e+=" border-width: 0px; border-style: none;",e+=" border-collapse: collapse;",e+=" padding: 0px; margin: 0px;",e+=" width: "+t+"px;",e+=" height: "+t+"px;",e+=" background-color: ",e+=f.isDark(n,o)?"#000000":"#ffffff",e+=";",e+='"/>';e+="</tr>"}return e+="</tbody>",e+="</table>"},f.createSvgTag=function(t,r,e,n){var o={};"object"==typeof arguments[0]&&(t=(o=arguments[0]).cellSize,r=o.margin,e=o.alt,n=o.title),t=t||2,r=void 0===r?4*t:r,(e="string"==typeof e?{text:e}:e||{}).text=e.text||null,e.id=e.text?e.id||"qrcode-description":null,(n="string"==typeof n?{text:n}:n||{}).text=n.text||null,n.id=n.text?n.id||"qrcode-title":null;var i,a,u,c,g=f.getModuleCount()*t+2*r,l="";for(c="l"+t+",0 0,"+t+" -"+t+",0 0,-"+t+"z ",l+='<svg version="1.1" xmlns="http://www.w3.org/2000/svg"',l+=o.scalable?"":' width="'+g+'px" height="'+g+'px"',l+=' viewBox="0 0 '+g+" "+g+'" ',l+=' preserveAspectRatio="xMinYMin meet"',l+=n.text||e.text?' role="img" aria-labelledby="'+y([n.id,e.id].join(" ").trim())+'"':"",l+=">",l+=n.text?'<title id="'+y(n.id)+'">'+y(n.text)+"</title>":"",l+=e.text?'<description id="'+y(e.id)+'">'+y(e.text)+"</description>":"",l+='<rect width="100%" height="100%" fill="white" cx="0" cy="0"/>',l+='<path d="',a=0;a<f.getModuleCount();a+=1)for(u=a*t+r,i=0;i<f.getModuleCount();i+=1)f.isDark(a,i)&&(l+="M"+(i*t+r)+","+u+c);return l+='" stroke="transparent" fill="black"/>',l+="</svg>"},f.createDataURL=function(t,r){t=t||2,r=void 0===r?4*t:r;var e=f.getModuleCount()*t+2*r,n=r,o=e-r;return I(e,e,function(r,e){if(n<=r&&r<o&&n<=e&&e<o){var i=Math.floor((r-n)/t),a=Math.floor((e-n)/t);return f.isDark(a,i)?0:1}return 1})},f.createImgTag=function(t,r,e){t=t||2,r=void 0===r?4*t:r;var n=f.getModuleCount()*t+2*r,o="";return o+="<img",o+=' src="',o+=f.createDataURL(t,r),o+='"',o+=' width="',o+=n,o+='"',o+=' height="',o+=n,o+='"',e&&(o+=' alt="',o+=y(e),o+='"'),o+="/>"};var y=function(t){for(var r="",e=0;e<t.length;e+=1){var n=t.charAt(e);switch(n){case"<":r+="&lt;";break;case">":r+="&gt;";break;case"&":r+="&amp;";break;case'"':r+="&quot;";break;default:r+=n}}return r};return f.createASCII=function(t,r){if((t=t||1)<2)return function(t){t=void 0===t?2:t;var r,e,n,o,i,a=1*f.getModuleCount()+2*t,u=t,c=a-t,g={"██":"█","█ ":"▀"," █":"▄","  ":" "},l={"██":"▀","█ ":"▀"," █":" ","  ":" "},h="";for(r=0;r<a;r+=2){for(n=Math.floor((r-u)/1),o=Math.floor((r+1-u)/1),e=0;e<a;e+=1)i="█",u<=e&&e<c&&u<=r&&r<c&&f.isDark(n,Math.floor((e-u)/1))&&(i=" "),u<=e&&e<c&&u<=r+1&&r+1<c&&f.isDark(o,Math.floor((e-u)/1))?i+=" ":i+="█",h+=t<1&&r+1>=c?l[i]:g[i];h+="\n"}return a%2&&t>0?h.substring(0,h.length-a-1)+Array(a+1).join("▀"):h.substring(0,h.length-1)}(r);t-=1,r=void 0===r?2*t:r;var e,n,o,i,a=f.getModuleCount()*t+2*r,u=r,c=a-r,g=Array(t+1).join("██"),l=Array(t+1).join("  "),h="",s="";for(e=0;e<a;e+=1){for(o=Math.floor((e-u)/t),s="",n=0;n<a;n+=1)i=1,u<=n&&n<c&&u<=e&&e<c&&f.isDark(o,Math.floor((n-u)/t))&&(i=0),s+=i?g:l;for(o=0;o<t;o+=1)h+=s+"\n"}return h.substring(0,h.length-1)},f.renderTo2dContext=function(t,r){r=r||2;for(var e=f.getModuleCount(),n=0;n<e;n++)for(var o=0;o<e;o++)t.fillStyle=f.isDark(n,o)?"black":"white",t.fillRect(n*r,o*r,r,r)},f};t.stringToBytes=(t.stringToBytesFuncs={default:function(t){for(var r=[],e=0;e<t.length;e+=1){var n=t.charCodeAt(e);r.push(255&n)}return r}}).default,t.createStringToBytes=function(t,r){var e=function(){for(var e=S(t),n=function(){var t=e.read();if(-1==t)throw"eof";return t},o=0,i={};;){var a=e.read();if(-1==a)break;var u=n(),f=n()<<8|n();i[String.fromCharCode(a<<8|u)]=f,o+=1}if(o!=r)throw o+" != "+r;return i}(),n="?".charCodeAt(0);return function(t){for(var r=[],o=0;o<t.length;o+=1){var i=t.charCodeAt(o);if(i<128)r.push(i);else{var a=e[t.charAt(o)];"number"==typeof a?(255&a)==a?r.push(a):(r.push(a>>>8),r.push(255&a)):r.push(n)}}return r}};var r,e,n,o,i,a=1,u=2,f=4,c=8,g={L:1,M:0,Q:3,H:2},l=0,h=1,s=2,v=3,d=4,w=5,p=6,y=7,B=(r=[[],[6,18],[6,22],[6,26],[6,30],[6,34],[6,22,38],[6,24,42],[6,26,46],[6,28,50],[6,30,54],[6,32,58],[6,34,62],[6,26,46,66],[6,26,48,70],[6,26,50,74],[6,30,54,78],[6,30,56,82],[6,30,58,86],[6,34,62,90],[6,28,50,72,94],[6,26,50,74,98],[6,30,54,78,102],[6,28,54,80,106],[6,32,58,84,110],[6,30,58,86,114],[6,34,62,90,118],[6,26,50,74,98,122],[6,30,54,78,102,126],[6,26,52,78,104,130],[6,30,56,82,108,134],[6,34,60,86,112,138],[6,30,58,86,114,142],[6,34,62,90,118,146],[6,30,54,78,102,126,150],[6,24,50,76,102,128,154],[6,28,54,80,106,132,158],[6,32,58,84,110,136,162],[6,26,54,82,110,138,166],[6,30,58,86,114,142,170]],e=1335,n=7973,i=function(t){for(var r=0;0!=t;)r+=1,t>>>=1;return r},(o={}).getBCHTypeInfo=function(t){for(var r=t<<10;i(r)-i(e)>=0;)r^=e<<i(r)-i(e);return 21522^(t<<10|r)},o.getBCHTypeNumber=function(t){for(var r=t<<12;i(r)-i(n)>=0;)r^=n<<i(r)-i(n);return t<<12|r},o.getPatternPosition=function(t){return r[t-1]},o.getMaskFunction=function(t){switch(t){case l:return function(t,r){return(t+r)%2==0};case h:return function(t,r){return t%2==0};case s:return function(t,r){return r%3==0};case v:return function(t,r){return(t+r)%3==0};case d:return function(t,r){return(Math.floor(t/2)+Math.floor(r/3))%2==0};case w:return function(t,r){return t*r%2+t*r%3==0};case p:return function(t,r){return(t*r%2+t*r%3)%2==0};case y:return function(t,r){return(t*r%3+(t+r)%2)%2==0};default:throw"bad maskPattern:"+t}},o.getErrorCorrectPolynomial=function(t){for(var r=k([1],0),e=0;e<t;e+=1)r=r.multiply(k([1,C.gexp(e)],0));return r},o.getLengthInBits=function(t,r){if(1<=r&&r<10)switch(t){case a:return 10;case u:return 9;case f:case c:return 8;default:throw"mode:"+t}else if(r<27)switch(t){case a:return 12;case u:return 11;case f:return 16;case c:return 10;default:throw"mode:"+t}else{if(!(r<41))throw"type:"+r;switch(t){case a:return 14;case u:return 13;case f:return 16;case c:return 12;default:throw"mode:"+t}}},o.getLostPoint=function(t){for(var r=t.getModuleCount(),e=0,n=0;n<r;n+=1)for(var o=0;o<r;o+=1){for(var i=0,a=t.isDark(n,o),u=-1;u<=1;u+=1)if(!(n+u<0||r<=n+u))for(var f=-1;f<=1;f+=1)o+f<0||r<=o+f||0==u&&0==f||a==t.isDark(n+u,o+f)&&(i+=1);i>5&&(e+=3+i-5)}for(n=0;n<r-1;n+=1)for(o=0;o<r-1;o+=1){var c=0;t.isDark(n,o)&&(c+=1),t.isDark(n+1,o)&&(c+=1),t.isDark(n,o+1)&&(c+=1),t.isDark(n+1,o+1)&&(c+=1),0!=c&&4!=c||(e+=3)}for(n=0;n<r;n+=1)for(o=0;o<r-6;o+=1)t.isDark(n,o)&&!t.isDark(n,o+1)&&t.isDark(n,o+2)&&t.isDark(n,o+3)&&t.isDark(n,o+4)&&!t.isDark(n,o+5)&&t.isDark(n,o+6)&&(e+=40);for(o=0;o<r;o+=1)for(n=0;n<r-6;n+=1)t.isDark(n,o)&&!t.isDark(n+1,o)&&t.isDark(n+2,o)&&t.isDark(n+3,o)&&t.isDark(n+4,o)&&!t.isDark(n+5,o)&&t.isDark(n+6,o)&&(e+=40);var g=0;for(o=0;o<r;o+=1)for(n=0;n<r;n+=1)t.isDark(n,o)&&(g+=1);return e+=Math.abs(100*g/r/r-50)/5*10},o),C=function(){for(var t=new Array(256),r=new Array(256),e=0;e<8;e+=1)t[e]=1<<e;for(e=8;e<256;e+=1)t[e]=t[e-4]^t[e-5]^t[e-6]^t[e-8];for(e=0;e<255;e+=1)r[t[e]]=e;var n={glog:function(t){if(t<1)throw"glog("+t+")";return r[t]},gexp:function(r){for(;r<0;)r+=255;for(;r>=256;)r-=255;return t[r]}};return n}();function k(t,r){if(void 0===t.length)throw t.length+"/"+r;var e=function(){for(var e=0;e<t.length&&0==t[e];)e+=1;for(var n=new Array(t.length-e+r),o=0;o<t.length-e;o+=1)n[o]=t[o+e];return n}(),n={getAt:function(t){return e[t]},getLength:function(){return e.length},multiply:function(t){for(var r=new Array(n.getLength()+t.getLength()-1),e=0;e<n.getLength();e+=1)for(var o=0;o<t.getLength();o+=1)r[e+o]^=C.gexp(C.glog(n.getAt(e))+C.glog(t.getAt(o)));return k(r,0)},mod:function(t){if(n.getLength()-t.getLength()<0)return n;for(var r=C.glog(n.getAt(0))-C.glog(t.getAt(0)),e=new Array(n.getLength()),o=0;o<n.getLength();o+=1)e[o]=n.getAt(o);for(o=0;o<t.getLength();o+=1)e[o]^=C.gexp(C.glog(t.getAt(o))+r);return k(e,0).mod(t)}};return n}var A=function(){var t=[[1,26,19],[1,26,16],[1,26,13],[1,26,9],[1,44,34],[1,44,28],[1,44,22],[1,44,16],[1,70,55],[1,70,44],[2,35,17],[2,35,13],[1,100,80],[2,50,32],[2,50,24],[4,25,9],[1,134,108],[2,67,43],[2,33,15,2,34,16],[2,33,11,2,34,12],[2,86,68],[4,43,27],[4,43,19],[4,43,15],[2,98,78],[4,49,31],[2,32,14,4,33,15],[4,39,13,1,40,14],[2,121,97],[2,60,38,2,61,39],[4,40,18,2,41,19],[4,40,14,2,41,15],[2,146,116],[3,58,36,2,59,37],[4,36,16,4,37,17],[4,36,12,4,37,13],[2,86,68,2,87,69],[4,69,43,1,70,44],[6,43,19,2,44,20],[6,43,15,2,44,16],[4,101,81],[1,80,50,4,81,51],[4,50,22,4,51,23],[3,36,12,8,37,13],[2,116,92,2,117,93],[6,58,36,2,59,37],[4,46,20,6,47,21],[7,42,14,4,43,15],[4,133,107],[8,59,37,1,60,38],[8,44,20,4,45,21],[12,33,11,4,34,12],[3,145,115,1,146,116],[4,64,40,5,65,41],[11,36,16,5,37,17],[11,36,12,5,37,13],[5,109,87,1,110,88],[5,65,41,5,66,42],[5,54,24,7,55,25],[11,36,12,7,37,13],[5,122,98,1,123,99],[7,73,45,3,74,46],[15,43,19,2,44,20],[3,45,15,13,46,16],[1,135,107,5,136,108],[10,74,46,1,75,47],[1,50,22,15,51,23],[2,42,14,17,43,15],[5,150,120,1,151,121],[9,69,43,4,70,44],[17,50,22,1,51,23],[2,42,14,19,43,15],[3,141,113,4,142,114],[3,70,44,11,71,45],[17,47,21,4,48,22],[9,39,13,16,40,14],[3,135,107,5,136,108],[3,67,41,13,68,42],[15,54,24,5,55,25],[15,43,15,10,44,16],[4,144,116,4,145,117],[17,68,42],[17,50,22,6,51,23],[19,46,16,6,47,17],[2,139,111,7,140,112],[17,74,46],[7,54,24,16,55,25],[34,37,13],[4,151,121,5,152,122],[4,75,47,14,76,48],[11,54,24,14,55,25],[16,45,15,14,46,16],[6,147,117,4,148,118],[6,73,45,14,74,46],[11,54,24,16,55,25],[30,46,16,2,47,17],[8,132,106,4,133,107],[8,75,47,13,76,48],[7,54,24,22,55,25],[22,45,15,13,46,16],[10,142,114,2,143,115],[19,74,46,4,75,47],[28,50,22,6,51,23],[33,46,16,4,47,17],[8,152,122,4,153,123],[22,73,45,3,74,46],[8,53,23,26,54,24],[12,45,15,28,46,16],[3,147,117,10,148,118],[3,73,45,23,74,46],[4,54,24,31,55,25],[11,45,15,31,46,16],[7,146,116,7,147,117],[21,73,45,7,74,46],[1,53,23,37,54,24],[19,45,15,26,46,16],[5,145,115,10,146,116],[19,75,47,10,76,48],[15,54,24,25,55,25],[23,45,15,25,46,16],[13,145,115,3,146,116],[2,74,46,29,75,47],[42,54,24,1,55,25],[23,45,15,28,46,16],[17,145,115],[10,74,46,23,75,47],[10,54,24,35,55,25],[19,45,15,35,46,16],[17,145,115,1,146,116],[14,74,46,21,75,47],[29,54,24,19,55,25],[11,45,15,46,46,16],[13,145,115,6,146,116],[14,74,46,23,75,47],[44,54,24,7,55,25],[59,46,16,1,47,17],[12,151,121,7,152,122],[12,75,47,26,76,48],[39,54,24,14,55,25],[22,45,15,41,46,16],[6,151,121,14,152,122],[6,75,47,34,76,48],[46,54,24,10,55,25],[2,45,15,64,46,16],[17,152,122,4,153,123],[29,74,46,14,75,47],[49,54,24,10,55,25],[24,45,15,46,46,16],[4,152,122,18,153,123],[13,74,46,32,75,47],[48,54,24,14,55,25],[42,45,15,32,46,16],[20,147,117,4,148,118],[40,75,47,7,76,48],[43,54,24,22,55,25],[10,45,15,67,46,16],[19,148,118,6,149,119],[18,75,47,31,76,48],[34,54,24,34,55,25],[20,45,15,61,46,16]],r=function(t,r){var e={};return e.totalCount=t,e.dataCount=r,e},e={};return e.getRSBlocks=function(e,n){var o=function(r,e){switch(e){case g.L:return t[4*(r-1)+0];case g.M:return t[4*(r-1)+1];case g.Q:return t[4*(r-1)+2];case g.H:return t[4*(r-1)+3];default:return}}(e,n);if(void 0===o)throw"bad rs block @ typeNumber:"+e+"/errorCorrectionLevel:"+n;for(var i=o.length/3,a=[],u=0;u<i;u+=1)for(var f=o[3*u+0],c=o[3*u+1],l=o[3*u+2],h=0;h<f;h+=1)a.push(r(c,l));return a},e}(),b=function(){var t=[],r=0,e={getBuffer:function(){return t},getAt:function(r){var e=Math.floor(r/8);return 1==(t[e]>>>7-r%8&1)},put:function(t,r){for(var n=0;n<r;n+=1)e.putBit(1==(t>>>r-n-1&1))},getLengthInBits:function(){return r},putBit:function(e){var n=Math.floor(r/8);t.length<=n&&t.push(0),e&&(t[n]|=128>>>r%8),r+=1}};return e},M=function(t){var r=a,e=t,n={getMode:function(){return r},getLength:function(t){return e.length},write:function(t){for(var r=e,n=0;n+2<r.length;)t.put(o(r.substring(n,n+3)),10),n+=3;n<r.length&&(r.length-n==1?t.put(o(r.substring(n,n+1)),4):r.length-n==2&&t.put(o(r.substring(n,n+2)),7))}},o=function(t){for(var r=0,e=0;e<t.length;e+=1)r=10*r+i(t.charAt(e));return r},i=function(t){if("0"<=t&&t<="9")return t.charCodeAt(0)-"0".charCodeAt(0);throw"illegal char :"+t};return n},x=function(t){var r=u,e=t,n={getMode:function(){return r},getLength:function(t){return e.length},write:function(t){for(var r=e,n=0;n+1<r.length;)t.put(45*o(r.charAt(n))+o(r.charAt(n+1)),11),n+=2;n<r.length&&t.put(o(r.charAt(n)),6)}},o=function(t){if("0"<=t&&t<="9")return t.charCodeAt(0)-"0".charCodeAt(0);if("A"<=t&&t<="Z")return t.charCodeAt(0)-"A".charCodeAt(0)+10;switch(t){case" ":return 36;case"$":return 37;case"%":return 38;case"*":return 39;case"+":return 40;case"-":return 41;case".":return 42;case"/":return 43;case":":return 44;default:throw"illegal char :"+t}};return n},m=function(r){var e=f,n=t.stringToBytes(r),o={getMode:function(){return e},getLength:function(t){return n.length},write:function(t){for(var r=0;r<n.length;r+=1)t.put(n[r],8)}};return o},L=function(r){var e=c,n=t.stringToBytesFuncs.SJIS;if(!n)throw"sjis not supported.";!function(){var t=n("友");if(2!=t.length||38726!=(t[0]<<8|t[1]))throw"sjis not supported."}();var o=n(r),i={getMode:function(){return e},getLength:function(t){return~~(o.length/2)},write:function(t){for(var r=o,e=0;e+1<r.length;){var n=(255&r[e])<<8|255&r[e+1];if(33088<=n&&n<=40956)n-=33088;else{if(!(57408<=n&&n<=60351))throw"illegal char at "+(e+1)+"/"+n;n-=49472}n=192*(n>>>8&255)+(255&n),t.put(n,13),e+=2}if(e<r.length)throw"illegal char at "+(e+1)}};return i},D=function(){var t=[],r={writeByte:function(r){t.push(255&r)},writeShort:function(t){r.writeByte(t),r.writeByte(t>>>8)},writeBytes:function(t,e,n){e=e||0,n=n||t.length;for(var o=0;o<n;o+=1)r.writeByte(t[o+e])},writeString:function(t){for(var e=0;e<t.length;e+=1)r.writeByte(t.charCodeAt(e))},toByteArray:function(){return t},toString:function(){var r="";r+="[";for(var e=0;e<t.length;e+=1)e>0&&(r+=","),r+=t[e];return r+="]"}};return r},S=function(t){var r=t,e=0,n=0,o=0,i={read:function(){for(;o<8;){if(e>=r.length){if(0==o)return-1;throw"unexpected end of file./"+o}var t=r.charAt(e);if(e+=1,"="==t)return o=0,-1;t.match(/^\s$/)||(n=n<<6|a(t.charCodeAt(0)),o+=6)}var i=n>>>o-8&255;return o-=8,i}},a=function(t){if(65<=t&&t<=90)return t-65;if(97<=t&&t<=122)return t-97+26;if(48<=t&&t<=57)return t-48+52;if(43==t)return 62;if(47==t)return 63;throw"c:"+t};return i},I=function(t,r,e){for(var n=function(t,r){var e=t,n=r,o=new Array(t*r),i={setPixel:function(t,r,n){o[r*e+t]=n},write:function(t){t.writeString("GIF87a"),t.writeShort(e),t.writeShort(n),t.writeByte(128),t.writeByte(0),t.writeByte(0),t.writeByte(0),t.writeByte(0),t.writeByte(0),t.writeByte(255),t.writeByte(255),t.writeByte(255),t.writeString(","),t.writeShort(0),t.writeShort(0),t.writeShort(e),t.writeShort(n),t.writeByte(0);var r=a(2);t.writeByte(2);for(var o=0;r.length-o>255;)t.writeByte(255),t.writeBytes(r,o,255),o+=255;t.writeByte(r.length-o),t.writeBytes(r,o,r.length-o),t.writeByte(0),t.writeString(";")}},a=function(t){for(var r=1<<t,e=1+(1<<t),n=t+1,i=u(),a=0;a<r;a+=1)i.add(String.fromCharCode(a));i.add(String.fromCharCode(r)),i.add(String.fromCharCode(e));var f,c,g,l=D(),h=(f=l,c=0,g=0,{write:function(t,r){if(t>>>r!=0)throw"length over";for(;c+r>=8;)f.writeByte(255&(t<<c|g)),r-=8-c,t>>>=8-c,g=0,c=0;g|=t<<c,c+=r},flush:function(){c>0&&f.writeByte(g)}});h.write(r,n);var s=0,v=String.fromCharCode(o[s]);for(s+=1;s<o.length;){var d=String.fromCharCode(o[s]);s+=1,i.contains(v+d)?v+=d:(h.write(i.indexOf(v),n),i.size()<4095&&(i.size()==1<<n&&(n+=1),i.add(v+d)),v=d)}return h.write(i.indexOf(v),n),h.write(e,n),h.flush(),l.toByteArray()},u=function(){var t={},r=0,e={add:function(n){if(e.contains(n))throw"dup key:"+n;t[n]=r,r+=1},size:function(){return r},indexOf:function(r){return t[r]},contains:function(r){return void 0!==t[r]}};return e};return i}(t,r),o=0;o<r;o+=1)for(var i=0;i<t;i+=1)n.setPixel(i,o,e(i,o));var a=D();n.write(a);for(var u=function(){var t=0,r=0,e=0,n="",o={},i=function(t){n+=String.fromCharCode(a(63&t))},a=function(t){if(t<0);else{if(t<26)return 65+t;if(t<52)return t-26+97;if(t<62)return t-52+48;if(62==t)return 43;if(63==t)return 47}throw"n:"+t};return o.writeByte=function(n){for(t=t<<8|255&n,r+=8,e+=1;r>=6;)i(t>>>r-6),r-=6},o.flush=function(){if(r>0&&(i(t<<6-r),t=0,r=0),e%3!=0)for(var o=3-e%3,a=0;a<o;a+=1)n+="="},o.toString=function(){return n},o}(),f=a.toByteArray(),c=0;c<f.length;c+=1)u.writeByte(f[c]);return u.flush(),"data:image/gif;base64,"+u};return t}();qrcode.stringToBytesFuncs["UTF-8"]=function(t){return function(t){for(var r=[],e=0;e<t.length;e++){var n=t.charCodeAt(e);n<128?r.push(n):n<2048?r.push(192|n>>6,128|63&n):n<55296||n>=57344?r.push(224|n>>12,128|n>>6&63,128|63&n):(e++,n=65536+((1023&n)<<10|1023&t.charCodeAt(e)),r.push(240|n>>18,128|n>>12&63,128|n>>6&63,128|63&n))}return r}(t)},function(t){"function"==typeof define&&define.amd?define([],t):"object"==typeof exports&&(module.exports=t())}(function(){return qrcode});'''
