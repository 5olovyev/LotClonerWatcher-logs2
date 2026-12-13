"""
SellerWatch — слежка за лотами продавцов + клонирование лотов для FunPay Cardinal 0.1.17.x
Положить в plugins/seller_watch.py. Команды в Telegram: /sellerwatch и /clone.

v0.5.1: клонирование — диагностика «пустых обязательных полей» (подпись, варианты, причина), настройка
        auto_fill_required (off | first_option | from_defaults) с блоком «🔧 Дозаполнено» в отчётах,
        умный разбор формы создания лота и понятная ошибка, если FunPay не отдал форму раздела.

v0.5.0: в SellerWatch встроен LotCloner v0.4.0 (отдельный плагин lot_cloner больше не нужен):
        • авто-клонирование новых лотов продавцов (очередь clone_queue + нить clone_queue_worker);
        • «🚀 Клонировать всё» в списке «Новые лоты»;
        • клонирование по ссылке на лот / на продавца, пачки, отмена «⏹ Отменить», «Продолжить»;
        • экспорт/импорт настроек между ботами;
        • единый журнал: «📋 Логи» (клоны, пачки, ошибки) и уведомления об ошибках в чат.
"""
from __future__ import annotations
import copy
import hashlib
import html
import inspect
import json
import logging
import math
import os
import random
import re
import shutil
import threading
import time
import traceback
import unicodedata
import uuid
import zipfile
from dataclasses import dataclass, field
from decimal import Decimal, ROUND_HALF_UP, InvalidOperation
from typing import TYPE_CHECKING
from urllib.parse import parse_qs, urljoin, urlsplit, urlunsplit

from telebot.apihelper import ApiTelegramException
from telebot.types import CallbackQuery, InlineKeyboardButton as B, InlineKeyboardMarkup as K, Message

try:
    from tg_bot import CBT, static_keyboards as skb, utils as tg_utils
except Exception:                       # загрузка вне Cardinal (проверка синтаксиса)
    CBT = skb = tg_utils = None
try:
    from FunPayAPI.common import enums as fp_enums
except Exception:
    fp_enums = None
try:
    from FunPayAPI.types import LotFields
except Exception:
    LotFields = None
try:
    from bs4 import BeautifulSoup
except Exception:
    BeautifulSoup = None
if TYPE_CHECKING:
    from cardinal import Cardinal

logger = logging.getLogger("FPC.SellerWatch")

# ───────────────────────── метаданные плагина ─────────────────────────
NAME = "Слежка за продавцами"
VERSION = "0.5.1"
DESCRIPTION = ("Следит за лотами выбранных продавцов. Пропал лот у продавца — убирает такой же у вас. "
               "Новый лот — клонирует к вам (авто-клонирование, «🚀 Клонировать всё», по ссылке). "
               "Экспорт/импорт настроек, единый журнал и уведомления об ошибках. Управление через Telegram: /sellerwatch, /clone")
CREDITS = "you"
UUID = "6f1c2a52-8d7e-4c1b-9a43-5b0e7d2f9c11"
SETTINGS_PAGE = True

# ───────────────────────── константы ─────────────────────────
DIR = os.path.join("storage", "plugins", "seller_watch")
STATE_PATH = os.path.join(DIR, "state.json")
REQ_GAP = (3.0, 6.0)          # пауза между ЛЮБЫМИ запросами плагина к FunPay, сек
MYLOTS_TTL = 60               # кеш моих лотов, сек
MIN_REMIND_MIN = 1            # жёсткий минимум напоминаний
MIN_POLL_MIN = 3              # жёсткий минимум опроса
MAX_BACKOFF = 3 * 3600
MAX_LIST = 8                  # безопасный предел элементов в сообщении
CATEGORY_PAGE_SIZE = 10
SELLERS_PAGE_SIZE = 10
NEW_PAGE_SIZE = 5
HISTORY_PAGE_SIZE = 10
MAX_HISTORY = 2000            # дополнительная защита от неограниченного роста JSON
MAX_NOTE_LENGTH = 80
MAX_SEARCH_LENGTH = 40        # длина слова в поиске по категориям
MAX_PUBLIC_URL_LENGTH = 250
EVENT_BATCH_SECONDS = 8        # короткое окно группировки событий разных продавцов
MAX_EVENT_LINKS = 5
HISTORY_PERIODS = (1, 3, 7)    # дней
CHECK_ALL_MIN_AGE = MIN_POLL_MIN * 60   # «Проверить всех»: не трогать тех, кого проверяли свежее этого срока, сек
DEFAULTS = {
    "poll_min": 8, "jitter": 0.25,
    "remind_min": 5, "remind_max_count": 6, "remind_max_age_min": 60,
    "remind_until_done": False,   # True — напоминать, пока лот есть у продавца и я не создал свой
    "notify_deleted": True, "on_missing": "delete",  # on_missing — правило по умолчанию для новых продавцов
    "history_days": 3,
    "miss_confirm": 2, "max_auto_delete": 5, "chats": [],
    "notify_errors": True,        # ошибки плагина — в чат (рутинные предупреждения в чат не уходят)
}
RANGES = {"poll_min": (MIN_POLL_MIN, 180), "remind_min": (MIN_REMIND_MIN, 1440),
          "remind_max_count": (1, 100), "remind_max_age_min": (5, 1440)}
PRESETS = {"poll_min": [5, 10, 15, 30, 60], "remind_min": [1, 5, 15, 30, 60],
           "remind_max_count": [3, 6, 12, 24], "remind_max_age_min": [30, 60, 180, 720]}
TITLES = {"poll_min": "🔎 Как часто проверять продавцов",
          "remind_min": "🔔 Как часто напоминать",
          "remind_max_count": "🔁 Сколько раз напоминать про один лот",
          "remind_max_age_min": "⏳ Через сколько забыть про лот"}
DLG_STATE = "sw:dialog"
STOP = threading.Event()
DLG: dict = {}                # (chat_id, user_id) -> {"kind": ..., ...}
CATEGORY_DRAFTS: dict = {}    # (seller_uid, chat_id, user_id) -> set(subcategory_id)
CATEGORY_VIEW: dict = {}      # (seller_uid, chat_id, user_id) -> {"all": bool, "q": str} — вид списка категорий
CATEGORY_DRAFT_LOCK = threading.RLock()
CATS_LOADING: set = set()     # uid продавцов, чей список категорий сейчас загружается
CATS_LOADING_LOCK = threading.Lock()
QUEUE_LOCK = threading.RLock()
TODO_LOCK = threading.RLock()
EVENT_LOCK = threading.RLock()
PROCESS_LOCK = threading.RLock()   # одна проверка продавца за раз (цикл опроса и «Проверить всех»)
RESULTS: dict = {}                 # uid -> итог последней проверки (для сводки «Проверить всех»)
CHECK_ALL_RUNNING = threading.Event()   # идёт проход «Проверить всех сейчас»
CHECK_ALL_GUARD = threading.Lock()
CHECK_ONE_RUNNING: set = set()     # uid продавцов, которых сейчас проверяет кнопка «Проверить сейчас»
CHECK_ONE_LOCK = threading.Lock()
EVENT_BATCHES: dict = {}      # тип события -> сгруппированные события, ещё не отправленные в Telegram
LAST_HISTORY_PRUNE = 0.0

# ───────────────────────── клонирование: константы (перенесено из LotCloner v0.4.0) ─────────────────────────
LEGACY_CLONER_SETTINGS = os.path.join("storage", "plugins", "lot_cloner", "settings.json")   # разовый импорт старых настроек
PENDING_PATH = os.path.join(DIR, "pending_batch.json")     # остаток прерванных пачек для «Продолжить»
LOGS_DIR = os.path.join(DIR, "logs")                       # clone_*.jsonl, batch_*.jsonl, errors.jsonl, index.jsonl
INDEX_PATH = os.path.join(LOGS_DIR, "index.jsonl")
ERRORS_PATH = os.path.join(LOGS_DIR, "errors.jsonl")
EXPORT_DIR = os.path.join(DIR, "export")                   # временные файлы для выгрузки (удаляются после отправки)
BASE_URL = "https://funpay.com/"
SUMMARY_MAX = 100                 # лимит FunPay на краткое описание
DESC_MAX = 5000                   # лимит FunPay на подробное описание
REPORT_BUDGET = 3800              # безопасный размер Telegram-сообщения
LOG_KEEP = 100                    # ротация: не более 100 последних файлов логов (clone_* + batch_*)
ERR_KEEP = 500                    # ротация errors.jsonl: последние 500 записей
LOG_PAGE = 10                     # записей на странице «📋 Логи»
LOG_EXPORT_LAST = 20              # «Выгрузить последние 20»
ZIP_MAX_BYTES = 40 * 1024 * 1024  # лимит Telegram для ботов — 50 МБ; берём с запасом
TG_FILE_MAX = 49 * 1024 * 1024
LOG_VALUE_MAX = 600               # максимум символов строкового значения в событии лога
LOG_TB_MAX = 20000                # максимум символов traceback в логе
LOG_NAME_RE = re.compile(r"^clone_\d{8}_\d{6}_\d{1,12}(?:_\d{1,3})?\.jsonl$")
BATCH_NAME_RE = re.compile(r"^batch_\d{8}_\d{6}_\d{1,12}(?:_\d{1,3})?\.jsonl$")
SENSITIVE_PARTS = ("csrf", "location", "golden", "secret", "phpsessid")
SENS_RE = re.compile(r"(?i)(golden_key|csrf[_-]?token|phpsessid|location)(['\"]?\s*[:=]\s*['\"]?)[^\s'\",;&}]+")
OUTCOME_EMOJI = {"success": "✅", "test": "🧪", "fail": "❌", "cancelled": "⏹"}
OUTCOME_TITLE = {"success": "лот создан", "test": "тест пройден (лот не создавался)", "fail": "ошибка", "cancelled": "отменено пользователем"}
LEVEL_EMOJI = {"error": "⚠️", "warn": "🔸", "info": "ℹ️"}
LOG_FILTERS = ("all", "err", "clone", "batch")
LOG_FILTER_TITLES = {"all": "Все", "err": "⚠️ Ошибки", "clone": "🔧 Клоны", "batch": "📦 Пачки"}
CLONE_SECTIONS = ("clone", "price", "auto", "en", "fields", "help")
CLONE_SECTION_TITLES = {"clone": "🔗 Клонирование", "price": "💰 Цена и количество", "auto": "🤖 Автовыдача",
                        "en": "🌐 Английский текст", "fields": "🧩 Поля лота", "help": "❓ Помощь по клонированию"}
CANCEL_EVENT = threading.Event()  # «⏹ Отменить»: общий для одиночного клонирования, пачки и «Клонировать всё»
CANCEL_LOCK = threading.RLock()   # «проверил блокировки → выставил/сбросил CANCEL_EVENT» делается атомарно
CLONE_LOCK = threading.Lock()     # одно клонирование за раз (без залпов запросов)
BATCH_LOCK = threading.Lock()     # одна пачка (клонирование по продавцу) за раз; CLONE_LOCK внутри пачки берётся на каждый лот
LOG_LOCK = threading.RLock()      # доступ к каталогу логов, index.jsonl и errors.jsonl
EXPORT_LOCK = threading.Lock()    # одна выгрузка за раз
SELLER_LOCK = threading.RLock()   # загрузка профиля продавца и кеш SELLER_LOTS_CACHE
SV_LOCK = threading.RLock()       # выбор категорий продавца (SV_SEL)
PENDING_LOCK = threading.RLock()  # pending_batch.json
ERR_LOCK = threading.RLock()      # троттлинг уведомлений об ошибках
BULK_LOCK = threading.RLock()     # сессия «🚀 Клонировать всё»
CQ_STEP_LOCK = threading.Lock()   # один шаг очереди клонирования за раз
SELLER_LOTS_CACHE: dict = {}      # seller_id -> {"at": ts, "data": {node_id: {"name", "lots"}}, "profile": UserProfile, "name": str}
SELLER_TTL = 300                  # TTL кеша лотов продавца, сек (5 минут)
SELLER_CACHE_MAX = 30             # не храним в памяти больше стольких продавцов
SV_SEL: dict = {}                 # (chat_id, user_id, seller_id) -> set(node_id) — отмеченные категории (между страницами)
SV_SEL_MAX = 200
SV_PAGE = 10                      # категорий на странице экрана выбора
SV_LARGE = 20                     # больше стольких лотов — предупреждаем, что это долго
REQ_PER_LOT = 5                   # ориентировочно запросов к FunPay на один лот (для предупреждения)
CLONE_WAIT = 180                  # сколько пачка ждёт CLONE_LOCK (идёт одиночное клонирование), сек
PENDING_KEEP = 10                 # сколько прерванных пачек помним
PROGRESS_EDIT_MIN = 2.5           # не чаще раза в 2.5 с редактируем сообщение-прогресс (защита от flood 429)
PROTECTED_LOGS: set = set()       # файлы логов активных пачек: ротация их не удаляет
RATE_CODES = (429, 403)           # HTTP-коды, при которых клонирование останавливается (rate limit / капча / блокировка)
ERR_NOTIFY_GAP = 60               # не чаще 1 уведомления об ошибке в минуту на чат
CLONE_Q_MAX_ATTEMPTS = 3          # попыток авто-клонирования одного лота
CLONE_Q_RETRY_GAP = 120           # пауза между попытками (× номер попытки), сек; поверх общего THROTTLE
CLONE_Q_PAUSE = 300               # пауза очереди после 429/капчи, сек
EXPORT_FORMAT = "sellerwatch_export"
EXPORT_VERSION = 1
EXPORT_MAX_BYTES = 5 * 1024 * 1024
EXPORT_SECTIONS = ("sellers", "settings", "clone", "chats", "queue")
EXPORT_TITLES = {"sellers": "Список продавцов (заметки, режимы, категории)",
                 "settings": "Настройки слежки",
                 "clone": "Настройки клонирования",
                 "chats": "chats (куда слать уведомления)",
                 "queue": "Очередь «Новые лоты»"}
EXPORT_DEFAULT_SEL = ("sellers", "settings", "clone", "chats")
EXPORT_SETTINGS_KEYS = ("poll_min", "remind_min", "remind_max_count", "remind_max_age_min", "history_days",
                        "notify_deleted", "on_missing", "jitter", "miss_confirm", "max_auto_delete",
                        "remind_until_done", "notify_errors")
EXPORT_SEL: dict = {}             # (chat_id, user_id) -> set(секций) для формы «Сохранить настройки»
IMPORT_PENDING: dict = {}         # (chat_id, user_id) -> {"ok": проверенные секции, "at": ts, "warn": [...]}
IMPORT_TTL = 900
BULK: dict = {}                   # активная сессия «🚀 Клонировать всё» (пусто — нет)
QUEUE_WAKE = threading.Event()    # разбудить clone_queue_worker сразу после добавления записей
CQ_STATE = {"pause_until": 0.0}   # общая пауза очереди клонирования (после 429/капчи)
ERR_NOTIFY: dict = {}             # chat_id -> {"last": ts, "skipped": n}
ERR_STATE = {"writes": 0}
CRD = None                        # Cardinal (для log_error из любых потоков)

# любая кириллица (в т.ч. украинская/белорусская), включая [а-яА-ЯёЁ]
CYR = re.compile("[\u0400-\u052F\u1C80-\u1C8F\u2DE0-\u2DFF\uA640-\uA69F]")
CORE_NAMES = {"price", "amount", "active", "auto_delivery", "secrets", "deactivate_after_sale",
              "csrf_token", "offer_id", "node_id", "location"}
SKIP_REQUIRED = CORE_NAMES            # эти поля проверяются отдельной логикой
TITLE_LABELS = {"краткое описание", "short description"}
DESC_LABELS = {"подробное описание", "detailed description", "full description"}
DEFAULT_CLONE = {
    "price_mode": "same",          # same | percent | fixed
    "price_percent": 10.0,         # +10 % (можно отрицательное)
    "price_fixed": 5.0,            # +5 (валюта аккаунта)
    "default_amount": 1,
    "test_mode": True,             # по умолчанию безопасно: сначала тест
    "auto_clone": False,           # авто-клонирование новых лотов (по умолчанию ВЫКЛ; работает только при test_mode=False)
    "notify_clone_test": False,    # в тест-режиме сообщать «🧪 Новый лот … не клонирован»
    "auto_delivery_mode": "follow",  # follow = как в оригинале | force_on | force_off
    "secrets_template": "",        # многострочный шаблон для автовыдачи (1 строка = 1 товар)
    "en_mode": "auto",             # auto = оригинал → ручной текст → словарь+транслит | strict_original
    "en_dictionary": {},           # свои пары «рус → eng», дополняют встроенный словарь
    "en_title_override": "",       # ручное EN-название (используется, если у оригинала нет чистого EN)
    "en_desc_override": "",        # ручное EN-описание (то же)
    "defaults": {},                # {"fields[xxx]": "value"} — подставляется, если в оригинале пусто
    "required_fields": [],         # дополнительные поля, которые считать обязательными
    "skip_duplicates": True,       # не создавать, если у меня уже есть активный лот с тем же RU-названием
    "auto_fill_required": "off",   # off | first_option | from_defaults — как дозаполнять пустые ОБЯЗАТЕЛЬНЫЕ поля
}
CYCLES = {"price_mode": ["same", "percent", "fixed"],
          "auto_delivery_mode": ["follow", "force_on", "force_off"],
          "en_mode": ["auto", "strict_original"],
          "auto_fill_required": ["off", "first_option", "from_defaults"]}
PRICE_MODE_TITLE = {"same": "та же", "percent": "наценка %", "fixed": "наценка +сумма"}
AD_TITLE = {"follow": "как в оригинале", "force_on": "всегда включена", "force_off": "всегда выключена"}
EN_TITLE = {"auto": "оригинал → ручной → словарь+транслит", "strict_original": "только оригинал/ручной текст"}
AUTOFILL_TITLE = {"off": "выкл", "first_option": "первая опция", "from_defaults": "только из defaults"}
HOW_TITLE = {"defaults": "из defaults", "defaults_label": "из defaults по названию поля",
             "first_option": "первая опция списка", "form_default": "значение формы по умолчанию"}
OPTS_SHOW = 6                     # сколько вариантов списка показывать в отчёте (остальные — кнопка «📋 Все варианты»)
FORM_FAIL_TTL = 600               # раздел, не отдавший форму создания, не запрашиваем повторно столько секунд
FORM_FAIL: dict = {}              # node_id -> (время, причина, что делать)
FORM_DUMP_MAX = 200_000           # максимум байт HTML-дампа страницы создания лота (logs/offeredit_<node>.html)
SERVICE_PARAMS = {"наличие", "картинки", "рейтинг продавца", "с вашего баланса спишется",
                  "скидка за оплату с баланса", "останется оплатить", "краткое описание", "short description",
                  "подробное описание", "detailed description", "full description"}   # параметры страницы лота, не относящиеся к форме
# Встроенный мини-словарь типовых фраз (ключи — в нижнем регистре). Дополняется настройкой en_dictionary.
BUILTIN_DICT = {
    "быстрая выдача": "Fast delivery", "мгновенная выдача": "Instant delivery", "автовыдача": "Auto delivery",
    "лучшая цена": "Best price", "в наличии": "In stock", "полный доступ": "Full access",
    "смена данных": "Data change", "смена почты": "Email change", "с почтой": "with email",
    "без почты": "without email", "уровень исследования": "Research level", "уровень": "Level",
    "аккаунт": "Account", "аккаунты": "Accounts", "аккаунта": "Account", "ключ": "Key", "ключи": "Keys",
    "подписка": "Subscription", "подписки": "Subscription", "месяц": "month", "месяца": "months",
    "месяцев": "months", "год": "year", "года": "years", "лет": "years", "день": "day", "дня": "days",
    "дней": "days", "час": "hour", "часа": "hours", "часов": "hours", "навсегда": "Forever",
    "гарантия": "Warranty", "гарантией": "warranty", "доступ": "Access", "почта": "Email", "почтой": "email",
    "пароль": "Password", "быстро": "Fast", "мгновенно": "Instantly", "дёшево": "Cheap", "дешево": "Cheap",
    "недорого": "Cheap", "новый": "New", "новые": "New", "новая": "New", "игра": "Game", "игры": "Games",
    "игр": "games", "прокачка": "Boosting", "буст": "Boost", "ранг": "Rank", "золото": "Gold",
    "монеты": "Coins", "скины": "Skins", "скин": "Skin", "предмет": "Item", "предметы": "Items",
    "оружие": "Weapons", "персонаж": "Character", "сервер": "Server", "регион": "Region",
    "россия": "Russia", "европа": "Europe", "снг": "CIS", "платформа": "Platform", "пополнение": "Top-up",
    "аренда": "Rental", "штук": "pcs", "шт": "pcs", "с": "with", "без": "without", "и": "and",
    "для": "for", "на": "for", "от": "from", "до": "up to",
}
_TR = {"а": "a", "б": "b", "в": "v", "г": "g", "д": "d", "е": "e", "ё": "yo", "ж": "zh", "з": "z", "и": "i",
       "й": "y", "к": "k", "л": "l", "м": "m", "н": "n", "о": "o", "п": "p", "р": "r", "с": "s", "т": "t",
       "у": "u", "ф": "f", "х": "kh", "ц": "ts", "ч": "ch", "ш": "sh", "щ": "shch", "ъ": "", "ы": "y",
       "ь": "", "э": "e", "ю": "yu", "я": "ya", "і": "i", "ї": "yi", "є": "ye", "ґ": "g", "ў": "u"}


# ───────────────────────── мелкие утилиты ─────────────────────────
def esc(t) -> str:
    return tg_utils.escape(str(t)) if tg_utils else str(t).replace("&", "&amp;").replace("<", "&lt;").replace(">", "&gt;")


def clip_text(value, limit: int) -> str:
    text = str(value or "")
    if len(text) <= limit:
        return text
    return text[:max(0, limit - 1)] + "…"


def norm(title: str) -> str:
    return " ".join(unicodedata.normalize("NFKC", title or "").casefold().split())


def mkkey(sub_id, title: str) -> str:
    return f"{sub_id}|{norm(title)}"


def sid_of(k: str) -> str:                    # короткий id для callback_data (лимит 64 байта)
    return hashlib.md5(k.encode()).hexdigest()[:8]


def plural(n: int, one: str, few: str, many: str) -> str:
    n = abs(int(n))
    if 11 <= n % 100 <= 14:
        return many
    return one if n % 10 == 1 else few if 2 <= n % 10 <= 4 else many


def fmt_min(m: int) -> str:
    if m < 60:
        return f"{m} мин"
    return f"{m // 60} ч" if m % 60 == 0 else f"{m // 60} ч {m % 60} мин"


def ago(ts) -> str:
    if not ts:
        return "ещё не проверял"
    d = int(time.time() - ts)
    return "только что" if d < 60 else f"{fmt_min(d // 60)} назад"


def seller_label(s: dict, fallback="") -> str:
    name = str(s.get("name") or fallback)
    note = str(s.get("note") or "").strip()
    return f"{name} ({note})" if note else name


def subs_set(s: dict) -> set:
    """Выбранные разделы продавца как set[int]. Нормализация «на лету»: в старом state.json
    могли оказаться строки, а sub.id из FunPayAPI — int."""
    result = set()
    for x in (s.get("subs") or []):
        try:
            result.add(int(x))
        except (TypeError, ValueError):
            continue
    return result


def normalize_funpay_url(raw) -> str | None:
    """Принимает только прямые HTTP(S)-ссылки на FunPay; не строит URL лота по догадке."""
    if not raw:
        return None
    try:
        value = str(raw).strip()
        if not value:
            return None
        if value.startswith("//"):
            value = "https:" + value
        elif not urlsplit(value).scheme:
            value = urljoin("https://funpay.com/", value)
        parts = urlsplit(value)
        host = (parts.hostname or "").lower()
        if parts.scheme.lower() not in ("https", "http"):
            return None
        if host != "funpay.com" and not host.endswith(".funpay.com"):
            return None
        if len(value) > MAX_PUBLIC_URL_LENGTH:
            return None
        if parts.scheme.lower() == "http":
            parts = parts._replace(scheme="https")
        return urlunsplit(parts)
    except Exception:
        return None


def public_lot_url(lot, seller_uid) -> str | None:
    """Берёт LotShortcut.public_link. Если Cardinal его не отдал, URL не выдумывается."""
    lot_id = getattr(lot, "id", "?")
    try:
        raw = getattr(lot, "public_link", None)
    except Exception as e:
        logger.warning(f"SellerWatch: не удалось прочитать ссылку лота {lot_id} у продавца {seller_uid}: {e!r}")
        return None
    url = normalize_funpay_url(raw)
    if url:
        return url
    reason = "public_link отсутствует" if not raw else "public_link не является допустимой ссылкой FunPay"
    logger.warning(f"SellerWatch: ссылка недоступна для лота {lot_id} у продавца {seller_uid}: {reason}.")
    return None


def lot_link_line(item: dict, title_limit: int = 70) -> str:
    title = esc(clip_text(item.get("t", "лот"), title_limit))
    url = normalize_funpay_url(item.get("url"))
    if not url:
        return f"{title} — ссылка недоступна"
    return f'<a href="{html.escape(url, quote=True)}">{title}</a>'


def normalize_offset(offset, total: int, page_size: int) -> int:
    try:
        value = max(0, int(offset))
    except (TypeError, ValueError):
        value = 0
    value = (value // page_size) * page_size
    if total and value >= total:
        value = ((total - 1) // page_size) * page_size
    return value


def add_page_nav(kb: K, offset: int, total: int, page_size: int, prefix: str):
    """Кнопки отсутствуют, если соответствующее направление недоступно."""
    row = []
    if offset > 0:
        row.append(B("⬅️ Назад", callback_data=f"{prefix}:{max(0, offset - page_size)}"))
        row.append(B("⏮️ В начало", callback_data=f"{prefix}:0"))
    if offset + page_size < total:
        row.append(B("➡️ Вперёд", callback_data=f"{prefix}:{offset + page_size}"))
    if row:
        kb.row(*row)


def local_time(ts) -> str:
    try:
        return time.strftime("%d.%m.%Y %H:%M", time.localtime(float(ts)))
    except Exception:
        return "дата неизвестна"


# ───────────────────────── хранилище ─────────────────────────
class Store:
    def __init__(self):
        self.lock = threading.RLock()
        self.data = {"v": 3, "settings": dict(DEFAULTS), "sellers": {}, "queue": {}, "last_msg": {}, "history": [],
                     "clone": copy.deepcopy(DEFAULT_CLONE), "clone_queue": {}}
        self.load()
        self._import_legacy_clone()

    def load(self):
        for path in (STATE_PATH, STATE_PATH + ".bak"):
            try:
                with open(path, encoding="utf-8") as f:
                    d = json.load(f)
                if not isinstance(d, dict):
                    raise ValueError("корень JSON не является объектом")
                if isinstance(d.get("settings"), dict):
                    self.data["settings"].update(d["settings"])
                for key in ("sellers", "queue", "last_msg"):
                    value = d.get(key, {})
                    self.data[key] = value if isinstance(value, dict) else {}
                history = d.get("history", [])
                self.data["history"] = history if isinstance(history, list) else []
                if isinstance(d.get("clone"), dict):
                    self.data["clone"].update(d["clone"])
                cq = d.get("clone_queue", {})
                self.data["clone_queue"] = cq if isinstance(cq, dict) else {}
                for key in ("legacy_clone_done", "bot_uuid"):
                    if key in d:
                        self.data[key] = d[key]
                self.data["v"] = 3
                self._migrate_records()
                logger.info(f"SellerWatch: состояние загружено ({len(self.data['sellers'])} продавцов, "
                            f"{len(self.data['queue'])} новых лотов/напоминаний).")
                return
            except FileNotFoundError:
                continue
            except Exception:
                logger.error(f"SellerWatch: не прочитал {path}, пробую копию.")
                logger.debug("TRACEBACK", exc_info=True)

    def _migrate_records(self):
        cfg = self.data["settings"]
        if cfg.get("on_missing") not in ("delete", "disable"):
            cfg["on_missing"] = "delete"
        try:
            cfg["history_days"] = int(cfg.get("history_days", 3))
        except (TypeError, ValueError):
            cfg["history_days"] = 3
        if cfg["history_days"] not in HISTORY_PERIODS:
            cfg["history_days"] = 3
        if not isinstance(cfg.get("chats"), list):
            cfg["chats"] = []
        cfg["remind_until_done"] = bool(cfg.get("remind_until_done", False))
        cfg["notify_errors"] = bool(cfg.get("notify_errors", True))
        self.data["clone"] = normalize_clone(self.data.get("clone"))
        cq = self.data.get("clone_queue")
        if not isinstance(cq, dict):
            cq = self.data["clone_queue"] = {}
        for lid, item in list(cq.items()):
            try:
                valid = isinstance(item, dict) and int(lid) > 0
            except (TypeError, ValueError):
                valid = False
            if not valid:
                cq.pop(lid, None)
                continue
            item.setdefault("t", "")
            item["source"] = item.get("source") if item.get("source") in ("auto", "manual_bulk") else "auto"
            try:
                item["attempts"] = max(0, int(item.get("attempts", 0)))
            except (TypeError, ValueError):
                item["attempts"] = 0
            item.setdefault("at", time.time())
            item.pop("bulk", None)                       # сессии «Клонировать всё» не переживают перезапуск
        for uid, seller in list(self.data["sellers"].items()):
            if not isinstance(seller, dict):
                self.data["sellers"].pop(uid, None)
                continue
            seller.setdefault("name", str(uid))
            seller.setdefault("note", "")
            seller.setdefault("mode", "all")
            seller.setdefault("subs", [])
            if not isinstance(seller["subs"], list):
                seller["subs"] = list(seller["subs"]) if isinstance(seller["subs"], (tuple, set)) else []
            seller["subs"] = sorted(subs_set(seller))             # везде int, как sub.id в FunPayAPI
            seller.setdefault("on_missing", cfg["on_missing"])
            if seller.get("on_missing") not in ("delete", "disable"):
                seller["on_missing"] = cfg["on_missing"]
            seller.setdefault("base", False)
            seller.setdefault("snap", {})
            seller.setdefault("miss", {})
            seller.setdefault("todo", {})
            seller.setdefault("pend", None)
            seller.setdefault("fail", 0)
            # "cats" ({id раздела: число активных лотов}) специально НЕ создаём: отсутствие = «ещё не знаю»
            if "cats" in seller and not isinstance(seller["cats"], dict):
                seller.pop("cats", None)
        for key, item in list(self.data["queue"].items()):
            if not isinstance(item, dict):
                self.data["queue"].pop(key, None)
                continue
            item.setdefault("url", None)
            item.setdefault("seller_name", self.data["sellers"].get(str(item.get("u")), {}).get("name", "Продавец"))
            item.setdefault("last", 0)
            item.setdefault("cnt", 0)
            item.setdefault("snooze", 0)
            item.setdefault("added", time.time())
        self.data["history"] = [x for x in self.data["history"] if isinstance(x, dict)]

    def _import_legacy_clone(self):
        """Разово переносит настройки отдельного плагина LotCloner (storage/plugins/lot_cloner/settings.json).
        test_mode / auto_clone / notify_clone_test не переносятся: безопасные значения остаются по умолчанию."""
        if self.data.get("legacy_clone_done"):
            return
        try:
            with open(LEGACY_CLONER_SETTINGS, encoding="utf-8") as f:
                raw = json.load(f)
        except FileNotFoundError:
            return
        except Exception:
            logger.error("SellerWatch: не прочитал старый settings.json LotCloner — перенос пропущен.")
            logger.debug("TRACEBACK", exc_info=True)
            return
        if not isinstance(raw, dict):
            return
        merged = dict(self.data["clone"])
        for key in DEFAULT_CLONE:
            if key in raw and key not in ("test_mode", "auto_clone", "notify_clone_test"):
                merged[key] = raw[key]
        self.data["clone"] = normalize_clone(merged)
        self.data["legacy_clone_done"] = True
        logger.info("SellerWatch: настройки клонирования перенесены из LotCloner (тест-режим оставлен ВКЛ).")
        self.save()

    def save(self):
        with self.lock:
            try:
                os.makedirs(DIR, exist_ok=True)
                tmp = STATE_PATH + ".tmp"
                with open(tmp, "w", encoding="utf-8") as f:
                    json.dump(self.data, f, ensure_ascii=False, indent=1)
                if os.path.exists(STATE_PATH):
                    shutil.copyfile(STATE_PATH, STATE_PATH + ".bak")
                os.replace(tmp, STATE_PATH)          # атомарно
            except Exception:
                logger.error("SellerWatch: не удалось сохранить состояние.")
                logger.debug("TRACEBACK", exc_info=True)


S: Store | None = None


# ───────────────────────── клиент FunPay ─────────────────────────
class Throttle:
    """Общая пауза между запросами плагина: никаких залпов."""
    def __init__(self):
        self.lock = threading.Lock()
        self.last = 0.0

    def wait(self):
        with self.lock:
            delay = self.last + random.uniform(*REQ_GAP) - time.time()
            if delay > 0:
                STOP.wait(delay)
            self.last = time.time()


THROTTLE = Throttle()


class FetchError(Exception):
    def __init__(self, kind: str, msg: str = ""):
        super().__init__(f"{kind}: {msg}")
        self.kind, self.msg = kind, msg


def fetch_titles_ex(crd: "Cardinal", uid, sub_filter: set | None):
    """→ (ник, {ключ: {"t": название, "s": id категории (int), "url": ссылка}}, {id раздела (str): число активных лотов}).
    Третий элемент — ВСЕ разделы, где у продавца есть активные лоты (без учёта sub_filter), из того же запроса.
    sub_filter нормализуется к set[int]: sub.id из FunPayAPI — int, в Store могли оказаться строки.
    Любая проблема чтения профиля = FetchError, а не пустой результат.
    """
    acc = crd.account
    flt = None
    if sub_filter is not None:
        flt = set()
        for x in sub_filter:
            try:
                flt.add(int(x))
            except (TypeError, ValueError):
                logger.warning(f"SellerWatch: продавец {uid}: пропускаю некорректный id раздела в фильтре: {x!r}")
    THROTTLE.wait()
    try:
        if "locale" in inspect.signature(acc.get_user).parameters:
            profile = acc.get_user(int(uid), locale="ru")      # названия нужны по-русски
        else:
            profile = acc.get_user(int(uid))
            logger.warning("SellerWatch: get_user без locale — названия могут быть не на русском.")
    except Exception as e:
        code = getattr(e, "status_code", None)
        if code == 404:
            raise FetchError("not_found")
        if code == 429:
            raise FetchError("rate", "429")
        raise FetchError("transient", repr(e)[:200])
    if not getattr(profile, "username", None):
        raise FetchError("broken", "в профиле нет ника (капча или смена вёрстки?)")
    if getattr(profile, "banned", False):
        raise FetchError("banned")
    try:
        profile_lots = list(profile.get_lots())
    except Exception as e:
        raise FetchError("broken", f"не удалось разобрать список лотов: {e!r}"[:200])
    out = {}
    cats = {}
    dropped = 0
    try:
        for lot in profile_lots:
            sub = getattr(lot, "subcategory", None)
            if sub is None or not getattr(sub, "is_common", True):
                continue                                              # «валюту» пропускаем
            title = (getattr(lot, "description", None) or "").strip()
            if not title:
                continue
            sub_id = int(sub.id)
            cats[str(sub_id)] = cats.get(str(sub_id), 0) + 1          # учитываем раздел независимо от фильтра
            if flt is not None and sub_id not in flt:
                dropped += 1
                continue
            try:
                lot_pk = int(lot.id)                                      # id лота нужен для клонирования
            except (TypeError, ValueError, AttributeError):
                lot_pk = None
            out[mkkey(sub_id, title)] = {"t": title, "s": sub_id, "url": public_lot_url(lot, uid), "id": lot_pk}
    except Exception as e:
        raise FetchError("broken", f"не удалось разобрать лот в профиле: {e!r}"[:200])
    if flt is not None:
        present = len(flt & {int(x) for x in cats})
        logger.info(f"SellerWatch: {profile.username}: режим «категории» — в фильтре {len(flt)} разд. "
                    f"(у продавца из них есть {present}), прошло фильтр {len(out)} лотов, отброшено {dropped}.")
    return profile.username, out, cats


def fetch_titles(crd: "Cardinal", uid, sub_filter: set | None):
    """→ (ник, {ключ: {...}}). Совместимая обёртка над fetch_titles_ex."""
    name, out, _cats = fetch_titles_ex(crd, uid, sub_filter)
    return name, out


class MyLots:
    """Кеш моих лотов по категориям (один запрос на категорию раз в MYLOTS_TTL)."""
    def __init__(self):
        self.cache: dict = {}

    def get(self, crd, sub_id, force=False):
        sub_id = int(sub_id)                                       # ключ кеша всегда int
        c = self.cache.get(sub_id)
        if c and not force and time.time() - c[0] < MYLOTS_TTL:
            return c[1]
        THROTTLE.wait()
        lots = crd.account.get_my_subcategory_lots(sub_id)         # при ошибке — исключение, а не []
        if lots is None:
            raise ValueError("get_my_subcategory_lots вернул None")
        self.cache[sub_id] = (time.time(), lots)
        return lots

    def drop(self, sub_id):
        try:
            self.cache.pop(int(sub_id), None)
        except (TypeError, ValueError):
            pass


MYLOTS = MyLots()


def have_active(lots, n: str) -> bool:
    return any(getattr(l, "active", True) and norm(l.description) == n for l in lots)


# ───────────────────────── категории продавца ─────────────────────────
def seller_cats(s: dict):
    """{id раздела (str): число активных лотов} или None, если ещё неизвестно.
    Источники: кеш s["cats"] (обновляется при каждой проверке и при добавлении продавца);
    запасной — снимок s["snap"], но только в режиме «все лоты» (иначе снимок неполный)."""
    cats = s.get("cats")
    if isinstance(cats, dict):
        result = {}
        for key, value in cats.items():
            try:
                result[str(key)] = int(value)
            except (TypeError, ValueError):
                result[str(key)] = 0
        return result
    if s.get("mode") == "all" and s.get("base") and s.get("snap"):
        counts = {}
        for item in s["snap"].values():
            sid = str(item.get("s"))
            counts[sid] = counts.get(sid, 0) + 1
        return counts
    return None


def get_view(key) -> dict:
    with CATEGORY_DRAFT_LOCK:
        v = CATEGORY_VIEW.get(key) or {}
        return {"all": bool(v.get("all")), "q": str(v.get("q") or "")}


def set_view(key, **kw):
    with CATEGORY_DRAFT_LOCK:
        v = CATEGORY_VIEW.setdefault(key, {"all": False, "q": ""})
        v.update(kw)


def clear_view(key):
    with CATEGORY_DRAFT_LOCK:
        CATEGORY_VIEW.pop(key, None)


def filter_categories(cats, counts, draft: set, view: dict):
    """cats — common_cats(); counts — seller_cats() или None; draft — выбранные id разделов.
    → [(категория, [(раздел, число лотов или None)])]. Уже выбранные разделы остаются видимыми,
    чтобы их можно было снять."""
    query = norm(view.get("q", ""))
    show_all = bool(view.get("all")) or counts is None
    result = []
    for cat, subs in cats:
        cat_match = bool(query) and query in norm(cat.name)
        keep = []
        for sc in subs:
            if not show_all and str(sc.id) not in counts and int(sc.id) not in draft:
                continue
            if query and not cat_match and query not in norm(sc.name):
                continue
            keep.append((sc, counts.get(str(sc.id)) if counts else None))
        if keep:
            result.append((cat, keep))
    return result


def refresh_seller_cats(crd, uid):
    """Один запрос профиля через THROTTLE → s["cats"]. Возвращает None при успехе или FetchError."""
    try:
        name, _titles, cats = fetch_titles_ex(crd, uid, None)
    except FetchError as e:
        return e
    s = S.data["sellers"].get(uid)
    if s is not None:
        s["name"] = name
        if cats or "cats" not in s:                  # пустой разбор не затирает прежний кеш
            s["cats"] = cats
            s["cats_at"] = time.time()
        S.save()
    return None


# ───────────────────────── уведомления ─────────────────────────
def tg_call(fn, *a, **kw):
    for attempt in (1, 2):
        try:
            return fn(*a, **kw)
        except ApiTelegramException as e:
            retry = 0
            try:
                retry = int(e.result_json.get("parameters", {}).get("retry_after", 0))
            except Exception:
                pass
            if e.error_code == 429 and attempt == 1:
                logger.warning(f"SellerWatch: Telegram просит подождать {retry} с.")
                STOP.wait(min(retry + 1, 30))
                continue
            logger.debug(f"SellerWatch: Telegram: {e}")
            return None
        except Exception:
            logger.debug("TRACEBACK", exc_info=True)
            return None


def notify(crd, text: str, kb=None, remember=False):
    tg = crd.telegram
    if not tg or S is None:
        return
    for chat in list(S.data["settings"].get("chats", [])):
        if remember:                                              # убрать прошлое напоминание
            old = S.data["last_msg"].get(str(chat))
            if old:
                tg_call(tg.bot.delete_message, chat, old)
        m = tg_call(tg.bot.send_message, chat, text, parse_mode="HTML", reply_markup=kb)
        if remember and m:
            S.data["last_msg"][str(chat)] = m.id
    if remember:
        S.save()


def record_new_events(uid, name, items: list):
    if not items:
        return
    now = time.time()
    with EVENT_LOCK:
        batch = EVENT_BATCHES.setdefault("new", {"first": now, "sellers": {}})
        seller = batch["sellers"].setdefault(str(uid), {"name": name, "count": 0, "items": []})
        seller["name"] = name or seller["name"]
        seller["count"] += len(items)
        buffered = sum(len(value.get("items", [])) for value in batch["sellers"].values())
        remaining = max(0, MAX_EVENT_LINKS - buffered)
        seller["items"].extend(dict(it) for it in items[:remaining])


def record_removed_events(uid, name, deleted: int, disabled: int):
    if not deleted and not disabled:
        return
    now = time.time()
    with EVENT_LOCK:
        batch = EVENT_BATCHES.setdefault("removed", {"first": now, "sellers": {}})
        seller = batch["sellers"].setdefault(str(uid), {"name": name, "deleted": 0, "disabled": 0})
        seller["name"] = name or seller["name"]
        seller["deleted"] += deleted
        seller["disabled"] += disabled


def format_new_batch(batch: dict):
    sellers = sorted(batch.get("sellers", {}).values(), key=lambda x: str(x.get("name", "")).casefold())
    total = sum(int(x.get("count", 0)) for x in sellers)
    lines = [f"🆕 Добавлено в список {total} {plural(total, 'новый лот', 'новых лота', 'новых лотов')}:"]
    all_items = []
    hidden_sellers = 0
    seller_lines = 0
    for seller in sellers:
        count = int(seller.get("count", 0))
        line = (f"• {esc(clip_text(seller.get('name', 'Продавец'), 55))} — {count} "
                f"{plural(count, 'лот', 'лота', 'лотов')}")
        if seller_lines < 20 and len("\n".join(lines)) + len(line) < 2200:
            lines.append(line)
            seller_lines += 1
        else:
            hidden_sellers += 1
        all_items.extend((seller.get("name", "Продавец"), it) for it in seller.get("items", []))
    if hidden_sellers:
        lines.append(f"…и ещё {hidden_sellers} продавцов.")
    if all_items:
        lines.append("\nНовые лоты:")
    displayed = 0
    for seller_name, item in all_items:
        if displayed >= MAX_EVENT_LINKS:
            break
        line = f"• {lot_link_line(item, 55)} — {esc(clip_text(seller_name, 45))}"
        if len("\n".join(lines)) + len(line) > 3450:
            break
        lines.append(line)
        displayed += 1
    skipped = max(0, total - displayed)
    if skipped:
        lines.append(f"…ещё {skipped} — в списке новых лотов.")
    lines.append("\nПерейти к списку:")
    kb = K().add(B("🆕 Открыть новые лоты", callback_data="sw:nw:0"))
    return "\n".join(lines), kb


def format_removed_batch(batch: dict):
    sellers = sorted(batch.get("sellers", {}).values(), key=lambda x: str(x.get("name", "")).casefold())
    total = sum(int(x.get("deleted", 0)) + int(x.get("disabled", 0)) for x in sellers)
    lines = [f"🗂 Действия по пропавшим лотам: {total} {plural(total, 'лот', 'лота', 'лотов')}."]
    shown = 0
    for seller in sellers:
        name = esc(clip_text(seller.get("name", "Продавец"), 80))
        parts = []
        deleted, disabled = int(seller.get("deleted", 0)), int(seller.get("disabled", 0))
        if deleted:
            parts.append(f"удалено {deleted} {plural(deleted, 'лот', 'лота', 'лотов')}")
        if disabled:
            parts.append(f"выключено {disabled} {plural(disabled, 'лот', 'лота', 'лотов')}")
        line = f"• {name}: {', '.join(parts)}"
        if shown < 25 and len("\n".join(lines)) + len(line) < 3500:
            lines.append(line)
            shown += 1
    if len(sellers) > shown:
        lines.append(f"…и ещё {len(sellers) - shown} продавцов.")
    lines.append("\nПерейти к списку:")
    kb = K().add(B("🗂 Открыть историю", callback_data="sw:hist:0"))
    return "\n".join(lines), kb


def flush_event_batches(crd, force=False):
    now = time.time()
    ready = []
    with EVENT_LOCK:
        for kind, batch in list(EVENT_BATCHES.items()):
            if force or now - batch.get("first", now) >= EVENT_BATCH_SECONDS:
                ready.append((kind, EVENT_BATCHES.pop(kind)))
    for kind, batch in ready:
        if kind == "new":
            text, kb = format_new_batch(batch)
        elif kind == "cloned":
            text, kb = format_cloned_batch(batch)
        else:
            text, kb = format_removed_batch(batch)
        notify(crd, text, kb)


# ───────────────────────── история и очередь ─────────────────────────
def prune_history(save=True):
    if S is None:
        return False
    history = S.data.setdefault("history", [])
    days = int(S.data["settings"].get("history_days", 3))
    cutoff = time.time() - days * 86400
    kept = []
    for item in history:
        try:
            if float(item.get("at", 0)) >= cutoff:
                kept.append(item)
        except (TypeError, ValueError):
            continue
    if len(kept) > MAX_HISTORY:
        kept = sorted(kept, key=lambda x: float(x.get("at", 0)))[-MAX_HISTORY:]
    changed = len(kept) != len(history)
    if changed:
        removed = len(history) - len(kept)
        S.data["history"] = kept
        logger.info(f"SellerWatch: очистил историю: удалено {removed} старых/лишних записей.")
        if save:
            S.save()
    return changed


def maybe_prune_history():
    global LAST_HISTORY_PRUNE
    now = time.time()
    if now - LAST_HISTORY_PRUNE < 60:
        return
    LAST_HISTORY_PRUNE = now
    prune_history(save=True)


def append_history(uid, seller_name, item: dict, action: str, event_id: str, lot_id):
    if S is None:
        return
    history = S.data.setdefault("history", [])
    if not any(str(old.get("id")) == str(event_id) for old in history):
        history.append({"id": event_id, "t": item.get("t", "лот"), "action": action,
                        "at": time.time(), "u": str(uid), "seller_name": seller_name,
                        "lot_id": str(lot_id)})
    prune_history(save=False)


def remove_queued_for_source(k: str, uid: str, reason: str):
    if S is None:
        return False
    with QUEUE_LOCK:
        item = S.data["queue"].get(k)
        if not item or str(item.get("u")) != str(uid):
            return False
        S.data["queue"].pop(k, None)
    logger.info(f"SellerWatch: удалил «{item.get('t', k)}» из новых лотов/напоминаний "
                f"({reason}, продавец {item.get('seller_name', uid)}).")
    return True


def prune_queue_outside_filter(uid, subs: set, reason: str) -> int:
    """Убирает из списка новых лотов записи продавца из разделов, которых нет в его фильтре категорий."""
    removed = 0
    with QUEUE_LOCK:
        for k, item in list(S.data["queue"].items()):
            if str(item.get("u")) != str(uid):
                continue
            try:
                sub = int(item.get("s"))
            except (TypeError, ValueError):
                continue
            if sub not in subs:
                S.data["queue"].pop(k, None)
                removed += 1
    if removed:
        logger.info(f"SellerWatch: продавец {uid}: убрал из списка новых лотов {removed} шт. "
                    f"из разделов вне фильтра категорий ({reason}).")
    return removed


def rehome_queued_item(k: str, uid: str, other):
    if not other:
        return False
    other_uid, other_seller = other
    other_item = other_seller.get("snap", {}).get(k, {})
    with QUEUE_LOCK:
        queued = S.data["queue"].get(k)
        if not queued or str(queued.get("u")) != str(uid):
            return False
        queued.update(u=int(other_uid), seller_name=other_seller.get("name", other_uid),
                      url=other_item.get("url"), lid=other_item.get("id") or queued.get("lid"))
    logger.info(f"SellerWatch: перенёс «{queued.get('t', k)}» в список продавца "
                f"{other_seller.get('name', other_uid)} — у него лот ещё есть.")
    return True


def reconcile_queue_for_missing(k: str, uid: str, reason: str):
    other = find_elsewhere(k, uid)
    if other:
        rehome_queued_item(k, uid, other)
        return
    remove_queued_for_source(k, uid, reason)


def schedule(s: dict, ok: bool):
    cfg = S.data["settings"]
    base = max(cfg["poll_min"], MIN_POLL_MIN) * 60
    if ok:
        j = cfg["jitter"]
        s["next_at"] = time.time() + base * random.uniform(1 - j, 1 + j)
    else:
        s["next_at"] = time.time() + min(base * (2 ** min(s.get("fail", 1), 6)), MAX_BACKOFF)


def find_elsewhere(k: str, except_uid: str):
    for other_uid, seller in S.data["sellers"].items():
        if str(other_uid) != str(except_uid) and k in seller.get("snap", {}):
            return str(other_uid), seller
    return None


def elsewhere(k: str, except_uid: str) -> bool:
    return find_elsewhere(k, except_uid) is not None


def enqueue_new(crd, uid, name, items: list, strict: bool = False, auto: bool = False) -> int:
    """Ставит новые лоты в общий список. Возвращает, сколько реально добавлено.
    Лот, который у меня уже есть (have_active в том же разделе), не добавляется.
    strict=False: если мои лоты прочитать не удалось — лот всё равно ставится в список (как раньше).
    strict=True (полная сверка при ручной проверке): при сбое чтения моих лотов лот пропускается,
    чтобы не завалить список ложными «новыми».
    auto=True (только для реально новых лотов из диффа): добавленные лоты ставятся в очередь авто-клонирования."""
    enqueued = []
    failed_subs = set()                                       # разделы, где чтение моих лотов уже упало
    for it in items:
        try:
            sub_id = int(it["s"])
            title = it["t"]
        except (KeyError, TypeError, ValueError):
            continue
        k = mkkey(sub_id, title)
        with QUEUE_LOCK:
            if k in S.data["queue"]:
                continue                                      # один источник данных, идемпотентно
        if sub_id not in failed_subs:
            try:
                if have_active(MYLOTS.get(crd, sub_id), norm(title)):
                    continue                                  # у меня уже есть
            except Exception:
                failed_subs.add(sub_id)
                logger.warning(f"SellerWatch: не смог проверить мои лоты (раздел {sub_id}).")
                logger.debug("TRACEBACK", exc_info=True)
        if sub_id in failed_subs:
            if strict:
                continue                                      # не уверен, что лота у меня нет — не добавляю
            logger.warning(f"SellerWatch: не смог проверить мои лоты для «{title}», ставлю в список.")
        entry = {"t": title, "n": norm(title), "s": sub_id, "u": int(uid),
                 "seller_name": name, "url": it.get("url"), "added": time.time(),
                 "last": 0, "cnt": 0, "snooze": 0, "lid": it.get("id")}
        with QUEUE_LOCK:
            if k in S.data["queue"]:
                continue
            S.data["queue"][k] = entry
        enqueued.append(entry)
        logger.info(f"SellerWatch: новый лот «{title}» (продавец {name}) добавлен в общий список/очередь.")
    S.save()
    if enqueued:
        record_new_events(uid, name, enqueued)
        if auto:
            try:
                auto_clone_enqueue(crd, uid, name, enqueued)
            except Exception as e:                            # сбой клонирования не должен ронять проверку продавца
                logger.error("SellerWatch: не удалось поставить новые лоты в очередь авто-клонирования.")
                logger.debug("TRACEBACK", exc_info=True)
                log_error("seller_watch", f"авто-клонирование (постановка в очередь): {e!r}", uid=uid,
                          step="auto_clone", tb=traceback.format_exc())
    return len(enqueued)


def _run_todo_locked(crd, uid: str, forced=False):
    """Выполняет отложенное действие. Любой сбой чтения оставляет запись для следующей попытки."""
    s = S.data["sellers"].get(uid)
    if not s or not s.get("todo"):
        return
    cfg = S.data["settings"]
    policy = s.get("on_missing", cfg.get("on_missing", "delete"))
    targets, drop = [], []
    lots_by_sub = {}
    failed_subs = set()
    for k, it in list(s["todo"].items()):
        other = find_elsewhere(k, uid)
        if other:
            drop.append(k)
            rehome_queued_item(k, uid, other)
            logger.info(f"SellerWatch: «{it['t']}» ещё есть у другого продавца — мои лоты не трогаю.")
            continue
        sub_id = it["s"]
        if sub_id not in lots_by_sub and sub_id not in failed_subs:
            try:
                lots = MYLOTS.get(crd, sub_id, force=True)
                if lots is None:
                    raise ValueError("get_my_subcategory_lots вернул None")
                lots_by_sub[sub_id] = lots
            except Exception:
                failed_subs.add(sub_id)
                logger.warning(f"SellerWatch: не прочитал мои лоты (раздел {sub_id}), попробую позже.")
                logger.debug("TRACEBACK", exc_info=True)
        if sub_id in failed_subs:
            continue                                              # все записи раздела остаются в todo
        try:
            mine = [lot for lot in lots_by_sub[sub_id] if norm(lot.description) == norm(it["t"])]
        except Exception:
            failed_subs.add(sub_id)
            logger.warning(f"SellerWatch: не смог сравнить мои лоты в разделе {sub_id}; действие отложено.")
            logger.debug("TRACEBACK", exc_info=True)
            continue
        if not mine:
            drop.append(k)
            remove_queued_for_source(k, uid, "оригинал исчез у продавца")
            logger.info(f"SellerWatch: мой аналог «{it['t']}» уже отсутствует; действие не выполнял.")
        elif len(mine) > 1:
            drop.append(k)
            remove_queued_for_source(k, uid, "оригинал исчез у продавца; мои совпадения неоднозначны")
            notify(crd, f"⚠️ У вас несколько лотов «{esc(it['t'])}» — не знаю, какой убирать. Ничего не трогал.")
        else:
            targets.append((k, it, mine[0]))
    for k in drop:
        s["todo"].pop(k, None)
    if len(targets) > cfg["max_auto_delete"] and not forced:
        s["pend"] = {"why": "many", "n": len(targets), "action": policy}
        log_error("seller_watch", f"Пропало сразу {len(targets)} лотов у «{s.get('name', uid)}» — действие «{policy}» "
                                  f"отложено до подтверждения", uid=uid, step="run_todo", level="warn")
        S.save()
        action_text = "удалить" if policy == "delete" else "выключить"
        notify(crd, f"🛟 У «{esc(s['name'])}» пропало сразу {len(targets)} лотов — это много. "
                    f"Ничего не сделал. Применить действие «{action_text}» к вашим аналогам?",
               K().row(B(f"✅ Да, {action_text}", callback_data=f"sw:ok:{uid}"),
                       B("❌ Нет, оставить", callback_data=f"sw:no:{uid}")))
        return
    deleted = disabled = 0
    for k, it, lot in targets:
        try:
            action_id = it.setdefault("action_id", uuid.uuid4().hex)
            S.save()                                      # сохраняем идентификатор до внешнего действия
            THROTTLE.wait()
            if policy == "disable":
                fields = crd.account.get_lot_fields(int(lot.id))
                fields.active = False
                THROTTLE.wait()
                crd.account.save_lot(fields)              # штатный API Cardinal для деактивации
                verb, action = "Выключил", "disabled"
                disabled += 1
            else:
                crd.account.delete_lot(int(lot.id))
                verb, action = "Удалил", "deleted"
                deleted += 1
            append_history(uid, s.get("name", uid), it, action, action_id, lot.id)
            s["todo"].pop(k, None)
            remove_queued_for_source(k, uid, "мой аналог удалён/выключен")
            MYLOTS.drop(it["s"])
            S.save()
            logger.info(f"SellerWatch: {verb} мой лот {lot.id} «{it['t']}» — у «{s['name']}» его больше нет.")
            log_error("seller_watch", f"{verb} мой лот «{clip_text(it['t'], 80)}» — у «{s['name']}» его больше нет",
                      uid=uid, lot_id=lot.id, step=f"auto_{action}", level="info")
            STOP.wait(1.0)
        except Exception as e:
            logger.error(f"SellerWatch: не удалось убрать/выключить лот {getattr(lot, 'id', '?')}.")
            logger.debug("TRACEBACK", exc_info=True)      # останется в todo — повторим
            log_error("seller_watch", f"не удалось убрать/выключить мой лот «{clip_text(it.get('t', ''), 60)}»: {e!r}",
                      uid=uid, lot_id=getattr(lot, "id", None), step="run_todo", tb=traceback.format_exc())
    if cfg.get("notify_deleted", True) and (deleted or disabled):
        record_removed_events(uid, s.get("name", uid), deleted, disabled)


def run_todo(crd, uid: str, forced=False):
    """Сериализует необратимые действия: подтверждение и цикл не удалят один лот параллельно."""
    with TODO_LOCK:
        return _run_todo_locked(crd, uid, forced)


def _process_seller(crd, uid: str, manual: bool = False):
    """manual=True («Проверить сейчас» / «Проверить всех»): кроме реально новых лотов в «Новые лоты»
    ставятся и все текущие лоты продавца, которых нет у меня (полная сверка по названию и разделу)."""
    cfg = S.data["settings"]
    s = S.data["sellers"].get(uid)
    if not s:
        return
    subs = subs_set(s) if s["mode"] == "cat" else None
    if subs is not None and not subs:
        RESULTS[uid] = {"status": "ok", "added": 0, "gone": 0, "total": 0, "empty": True}
        return schedule(s, True)
    s.setdefault("todo", {})
    try:
        name, new, cats = fetch_titles_ex(crd, uid, subs)
    except FetchError as e:
        RESULTS[uid] = {"status": "error", "kind": e.kind}
        s["fail"] = s.get("fail", 0) + 1
        logger.warning(f"SellerWatch: продавец {uid}: {e} (подряд: {s['fail']}). Снимок не тронут.")
        if s["fail"] == 3 or (e.kind == "broken" and s["fail"] == 1):     # в журнал — не каждый раз; в чат уже пишет notify
            log_error("seller_watch", f"{human_err(e)} ({e.kind}: {clip_text(e.msg, 120)})", uid=uid,
                      step="fetch_titles", level="warn")
        if s["fail"] == 3:
            notify(crd, f"⚠️ Не могу проверить «{esc(s.get('name', uid))}» уже 3 раза подряд "
                        f"({esc(human_err(e))}). Ваши лоты не трогаю, попробую позже.")
        schedule(s, False)
        return S.save()
    s.update(name=name, fail=0, last_ok=time.time())
    if cats or "cats" not in s:                               # кеш разделов продавца для выбора категорий
        s["cats"] = cats
        s["cats_at"] = time.time()
    if subs is not None:                                      # защита: в списке новых не должно быть чужих разделов
        prune_queue_outside_filter(uid, subs, "проверка продавца")
    old = s.get("snap", {})
    logger.info(f"SellerWatch: {name}: спарсил {len(new)} лотов (в памяти {len(old)}).")
    if not s.get("base"):                                     # базовый снимок — без диффа
        s.update(snap=new, base=True, miss={}, pend=None)
        schedule(s, True)
        S.save()
        queued_new = 0
        if manual and new:                                    # ручная проверка: сверка с моими лотами
            queued_new = enqueue_new(crd, uid, name, list(new.values()), strict=True)
        RESULTS[uid] = {"status": "baseline", "added": queued_new, "gone": 0, "total": len(new)}
        return notify(crd, f"👀 Запомнил {len(new)} {plural(len(new), 'лот', 'лота', 'лотов')} у «{esc(name)}». "
                           f"Дальше сообщу об изменениях.")
    gone = [k for k in old if k not in new]
    added = [k for k in new if k not in old]
    suspicious = (old and not new) or (len(old) >= 6 and len(gone) > 0.5 * len(old))
    if suspicious:
        RESULTS[uid] = {"status": "suspicious", "added": 0, "gone": len(gone), "total": len(new)}
        s["pend"] = {"why": "mass", "gone": gone}
        logger.warning(f"SellerWatch: {name}: подозрительный дифф ({len(gone)} из {len(old)}) — жду подтверждения.")
        log_error("seller_watch", f"Подозрительный дифф у «{name}»: пропало {len(gone)} из {len(old)} лотов — "
                                  f"ничего не удалено, жду подтверждения", uid=uid, step="diff", level="warn")
        if not s.get("asked"):
            s["asked"] = True
            notify(crd, f"🛟 У «{esc(name)}» пропало {len(gone)} из {len(old)} лотов сразу. "
                        f"Похоже на сбой FunPay — ничего не удаляю и не выключаю. Это правда?",
                   K().row(B("✅ Да, это правда", callback_data=f"sw:ok:{uid}"),
                           B("❌ Нет, подождать", callback_data=f"sw:no:{uid}")))
        schedule(s, True)
        return S.save()
    s["asked"] = False
    miss = s.setdefault("miss", {})
    for k in list(miss):
        if k not in gone:
            miss.pop(k)                                       # лот вернулся
    confirmed = []
    for k in gone:
        miss[k] = miss.get(k, 0) + 1
        if miss[k] >= cfg["miss_confirm"]:
            confirmed.append(k)
    snap = dict(new)
    for k in gone:
        if k not in confirmed:
            snap[k] = old[k]                                  # ещё не подтверждено — помним
    for k in confirmed:
        miss.pop(k, None)
        s["todo"][k] = old[k]                                 # сохраняем ДО действий
        logger.info(f"SellerWatch: у {name} подтверждено исчезновение «{old[k]['t']}»; поставил в обработку.")
    s["snap"] = snap
    for k in confirmed:
        reconcile_queue_for_missing(k, uid, "исчезновение подтверждено сверкой")
    schedule(s, True)
    S.save()
    queued_new = 0
    if added:
        queued_new = enqueue_new(crd, uid, name, [new[k] for k in added], auto=True)
    if manual:                                                # ручная проверка: остальные текущие лоты — строгая сверка
        added_set = set(added)
        rest = [new[k] for k in new if k not in added_set]
        if rest:
            queued_new += enqueue_new(crd, uid, name, rest, strict=True)
    RESULTS[uid] = {"status": "ok", "added": queued_new, "gone": len(gone), "total": len(new)}
    run_todo(crd, uid)
    S.save()


def process_seller(crd, uid: str, min_age: float = 0, manual: bool = False):
    """Проверка одного продавца. Сериализована PROCESS_LOCK: цикл опроса и «Проверить всех»
    не проверят одного продавца параллельно. min_age>0 — пропустить, если проверяли свежее min_age сек
    (проверка выполняется уже под замком, поэтому гонка с циклом опроса исключена).
    → {"status": ok|baseline|suspicious|error|skipped, "added": n, "gone": n, "total": n}"""
    uid = str(uid)
    with PROCESS_LOCK:
        RESULTS.pop(uid, None)
        s = S.data["sellers"].get(uid)
        if s and min_age and time.time() - float(s.get("last_ok") or 0) < min_age:
            return {"status": "skipped"}
        _process_seller(crd, uid, manual)
        return RESULTS.pop(uid, None) or {"status": "skipped"}


def human_err(e: FetchError) -> str:
    return {"not_found": "такого продавца нет", "rate": "FunPay просит подождать",
            "banned": "аккаунт заблокирован", "broken": "страница не разобралась"}.get(e.kind, "FunPay не отвечает")


def pick_due():
    now = time.time()
    due = [(s.get("next_at", 0), u) for u, s in S.data["sellers"].items() if s.get("next_at", 0) <= now]
    return min(due)[1] if due else None


def enabled(crd) -> bool:
    try:
        return crd.plugins[UUID].enabled
    except Exception:
        return False


def poll_loop(crd):
    logger.info("SellerWatch: опрос запущен.")
    while not STOP.wait(5):
        try:
            if enabled(crd) and crd.account.is_initiated:
                uid = pick_due()
                if uid:
                    process_seller(crd, uid)
            flush_event_batches(crd)
            flush_error_summary(crd)
            maybe_prune_history()
        except Exception as e:
            logger.error("SellerWatch: ошибка цикла опроса (продолжаю).")
            logger.debug("TRACEBACK", exc_info=True)
            bad = locals().get("uid")
            log_error("poll", f"ошибка цикла опроса: {e!r}", uid=bad, step="poll_loop", tb=traceback.format_exc())
            seller = S.data["sellers"].get(str(bad)) if bad else None
            if seller is not None:
                seller["next_at"] = time.time() + 300          # не долбить проблемного продавца каждые 5 секунд


# ───────────────────────── «Проверить сейчас» / «Проверить всех сейчас» ─────────────────────────
def format_check_all_report(st: dict) -> str:
    checked = st["checked"]
    if checked:
        lines = [f"✅ Проверил {checked} {plural(checked, 'продавца', 'продавцов', 'продавцов')}: "
                 f"у {st['new']} новые лоты, у {st['gone']} пропали, у {st['same']} без изменений"]
    else:
        lines = ["ℹ️ Никого не проверил."]
    added_total = int(st.get("added_total", 0))
    if added_total > 0:
        lines.append(f"🆕 Добавлено в «Новые лоты»: {added_total} {plural(added_total, 'лот', 'лота', 'лотов')}")
    if st["skipped"]:
        lines.append(f"⏭ Пропустил {st['skipped']} — их проверяли меньше {MIN_POLL_MIN} мин назад.")
    if st["error"]:
        lines.append(f"⚠️ Не смог проверить {st['error']} {plural(st['error'], 'продавца', 'продавцов', 'продавцов')}. "
                     f"Ваши лоты не трогал, повторю по расписанию.")
    if st["left"]:
        lines.append(f"⏸ FunPay просит подождать — остановился, не дошёл до {st['left']}.")
    if st["suspicious"]:
        lines.append(f"🛟 У {st['suspicious']} пропало подозрительно много лотов — ничего не трогал, жду вашего ответа.")
    if st["gone"] > st["suspicious"]:
        lines.append("ℹ️ Пропажу сначала подтверждаю повторной проверкой, и только потом трогаю ваши лоты.")
    return "\n".join(lines)


def check_all_worker(crd, bot, chat_id, uids: list):
    """Последовательно, без залпов (между запросами — THROTTLE внутри fetch_titles_ex), в отдельном потоке."""
    st = {"checked": 0, "new": 0, "gone": 0, "same": 0, "error": 0, "skipped": 0, "suspicious": 0, "left": 0,
          "added_total": 0}
    try:
        for index, uid in enumerate(uids):
            if STOP.is_set():
                return
            if uid not in S.data["sellers"]:
                continue                                      # удалён, пока шёл проход
            try:
                res = process_seller(crd, uid, min_age=CHECK_ALL_MIN_AGE, manual=True) or {}
            except Exception as e:
                logger.error(f"SellerWatch: ошибка при проверке продавца {uid} (продолжаю проход).")
                logger.debug("TRACEBACK", exc_info=True)
                log_error("seller_watch", f"ошибка при проверке продавца: {e!r}", uid=uid, step="check_all",
                          tb=traceback.format_exc())
                res = {"status": "error"}
            status = res.get("status", "skipped")
            if status == "skipped":
                st["skipped"] += 1
            elif status == "error":
                st["error"] += 1
                if res.get("kind") == "rate":                 # FunPay просит паузу — не продолжаем давить
                    st["left"] = len(uids) - index - 1
                    break
            else:
                st["checked"] += 1
                added, gone = int(res.get("added", 0)), int(res.get("gone", 0))
                st["added_total"] += added
                if status == "suspicious":
                    st["suspicious"] += 1
                if added:
                    st["new"] += 1
                if gone:
                    st["gone"] += 1
                if not added and not gone:
                    st["same"] += 1
    except Exception as e:
        logger.error("SellerWatch: проход «Проверить всех» завершился ошибкой.")
        logger.debug("TRACEBACK", exc_info=True)
        log_error("seller_watch", f"проход «Проверить всех» завершился ошибкой: {e!r}", step="check_all",
                  tb=traceback.format_exc())
    finally:
        CHECK_ALL_RUNNING.clear()
    kb = K().row(B("🆕 Новые лоты", callback_data="sw:nw:0"), B("📋 Мои продавцы", callback_data="sw:sl:0"))
    tg_call(bot.send_message, chat_id, format_check_all_report(st), parse_mode="HTML", reply_markup=kb)


def format_check_one_report(label: str, res: dict) -> str:
    name = esc(clip_text(label, 80))
    status = res.get("status", "skipped")
    total, added, gone = int(res.get("total", 0)), int(res.get("added", 0)), int(res.get("gone", 0))
    if status == "error":
        return (f"⚠️ Не смог проверить «{name}» ({esc(human_err(FetchError(res.get('kind', 'transient'))))}). "
                f"Ваши лоты не трогал, повторю по расписанию.")
    if status == "suspicious":
        return (f"🛟 У «{name}» пропало подозрительно много лотов ({gone}). "
                f"Ничего не трогал, жду вашего ответа.")
    if status == "skipped":
        return f"ℹ️ Проверка «{name}» пропущена (продавец удалён или проверка не состоялась)."
    if res.get("empty"):
        return f"ℹ️ У «{name}» не выбраны категории — проверять нечего."
    text = (f"✅ Проверил «{name}»: {total} {plural(total, 'лот', 'лота', 'лотов')}, "
            f"из них {added} новых в списке")
    if status == "baseline":
        text += "\nℹ️ Это первая проверка: текущие лоты запомнил, об изменениях сообщу."
    if gone:
        text += (f"\nℹ️ Пропало лотов: {gone}. Пропажу сначала подтверждаю повторной проверкой, "
                 f"и только потом трогаю ваши лоты.")
    return text


def check_one_worker(crd, bot, chat_id, uid: str):
    """«Проверить сейчас» в карточке: тот же process_seller, что и у «Проверить всех», но для одного uid."""
    res = {"status": "error"}
    try:
        res = process_seller(crd, uid, manual=True) or {"status": "skipped"}
    except Exception as e:
        logger.error(f"SellerWatch: ошибка при проверке продавца {uid}.")
        logger.debug("TRACEBACK", exc_info=True)
        log_error("seller_watch", f"ошибка при проверке продавца: {e!r}", uid=uid, step="check_one",
                  tb=traceback.format_exc())
    finally:
        with CHECK_ONE_LOCK:
            CHECK_ONE_RUNNING.discard(uid)
    seller = S.data["sellers"].get(uid) or {}
    label = seller_label(seller, uid) if seller else uid
    kb = K().row(B("🆕 Новые лоты", callback_data="sw:nw:0"),
                 B("👤 Карточка", callback_data=f"sw:sc:{uid}") if seller else B("📋 Мои продавцы", callback_data="sw:sl:0"))
    tg_call(bot.send_message, chat_id, format_check_one_report(label, res), parse_mode="HTML", reply_markup=kb)


# ───────────────────────── напоминания ─────────────────────────
def queued_source_status(k: str, item: dict) -> str:
    """Для режима «до победного»: 'alive' — лот ещё есть у продавца-источника (или у другого — тогда переношу запись),
    'gone' — лота у продавцов нет, 'unknown' — снимок продавца ещё не построен (не удаляем)."""
    uid = str(item.get("u"))
    seller = S.data["sellers"].get(uid)
    if seller is not None:
        if not seller.get("base"):
            return "unknown"                                  # снимок сброшен/не построен — не делаем выводов
        if k in seller.get("snap", {}):
            return "alive"
    other = find_elsewhere(k, uid)
    if other:
        rehome_queued_item(k, uid, other)
        return "alive"
    return "gone"


def remind_tick(crd):
    cfg, q, now = S.data["settings"], S.data["queue"], time.time()
    every = max(cfg["remind_min"], MIN_REMIND_MIN) * 60
    until_done = bool(cfg.get("remind_until_done", False))
    with QUEUE_LOCK:
        due = [(k, dict(it)) for k, it in q.items() if it.get("snooze", 0) <= now and now - it.get("last", 0) >= every]
    if not due:
        return
    created, expired, alive, vanished = [], [], [], []
    for k, old_item in due:
        with QUEUE_LOCK:
            it = q.get(k)
            if it is None:
                continue
        it = dict(it)
        if until_done:                                        # плавное увеличение интервала: x1, x2, x4, x8
            factor = min(2 ** (int(it.get("cnt", 0)) // 5), 8)
            if now - float(it.get("last", 0) or 0) < every * factor:
                continue
        try:
            lots = MYLOTS.get(crd, it["s"])
            if have_active(lots, it["n"]):
                with QUEUE_LOCK:
                    q.pop(k, None)
                created.append(it)
                logger.info(f"SellerWatch: вижу созданный вами лот «{it['t']}», убрал из общего списка.")
                continue
        except Exception:
            logger.debug("SellerWatch: не проверил мои лоты, напомню как обычно.")
        if until_done and queued_source_status(k, it) == "gone":
            with QUEUE_LOCK:
                q.pop(k, None)
            vanished.append(it)
            logger.info(f"SellerWatch: «{it['t']}» пропал у продавца — убрал из списка напоминаний.")
            continue
        it["cnt"] = int(it.get("cnt", 0)) + 1
        it["last"] = now
        if not until_done and (it["cnt"] > cfg["remind_max_count"] or now - it["added"] > cfg["remind_max_age_min"] * 60):
            with QUEUE_LOCK:
                q.pop(k, None)
            expired.append(it)
            logger.info(f"SellerWatch: прекратил напоминания о «{it['t']}» по возрасту/числу напоминаний.")
        else:
            with QUEUE_LOCK:
                if k in q:
                    q[k].update(cnt=it["cnt"], last=it["last"])
                    alive.append(dict(q[k]))
    S.save()
    parts = []
    if created:
        titles = ", ".join(f"«{esc(clip_text(i['t'], 60))}»" for i in created[:MAX_LIST])
        more = f" и ещё {len(created) - MAX_LIST}" if len(created) > MAX_LIST else ""
        parts.append("✅ Вижу, что вы создали: " + titles + more)
    if alive:
        lines = []
        for index, item in enumerate(alive[:MAX_LIST]):
            title = lot_link_line(item, 55) if index < 4 else esc(clip_text(item["t"], 55))
            counter = f"напоминание №{item['cnt']}" if until_done else f"{item['cnt']} из {cfg['remind_max_count']}"
            lines.append(f"• {title} ({counter})")
        more = f"\n…и ещё {len(alive) - MAX_LIST}" if len(alive) > MAX_LIST else ""
        parts.append(f"🔔 Не забудьте создать лоты ({len(alive)}):\n" + "\n".join(lines) + more)
    if vanished:
        titles = ", ".join(f"«{esc(clip_text(i['t'], 60))}»" for i in vanished[:MAX_LIST])
        more = f" и ещё {len(vanished) - MAX_LIST}" if len(vanished) > MAX_LIST else ""
        parts.append("🗑 Лот пропал у продавца, убрал из списка: " + titles + more)
    if expired:
        titles = ", ".join(f"«{esc(clip_text(i['t'], 60))}»" for i in expired[:MAX_LIST])
        more = f" и ещё {len(expired) - MAX_LIST}" if len(expired) > MAX_LIST else ""
        parts.append("⌛ Перестал напоминать про: " + titles + more)
    if parts:
        kb = K(row_width=1).add(B("🆕 Открыть новые лоты", callback_data="sw:nw:0"),
                                B("😴 Отложить всё на 1 час", callback_data="sw:snz"))
        notify(crd, "\n\n".join(parts), kb if alive else None, remember=True)  # ОДНО сообщение за тик


def remind_loop(crd):
    while not STOP.wait(10):
        try:
            if enabled(crd) and crd.account.is_initiated and S.data["queue"]:
                remind_tick(crd)
        except Exception as e:
            logger.error("SellerWatch: ошибка цикла напоминаний (продолжаю).")
            logger.debug("TRACEBACK", exc_info=True)
            log_error("remind", f"ошибка цикла напоминаний: {e!r}", step="remind_loop", tb=traceback.format_exc())


# ═════════════════════════ КЛОНИРОВАНИЕ (перенесено из LotCloner v0.4.0) ═════════════════════════
# ───────────────────────── мелкие утилиты ─────────────────────────
def clip(value, limit: int) -> str:
    text = str(value or "")
    return text if len(text) <= limit else text[:max(0, limit - 1)] + "…"
def nlabel(s: str) -> str:
    s = (s or "").casefold().replace("ё", "е").replace("*", " ").replace(":", " ")
    return " ".join(s.split())
def find_cyrillic(text: str) -> str | None:
    """Возвращает фрагмент вокруг первой кириллической буквы или None."""
    m = CYR.search(text or "")
    if not m:
        return None
    a, b = max(0, m.start() - 15), min(len(text), m.end() + 25)
    return text[a:b].replace("\n", " ")
def to_float(v, default=0.0) -> float:
    try:
        x = float(str(v).replace(",", ".").replace(" ", ""))
        return x if math.isfinite(x) else default
    except (TypeError, ValueError):
        return default
def clip_words(s: str, limit: int) -> str:
    s = s.strip()
    if len(s) <= limit:
        return s
    cut = s[:limit]
    if " " in cut[limit // 2:]:
        cut = cut[:cut.rfind(" ")]
    return cut.strip()
def fmt_ts(ts, full: bool = False) -> str:
    try:
        return time.strftime("%d.%m.%Y %H:%M:%S" if full else "%d.%m %H:%M", time.localtime(float(ts)))
    except Exception:
        return "?"
class CloneError(Exception):
    """Ожидаемая ошибка клонирования: показывается пользователю в Telegram (без traceback).
    kind: "" — обычная; "rate" — FunPay просит подождать (429/403/капча), пачка останавливается;
          "duplicate" — у меня уже есть такой лот (в пачке считается пропуском);
          "section" — раздел не поддерживается автоклонированием (FunPay не отдал форму создания лота)."""
    def __init__(self, reason: str, field: str | None = None, todo: str | None = None, problems=None,
                 kind: str = "", details=None):
        super().__init__(reason)
        self.reason, self.field, self.todo = reason, field, todo
        self.problems = problems or []        # [(поле, текст)]
        self.details = details or []          # [dict] — подробности по пустым полям (label, варианты, причина), см. field_detail()
        self.kind = kind or ""
class CloneCancelled(Exception):
    """Внутренний сигнал «пользователь отменил» (не ошибка). at_step: before_build_plan | before_do_save."""
    def __init__(self, at_step: str = ""):
        super().__init__("user_cancel")
        self.at_step = at_step or ""
def cancel_reset(other_lock) -> None:
    """CANCEL_EVENT.clear(), если параллельно не работает «соседняя» операция (other_lock свободен):
    одиночное клонирование не гасит отмену пачки, пачка — отмену одиночного."""
    with CANCEL_LOCK:
        if not other_lock.locked():
            CANCEL_EVENT.clear()
def exc_status(e):
    """HTTP-код из исключения (RequestFailedError.status_code / response.status_code) или None."""
    code = getattr(e, "status_code", None)
    if code is None:
        code = getattr(getattr(e, "response", None), "status_code", None)
    try:
        return int(code) if code is not None else None
    except (TypeError, ValueError):
        return None
def classify_exc(e) -> str:
    """"rate", если исключение похоже на 429/403 от FunPay, иначе ''."""
    return "rate" if exc_status(e) in RATE_CODES else ""
# ───────────────────────── логи операций клонирования ─────────────────────────
# Формат: logs/clone_<YYYYmmdd_HHMMSS>_<lot_id>.jsonl — одна JSON-строка на событие,
# logs/batch_<YYYYmmdd_HHMMSS>_<seller_id>.jsonl — общий лог пачки (по строке на лот + итог),
# logs/index.jsonl — одна строка на завершённую операцию (для пачки: kind="batch").
# Ротация: храним не более LOG_KEEP (100) последних файлов логов (clone_* + batch_*), а не «7 дней»: размер одного лога —
# единицы КБ, а ограничение по времени удаляло бы нужные логи, если плагин долго простаивал.
# В лог НЕ пишутся: secrets/secrets_template (вообще не пишутся, только их количество), csrf_token, location,
# golden_key, PHPSESSID.
def _is_sensitive(name) -> bool:
    low = str(name).lower()
    return any(part in low for part in SENSITIVE_PARTS)
def redact_text(text: str) -> str:
    return SENS_RE.sub(lambda m: m.group(1) + m.group(2) + "<hidden>", text)
def _scrub(obj, limit: int, redact: bool, depth: int = 0):
    """Делает значение безопасным для записи в лог: скрывает чувствительные ключи, режет длинные строки."""
    if depth > 6:
        return clip(str(obj), limit)
    if isinstance(obj, dict):
        return {str(k): ("<hidden>" if _is_sensitive(k) else _scrub(v, limit, redact, depth + 1))
                for k, v in obj.items()}
    if isinstance(obj, (list, tuple, set)):
        return [_scrub(v, limit, redact, depth + 1) for v in list(obj)[:200]]
    if isinstance(obj, str):
        return clip(redact_text(obj) if redact else obj, limit)
    if obj is None or isinstance(obj, (bool, int, float)):
        return obj
    return clip(str(obj), limit)
def log_path(fn) -> str | None:
    """Путь к файлу лога по имени; None, если имя не похоже на наше (защита от выхода из каталога)."""
    if not isinstance(fn, str) or not LOG_NAME_RE.match(fn):
        return None
    return os.path.join(LOGS_DIR, fn)
def batch_path(fn) -> str | None:
    """Путь к файлу лога пачки по имени; None, если имя не похоже на наше."""
    if not isinstance(fn, str) or not BATCH_NAME_RE.match(fn):
        return None
    return os.path.join(LOGS_DIR, fn)
def _is_our_log(name: str) -> bool:
    return bool(LOG_NAME_RE.match(name) or BATCH_NAME_RE.match(name))
def read_index() -> list:
    """Строки index.jsonl, старые первыми. Битые строки пропускаются."""
    rows = []
    try:
        with open(INDEX_PATH, encoding="utf-8") as f:
            for line in f:
                line = line.strip()
                if not line:
                    continue
                try:
                    r = json.loads(line)
                except ValueError:
                    continue
                if isinstance(r, dict) and isinstance(r.get("file"), str):
                    r.setdefault("kind", "clone")
                    rows.append(r)
    except FileNotFoundError:
        pass
    except Exception:
        clog_exc("Clone: не прочитал index.jsonl")
    return rows
def write_index(rows: list):
    os.makedirs(LOGS_DIR, exist_ok=True)
    tmp = INDEX_PATH + ".tmp"
    with open(tmp, "w", encoding="utf-8") as f:
        for r in rows:
            f.write(json.dumps(r, ensure_ascii=False) + "\n")
    os.replace(tmp, INDEX_PATH)
def _name_key(n: str) -> str:
    """Ключ сортировки по времени создания: clone_<дата>_… и batch_<дата>_… сравниваются по дате, а не по префиксу."""
    return n.split("_", 1)[1] if "_" in n else n
def rotate_logs() -> int:
    """Оставляет LOG_KEEP самых новых файлов логов (clone_* + batch_*), остальные удаляет вместе со строками index.jsonl.
    Файлы активных пачек (PROTECTED_LOGS) не удаляются."""
    removed = 0
    with LOG_LOCK:
        try:
            names = sorted((n for n in os.listdir(LOGS_DIR) if _is_our_log(n) and n not in PROTECTED_LOGS),
                           key=_name_key, reverse=True)
        except FileNotFoundError:
            return 0
        keep = set(names[:LOG_KEEP]) | set(PROTECTED_LOGS)
        for n in names[LOG_KEEP:]:
            try:
                os.remove(os.path.join(LOGS_DIR, n))
                removed += 1
            except OSError:
                logger.warning("Clone: не удалил старый лог %s", n)
        rows = read_index()
        kept = [r for r in rows if r.get("kind") == "error" or r.get("file") in keep]
        if len(kept) != len(rows):
            write_index(kept)
    return removed
def clear_logs() -> int:
    """Удаляет все логи и index.jsonl. → число удалённых файлов логов."""
    n = 0
    with LOG_LOCK:
        try:
            names = os.listdir(LOGS_DIR)
        except FileNotFoundError:
            return 0
        for name in names:
            if _is_our_log(name) and name not in PROTECTED_LOGS:
                try:
                    os.remove(os.path.join(LOGS_DIR, name))
                    n += 1
                except OSError:
                    logger.warning("Clone: не удалил лог %s", name)
        try:
            os.remove(INDEX_PATH)
        except FileNotFoundError:
            pass
        except OSError:
            logger.warning("Clone: не удалил index.jsonl")
        try:
            os.remove(ERRORS_PATH)
        except FileNotFoundError:
            pass
        except OSError:
            logger.warning("Clone: не удалил errors.jsonl")
    return n
def existing_rows() -> list:
    """Операции клонирования из index.jsonl, чьи файлы ещё существуют; новые первыми (пачки сюда не входят)."""
    out = []
    for r in reversed(read_index()):
        p = log_path(r.get("file"))
        if p and os.path.isfile(p):
            out.append(r)
    return out
def read_log_events(fn):
    """События одной операции или None, если файла нет/имя неверное."""
    p = log_path(fn)
    if not p:
        return None
    events = []
    try:
        with open(p, encoding="utf-8") as f:
            for line in f:
                line = line.strip()
                if not line:
                    continue
                try:
                    e = json.loads(line)
                except ValueError:
                    continue
                if isinstance(e, dict):
                    events.append(e)
    except FileNotFoundError:
        return None
    except Exception:
        clog_exc("Clone: не прочитал лог %s", fn)
        return None
    return events
class CloneLog:
    """Лог одной операции клонирования. Любые сбои записи гасятся (logger.exception) и не мешают клонированию."""
    def __init__(self, lot_id, test_mode: bool):
        self.lot_id = lot_id
        self.ts0 = time.time()
        self.path = None
        self.file = None
        self.title_ru = ""
        self.new_lot_id = None
        self.closed = False
        self.lock = threading.Lock()
        self._warned = False
        try:
            with LOG_LOCK:
                os.makedirs(LOGS_DIR, exist_ok=True)
                base = f"clone_{time.strftime('%Y%m%d_%H%M%S')}_{lot_id}"
                name, n = base + ".jsonl", 1
                while os.path.exists(os.path.join(LOGS_DIR, name)):
                    n += 1
                    name = f"{base}_{n}.jsonl"
                path = os.path.join(LOGS_DIR, name)
                with open(path, "a", encoding="utf-8"):
                    pass
                self.file, self.path = name, path
        except Exception:
            clog_exc("Clone: не удалось создать файл лога операции")
            self.path = None
        self.event("start", lot_id=lot_id, test_mode=bool(test_mode))
    def event(self, ev, /, **data):
        if not self.path:
            return
        try:
            limit = LOG_TB_MAX if ev == "traceback" else LOG_VALUE_MAX
            redact = ev not in ("field_value", "ru_fields")
            rec = {"ts": round(time.time(), 3), "event": ev}
            rec.update(_scrub(data, limit, redact))
            line = json.dumps(rec, ensure_ascii=False, default=str)
            with self.lock:
                with open(self.path, "a", encoding="utf-8") as f:
                    f.write(line + "\n")
        except Exception:
            if not self._warned:
                self._warned = True
                clog_exc("Clone: не удалось записать событие %s в лог операции", ev)
    def finish(self, outcome: str, reason: str = "", new_lot_id=None):
        if self.closed:
            return
        self.closed = True
        self.new_lot_id = new_lot_id
        self.event("end", outcome=outcome, reason=reason)
        if not self.path:
            return
        try:
            row = {"ts": round(self.ts0, 3), "kind": "clone", "lot_id": self.lot_id, "file": self.file, "outcome": outcome,
                   "title_ru": clip(self.title_ru, 120), "new_lot_id": new_lot_id,
                   "reason": clip(redact_text(str(reason or "")), 200)}
            with LOG_LOCK:
                os.makedirs(LOGS_DIR, exist_ok=True)
                with open(INDEX_PATH, "a", encoding="utf-8") as f:
                    f.write(json.dumps(row, ensure_ascii=False) + "\n")
                rotate_logs()
        except Exception:
            clog_exc("Clone: не удалось дописать index.jsonl / выполнить ротацию логов")
def open_log(lot_id, test_mode: bool):
    try:
        return CloneLog(lot_id, test_mode)
    except Exception:
        clog_exc("Clone: не удалось открыть лог операции")
        return None
class BatchLog:
    """Общий лог пачки: logs/batch_<дата>_<seller_id>.jsonl — по строке на лот (event="lot") + начало и итог.
    В index.jsonl при завершении пишется одна строка {file, kind:"batch", seller_id, total, ok, skipped, failed, stopped}."""
    def __init__(self, seller_id, total: int, test_mode: bool, resumed_from=None):
        self.seller_id = seller_id
        self.total = total
        self.test_mode = bool(test_mode)
        self.ts0 = time.time()
        self.path = None
        self.file = None
        self.closed = False
        self.lock = threading.Lock()
        self._warned = False
        try:
            with LOG_LOCK:
                os.makedirs(LOGS_DIR, exist_ok=True)
                base = f"batch_{time.strftime('%Y%m%d_%H%M%S')}_{seller_id}"
                name, n = base + ".jsonl", 1
                while os.path.exists(os.path.join(LOGS_DIR, name)):
                    n += 1
                    name = f"{base}_{n}.jsonl"
                path = os.path.join(LOGS_DIR, name)
                with open(path, "a", encoding="utf-8"):
                    pass
                self.file, self.path = name, path
                PROTECTED_LOGS.add(name)
        except Exception:
            clog_exc("Clone: не удалось создать файл лога пачки")
            self.path = None
        self.key = self.file or f"nolog_{int(self.ts0)}_{seller_id}"      # ключ для pending_batch.json
        self.event("batch_start", seller_id=seller_id, total=total, test_mode=self.test_mode,
                   resumed_from=resumed_from)
    def event(self, ev, /, **data):
        if not self.path:
            return
        try:
            rec = {"ts": round(time.time(), 3), "event": ev}
            rec.update(_scrub(data, LOG_VALUE_MAX, True))
            line = json.dumps(rec, ensure_ascii=False, default=str)
            with self.lock:
                with open(self.path, "a", encoding="utf-8") as f:
                    f.write(line + "\n")
        except Exception:
            if not self._warned:
                self._warned = True
                clog_exc("Clone: не удалось записать событие %s в лог пачки", ev)
    def finish(self, counts: dict, stopped: int, stop_kind: str = "", stop_reason: str = ""):
        """counts: ok (включая тестовые), test, skipped, failed. stopped — сколько лотов осталось необработанными."""
        if self.closed:
            return
        self.closed = True
        try:
            self.event("batch_end", total=self.total, ok=counts["ok"], test=counts["test"],
                       skipped=counts["skipped"], failed=counts["failed"], stopped=stopped,
                       stop_kind=stop_kind, stop_reason=stop_reason)
            if not self.path:
                return
            row = {"ts": round(self.ts0, 3), "file": self.file, "kind": "batch", "seller_id": self.seller_id,
                   "total": self.total, "ok": counts["ok"], "skipped": counts["skipped"],
                   "failed": counts["failed"], "stopped": stopped, "test_mode": self.test_mode}
            if stop_kind == "cancelled":
                row["outcome"], row["stop_kind"] = "cancelled", "cancelled"
            with LOG_LOCK:
                os.makedirs(LOGS_DIR, exist_ok=True)
                with open(INDEX_PATH, "a", encoding="utf-8") as f:
                    f.write(json.dumps(row, ensure_ascii=False) + "\n")
        except Exception:
            clog_exc("Clone: не удалось дописать index.jsonl для пачки")
        finally:
            with LOG_LOCK:
                PROTECTED_LOGS.discard(self.file)
                try:
                    rotate_logs()
                except Exception:
                    clog_exc("Clone: ротация логов после пачки не удалась")
def _ev(log, ev, /, **data):
    """Безопасная запись события: log может быть None, ошибки записи не пробрасываются."""
    if log is None:
        return
    try:
        log.event(ev, **data)
    except Exception:
        logger.debug("Clone: сбой записи события лога", exc_info=True)
def _log_field(log, name: str, value, src: str, **extra):
    shown = "<hidden>" if _is_sensitive(name) else value
    _ev(log, "field_value", name=name, value=shown, **{"from": src}, **extra)
class EvList(list):
    """list, который при append() пишет событие в лог операции (для notes/warnings плана)."""
    def __init__(self, log=None, event: str = "note"):
        super().__init__()
        self._log, self._event = log, event
    def append(self, item):
        super().append(item)
        _ev(self._log, self._event, text=str(item))
# ───────────────────────── HTTP к FunPay (пауза — общий THROTTLE) ─────────────────────────
def _raw_get(acc, path: str):
    """Запасной путь, если Account.method недоступен/несовместим: requests + golden_key аккаунта бота."""
    import requests
    cookies = {"golden_key": getattr(acc, "golden_key", ""), "cookie_prefs": "1"}
    phpsessid = getattr(acc, "phpsessid", None)
    if phpsessid:
        cookies["PHPSESSID"] = phpsessid
    headers = {"user-agent": getattr(acc, "user_agent", None) or "Mozilla/5.0"}
    proxy = getattr(acc, "proxy", None)
    resp = requests.get(BASE_URL + path, headers=headers, cookies=cookies,
                        proxies=proxy if isinstance(proxy, dict) else None, timeout=20)
    if resp.status_code != 200:
        raise CloneError(f"FunPay ответил HTTP {resp.status_code} на {path}",
                         kind="rate" if resp.status_code in RATE_CODES else "")
    return resp
def http_get(crd, path: str, locale: str | None = None) -> str:
    """GET страницы FunPay с сессией бота. Сначала штатный Account.method, затем запасной requests."""
    if locale == "en":
        path = "en/" + path
    THROTTLE.wait()
    acc = crd.account
    resp = None
    method = getattr(acc, "method", None)
    if callable(method):
        try:
            resp = method("get", path, {"accept": "text/html,application/xhtml+xml,*/*;q=0.8"}, {},
                          raise_not_200=True)
        except TypeError:
            logger.info("Clone: сигнатура Account.method не подошла, иду через requests")
            resp = None
        except CloneError:
            raise
        except Exception as e:
            code = exc_status(e)
            if code in RATE_CODES:
                raise CloneError(f"FunPay ответил HTTP {code} на {path}", kind="rate")
            raise
    if resp is None:
        resp = _raw_get(acc, path)
    return resp.text
# ───────────────────────── разбор страниц ─────────────────────────
@dataclass
class OfferPage:
    title: str = ""
    desc: str = ""
    params: dict = field(default_factory=dict)      # нормализованная подпись → текст значения
    seller_id: int | None = None
    node_id: int | None = None
    node_heuristic: bool = False
    lang: str = "?"
def _need_bs4():
    if BeautifulSoup is None:
        raise CloneError("Не найден bs4 (BeautifulSoup) — обычно он есть в зависимостях Cardinal",
                         todo="Установи beautifulsoup4: pip install beautifulsoup4")
def parse_offer_page(html_text: str, my_id) -> OfferPage:
    _need_bs4()
    soup = BeautifulSoup(html_text, "html.parser")
    page = OfferPage()
    for item in soup.select(".param-item"):
        h = item.find("h5")
        body = h.find_next_sibling() if h else None
        if h is None or body is None:
            continue
        for br in body.find_all("br"):
            br.replace_with("\n")
        label = nlabel(h.get_text(" ", strip=True))
        text = body.get_text().strip()
        page.params[label] = text
        if label in TITLE_LABELS:
            page.title = " ".join(text.split())
        elif label in DESC_LABELS:
            page.desc = text
    if "краткое описание" in page.params or "подробное описание" in page.params:
        page.lang = "ru"
    elif "short description" in page.params or "detailed description" in page.params:
        page.lang = "en"
    # продавец: сначала точные селекторы, затем любые ссылки /users/<id>/, кроме моей
    link = soup.select_one(".media-user-name a[href*='/users/'], a.user-link-name[href*='/users/'], "
                           ".chat-header a[href*='/users/']")
    cands = [link] if link else []
    cands += soup.find_all("a", href=re.compile(r"/users/\d+"))
    for a in cands:
        m = re.search(r"/users/(\d+)", a.get("href", ""))
        if m and str(m.group(1)) != str(my_id):
            page.seller_id = int(m.group(1))
            break
    # раздел: эвристика по ссылке /lots/<id>/ (используется только если нет надёжных источников)
    pat = re.compile(r"/lots/(\d+)/?(?:$|[?#])")
    for scope_sel in (".page-header", ".content-with-cd", ".content", "main"):
        scope = soup.select_one(scope_sel)
        a = scope.find("a", href=pat) if scope else None
        if a:
            page.node_id = int(pat.search(a["href"]).group(1))
            break
    if page.node_id is None:
        a = soup.find("a", href=pat)
        if a:
            page.node_id = int(pat.search(a["href"]).group(1))
    page.node_heuristic = page.node_id is not None
    return page
@dataclass
class FormMeta:
    name: str
    kind: str = "text"          # text | textarea | select | radio | checkbox | hidden | number ...
    label: str = ""
    required: bool = False
    value: str = ""
    options: list = field(default_factory=list)       # [(value, text)]
    explicit_default: bool = False                    # select/radio: значение выбрано самой формой (selected/checked)
    has_empty_option: bool = False                    # select: есть пустой вариант («не выбрано»)
def _clean_label(text) -> str:
    t = " ".join(str(text or "").split())
    return t.rstrip("*:").strip() if t else ""
def _label_of(el) -> str:
    grp = el.find_parent(class_="form-group")
    if grp:
        lab = grp.find("label", class_=re.compile("control-label"))
        if lab is None:                                       # подпись группы, а не обёртка отдельной radio/checkbox-опции
            lab = next((x for x in grp.find_all("label") if x.find("input") is None), None)
        if lab is None:
            lab = grp.find("label")
        if lab:
            t = _clean_label(lab.get_text(" ", strip=True))
            if t:
                return t
    for attr in ("data-label", "aria-label", "placeholder", "title"):
        t = _clean_label(el.get(attr))
        if t:
            return t
    return ""
def _is_required(el) -> bool:
    if el.has_attr("required") or str(el.get("aria-required", "")).lower() == "true" or el.has_attr("data-required"):
        return True
    grp = el.find_parent(class_="form-group")
    if grp:
        if any("required" in c for c in (grp.get("class") or [])):
            return True
        lab = grp.find("label")
        if lab and lab.get_text(strip=True).endswith("*"):
            return True
    return False
def _find_offer_form(soup):
    """Ищет форму создания лота несколькими способами. → (элемент-контейнер, как найден) | (None, "")."""
    form = soup.select_one("form.form-offer-editor")
    if form is not None:
        return form, "form-offer-editor"
    for f in soup.find_all("form"):
        if f.find(attrs={"name": "node_id"}):
            return f, "name=node_id"
    for f in soup.find_all("form"):
        if "offerSave" in (f.get("action") or ""):
            return f, "action=offerSave"
    pat = re.compile(r"^(fields\[|offer_id$|node_id$)")
    best, best_n = None, 0
    for f in soup.find_all("form"):
        n = len(f.find_all(attrs={"name": pat}))
        if n > best_n:
            best, best_n = f, n
    if best is not None:
        return best, "most_fields"
    if soup.find(attrs={"name": pat}) is not None:               # вёрстка без <form>: поля прямо на странице
        return soup, "no_form_tag"
    return None, ""
def diagnose_form_page(soup, html_text: str) -> dict:
    """Что за страница пришла вместо формы создания лота (без запросов к FunPay)."""
    low = (html_text or "").lower()
    d = {"title": clip(soup.title.get_text(" ", strip=True) if soup.title else "", 120),
         "forms": len(soup.find_all("form")), "inputs": len(soup.find_all(["input", "select", "textarea"])),
         "captcha": bool(re.search(r"g-recaptcha|h-captcha|cf-challenge|cf-turnstile|just a moment", low)),
         "login": soup.find("input", attrs={"name": "password"}) is not None,
         "message": "", "page_text": ""}
    for sel in ("p.lead", ".alert", ".error-message"):
        el = soup.select_one(sel)
        if el is not None:
            t = " ".join(el.get_text(" ", strip=True).split())
            if t:
                d["message"] = clip(t, 220)
                break
    for t in soup(["script", "style"]):
        t.decompose()
    body = soup.select_one(".content") or soup.body or soup
    d["page_text"] = clip(" ".join(body.get_text(" ", strip=True).split()), 200)
    return d
def dump_form_html(node_id, html_text: str) -> str:
    """Сохраняет HTML страницы создания лота (токены вырезаны) для диагностики → имя файла в logs/ или ''."""
    try:
        txt = re.sub(r"(?i)(csrf[-_]?token(?:&quot;|\"|')?\s*[:=]\s*(?:&quot;|\"|')?)[^\"'&\s<>]+", r"\1<hidden>", html_text or "")
        txt = re.sub(r"(?i)(name=[\"']csrf_token[\"'][^>]*?value=[\"'])[^\"']*", r"\1<hidden>", txt)
        txt = re.sub(r"(?i)(value=[\"'])[^\"']*([\"'][^>]*name=[\"']csrf_token[\"'])", r"\1<hidden>\2", txt)
        name = f"offeredit_{int(node_id or 0)}.html"
        with LOG_LOCK:
            os.makedirs(LOGS_DIR, exist_ok=True)
            with open(os.path.join(LOGS_DIR, name), "w", encoding="utf-8") as f:
                f.write(txt[:FORM_DUMP_MAX])
        return name
    except Exception:
        clog_exc("Clone: не удалось сохранить HTML страницы создания лота")
        return ""
def form_missing_error(soup, html_text: str, node_id, log=None) -> CloneError:
    """CloneError «форма не найдена» с понятной причиной: капча / страница входа / отказ FunPay / смена вёрстки."""
    d = diagnose_form_page(soup, html_text)
    dump = dump_form_html(node_id, html_text)
    _ev(log, "form_missing", node_id=node_id, html_dump=dump, **d)
    where = f" HTML страницы сохранён: {os.path.join(LOGS_DIR, dump)}." if dump else ""
    if d["captcha"]:
        return CloneError("FunPay показал капчу/проверку вместо формы создания лота", kind="rate",
                          todo="Открой FunPay в браузере под аккаунтом бота, пройди проверку и повтори позже." + where)
    if d["login"]:
        return CloneError("FunPay открыл страницу входа вместо формы создания лота (сессия аккаунта бота не принята)",
                          todo="Проверь golden_key в Cardinal и что аккаунт залогинен." + where)
    why = (f"FunPay написал: «{d['message']}»" if d["message"]
           else f"страница «{d['title'] or '—'}», форм: {d['forms']}, полей: {d['inputs']}, текст: «{d['page_text']}»")
    return CloneError(f"Раздел {node_id} не поддерживается автоматическим клонированием: FunPay не отдал форму создания лота ({why})",
                      kind="section",
                      todo=(f"Открой https://funpay.com/lots/offerEdit?node={node_id} в браузере под этим же аккаунтом. "
                            "Если лот там создать нельзя (раздел закрыт, нужна верификация, ограничение аккаунта) — "
                            "создай такой лот вручную; если форма открывается — пришли файл из logs/ с HTML." + where))
def parse_create_form(html_text: str, node_id=None, log=None) -> dict:
    """Форма создания лота (lots/offerEdit?node=…) → {имя поля: FormMeta}."""
    _need_bs4()
    soup = BeautifulSoup(html_text, "html.parser")
    form, how = _find_offer_form(soup)
    if form is None:
        raise form_missing_error(soup, html_text, node_id, log)
    if how != "form-offer-editor":
        _ev(log, "warning", text=f"форма найдена запасным способом ({how}) — вёрстка могла измениться")
    metas: dict = {}
    for el in form.find_all(["input", "select", "textarea"]):
        name = el.get("name")
        if not name:
            continue
        kind = (el.get("type") or "text").lower() if el.name == "input" else el.name
        if kind in ("submit", "button", "image", "file", "reset"):
            continue
        meta = metas.get(name)
        if meta is None:
            meta = metas[name] = FormMeta(name=name, kind=kind, label=_label_of(el), required=_is_required(el))
        elif not meta.label:
            meta.label = _label_of(el)
        meta.required = meta.required or _is_required(el)
        if kind == "select":
            sel = ""
            for opt in el.find_all("option"):
                val = opt.get("value", opt.get_text(strip=True))
                meta.options.append((val, opt.get_text(" ", strip=True)))
                if val == "":
                    meta.has_empty_option = True
                if opt.has_attr("selected"):
                    sel = val
            meta.value = sel
            meta.explicit_default = bool(sel)
            if meta.options and not meta.has_empty_option:
                meta.required = True                       # пустого варианта нет — выбрать нужно
        elif kind == "textarea":
            meta.value = el.get_text()
        elif kind == "radio":
            val = el.get("value", "")
            lab = el.find_parent("label")
            if lab is None and el.get("id"):
                lab = form.find("label", attrs={"for": el.get("id")})
            meta.options.append((val, lab.get_text(" ", strip=True) if lab else val))
            if el.has_attr("checked"):
                meta.value = val
                meta.explicit_default = bool(val)
        elif kind == "checkbox":
            val = el.get("value", "on")
            meta.options = [(val, "")]
            meta.value = val if el.has_attr("checked") else ""
        else:
            meta.value = el.get("value", "")
    return metas
# ───────────────────────── сопоставление значений страницы лота с формой ─────────────────────────
_PUNCT_RE = re.compile(r"[\"'«»“”„()\[\]{}.,;!?/\\|_-]")
def nopt(s) -> str:
    """Сильная нормализация для сравнения подписей/вариантов: регистр, ё/е, знаки препинания, пробелы."""
    s = nlabel(str(s or "")).replace("–", " ").replace("—", " ")
    return " ".join(_PUNCT_RE.sub(" ", s).split())
def _nums(s) -> list:
    t = re.sub(r"(?<=\d)[\s\u00a0](?=\d{3}(?:\D|$))", "", str(s or ""))
    return re.findall(r"\d+(?:[.,]\d+)?", t)
def _words(s) -> set:
    return set(re.findall(r"[^\W\d_]+", nopt(s)))
def number_text(shown) -> str:
    """«120 дней» → «120»; «80 000» → «80000» (для числовых полей формы)."""
    t = re.sub(r"(?<=\d)[\s\u00a0](?=\d{3}(?:\D|$))", "", str(shown or ""))
    m = re.search(r"-?\d+(?:[.,]\d+)?", t)
    return m.group(0).replace(",", ".") if m else ""
def match_option_ex(meta: FormMeta, shown: str | None):
    """Подбирает value опции по тексту со страницы лота. → (value, код).
    Коды: ok | no_param (на странице параметра нет) | no_options (у поля нет вариантов) |
    not_in_options (значение не найдено среди вариантов) | ambiguous (подходит несколько вариантов)."""
    if shown is None or not str(shown).strip():
        return "", "no_param"
    opts = [(v, t) for v, t in meta.options if v != ""]
    if not opts:
        return "", "no_options"
    t = nopt(shown)
    for val, text in opts:                                    # 1) точное совпадение текста или value
        if nopt(text) == t or nopt(val) == t:
            return val, "ok"
    nums = _nums(shown)                                       # 2) числа совпали («120 дней» ↔ «120»)
    if nums:
        sw = _words(shown)
        hits = [val for val, text in opts
                if (_nums(text) == nums or _nums(val) == nums)
                and (not _words(text) or not sw or (_words(text) & sw))]
        if len(hits) == 1:
            return hits[0], "ok"
    cont = [(val, nopt(text)) for val, text in opts if nopt(text) and len(nopt(text)) >= 2
            and (nopt(text) in t or t in nopt(text))]         # 3) вхождение одной строки в другую
    if len(cont) == 1:
        return cont[0][0], "ok"
    if len(cont) > 1:
        inside = [(val, n) for val, n in cont if n in t]      # несколько: берём самый длинный вариант, вошедший в значение
        if inside:
            top = max(len(n) for _, n in inside)
            best = [val for val, n in inside if len(n) == top]
            if len(best) == 1:
                return best[0], "ok"
        return "", "ambiguous"
    return "", "not_in_options"
def match_option(meta: FormMeta, shown: str | None) -> str:
    """Подбирает value опции по тексту, показанному на странице лота."""
    return match_option_ex(meta, shown)[0]
def find_param(params: dict, label: str):
    """Параметр страницы лота по подписи поля формы. → (ключ, текст, как) | (None, None, '')."""
    key = nlabel(label)
    if not key:
        return None, None, ""
    if key in params:
        return key, params[key], "exact"
    k2 = nopt(label)
    for pk, pv in params.items():
        if pk not in SERVICE_PARAMS and nopt(pk) == k2:
            return pk, pv, "normalized"
    if len(k2) >= 5:
        hits = [pk for pk in params if pk not in SERVICE_PARAMS and len(nopt(pk)) >= 5
                and (nopt(pk) in k2 or k2 in nopt(pk))]
        if len(hits) == 1:
            return hits[0], params[hits[0]], "partial"
    return None, None, ""
def field_reason(m: FormMeta, code: str) -> str:
    """Почему поле осталось пустым — простыми словами."""
    if not m.label:
        return "у поля в форме нет подписи — сопоставить его с параметром страницы лота нельзя"
    if code == "no_param":
        return f"в оригинале не было поля с такой подписью («{m.label}» нет среди параметров страницы лота)"
    if code == "not_in_options":
        return "подпись совпала, но значение из оригинала не найдено среди вариантов формы"
    if code == "ambiguous":
        return "значение из оригинала подходит сразу к нескольким вариантам формы"
    if code == "no_options":
        return "в форме у поля нет вариантов (возможно, список подгружается скриптом)"
    if code == "empty_param":
        return "поле обязательно, но в оригинале оно пустое"
    return "поле обязательно, но значение получить не удалось"
def field_detail(m: FormMeta, shown, code: str, pkey, page_labels: list, required: bool) -> dict:
    opts = [[v, t] for v, t in m.options if v != ""]
    return {"name": m.name, "label": m.label or "", "kind": m.kind, "required": bool(required),
            "shown": clip(shown or "", 200), "param_label": pkey or "", "reason_code": code,
            "reason": field_reason(m, code), "options": opts[:150], "options_total": len(opts),
            "page_labels": list(page_labels)[:12]}
# ───────────────────────── EN без кириллицы ─────────────────────────
def translit(s: str) -> str:
    out, n = [], len(s)
    for i, ch in enumerate(s):
        low = ch.lower()
        if low not in _TR:
            out.append(ch)
            continue
        t = _TR[low]
        if ch != low and t:
            nxt = s[i + 1] if i + 1 < n else ""
            prv = s[i - 1] if i > 0 else ""
            t = t.upper() if (nxt.isupper() or (prv.isupper() and not nxt.islower())) else t.capitalize()
        out.append(t)
    return "".join(out)
def apply_dictionary(text: str, dictionary: dict):
    d = {k.lower().replace("ё", "е"): v for k, v in dictionary.items() if k}
    if not d:
        return text, 0
    keys = sorted(d, key=len, reverse=True)
    # ё≈е при сопоставлении: заменяем в шаблоне ключей, а текст сопоставляем как есть
    pattern = re.compile(r"(?<!\w)(" + "|".join(re.escape(k).replace("е", "[её]") for k in keys) + r")(?!\w)", re.I)
    count = 0
    def repl(m):
        nonlocal count
        val = d.get(m.group(1).lower().replace("ё", "е"))
        if val is None:
            return m.group(0)
        count += 1
        return val[0].upper() + val[1:] if m.group(1)[0].isupper() and val else val
    return pattern.sub(repl, text), count
def translate_ru_en(text: str, user_dict: dict):
    """Словарь + транслитерация + гарантия отсутствия кириллицы. → (текст, слов из словаря, была ли транслитерация)."""
    merged = {**BUILTIN_DICT, **user_dict}
    text = text.replace("«", '"').replace("»", '"').replace("№", "No.")
    total, used_tr = 0, False
    lines = []
    for line in text.split("\n"):
        line, n = apply_dictionary(line, merged)
        total += n
        if CYR.search(line):
            used_tr = True
            line = translit(line)
        lines.append(CYR.sub("?", line))                 # последняя страховка
    return "\n".join(lines), total, used_tr
def _en_what(what: str) -> str:
    return "title" if what == "EN-название" else "desc" if what == "EN-описание" else what
def resolve_en(ru_text: str, original_en: str | None, page_en: str | None, override: str, st: dict, what: str,
               notes: list, log=None):
    """Выбор EN-текста по приоритету: оригинал (поля / EN-страница) → ручной текст → словарь+транслит."""
    for src, cand in (("поля оригинала", original_en), ("EN-страница лота", page_en)):
        cand = (cand or "").strip()
        if cand and not CYR.search(cand):
            notes.append(f"{what}: взят из оригинала ({src})")
            _ev(log, "en_resolved", what=_en_what(what), src="orig", detail=src, tr_used=False)
            return cand
    if override.strip():
        notes.append(f"{what}: ручной текст из настроек")
        _ev(log, "en_resolved", what=_en_what(what), src="override", tr_used=False)
        return override.strip()
    if not ru_text.strip():
        _ev(log, "en_resolved", what=_en_what(what), src="empty", tr_used=False)
        return ""
    if st["en_mode"] == "strict_original":
        raise CloneError(f"У оригинала нет чистого EN-текста для «{what}», режим «только оригинал/ручной»",
                         field=what, todo="Добавь ручной EN-текст в настройки (en_title_override / en_desc_override) "
                                          "или переключи режим EN на «оригинал → словарь+транслит».")
    out, n, used_tr = translate_ru_en(ru_text, st["en_dictionary"])
    notes.append(f"{what}: словарь ({n} фраз)" + (" + транслитерация" if used_tr else ""))
    _ev(log, "en_resolved", what=_en_what(what), src="dict+tr", tr_used=bool(used_tr), dict_hits=n)
    return out
# ───────────────────────── цена ─────────────────────────
def calc_price(orig: float, st: dict):
    """→ (итоговая цена, подпись наценки). Округление до 2 знаков (half-up)."""
    q = Decimal("0.01")
    o = Decimal(str(orig))
    mode = st["price_mode"]
    try:
        if mode == "percent":
            p = Decimal(str(st["price_percent"]))
            final, note = o * (1 + p / 100), f"{float(p):+g}%"
        elif mode == "fixed":
            f = Decimal(str(st["price_fixed"]))
            final, note = o + f, f"{float(f):+g}"
        else:
            final, note = o, "без наценки"
        return float(final.quantize(q, rounding=ROUND_HALF_UP)), note
    except InvalidOperation:
        raise CloneError("Не удалось посчитать цену по настройкам", field="price",
                         todo="Проверь price_mode / price_percent / price_fixed.")
# ───────────────────────── план клонирования ─────────────────────────
@dataclass
class Plan:
    lot_id: int
    node_id: int
    sub_name: str = ""
    sub: object = None
    values: dict = field(default_factory=dict)
    title_ru: str = ""
    title_en: str = ""
    orig_price: float = 0.0
    new_price: float = 0.0
    price_note: str = ""
    cur: str = "₽"
    auto: bool = False
    secrets: list = field(default_factory=list)
    amount: int = 1
    cat_total: int = 0
    cat_filled: int = 0
    cat_empty_optional: list = field(default_factory=list)
    notes: list = field(default_factory=list)
    warnings: list = field(default_factory=list)
    my_ids: set | None = None
    source: str = ""
    filled: list = field(default_factory=list)      # [(имя, подпись, значение, как)] — подставлено не из оригинала
def parse_offer_url(url: str) -> int:
    try:
        parts = urlsplit(url.strip())
    except Exception:
        raise CloneError("Ссылка не распознана")
    host = (parts.hostname or "").lower()
    path = re.sub(r"^/(?:en|ru|uk)(?=/)", "", parts.path).rstrip("/")
    if parts.scheme not in ("http", "https") or host not in ("funpay.com", "www.funpay.com") or path != "/lots/offer":
        raise CloneError("Это не ссылка на лот FunPay",
                         todo="Нужна ссылка вида https://funpay.com/lots/offer?id=83609577")
    ids = parse_qs(parts.query).get("id", [])
    if not ids or not ids[0].isdigit() or int(ids[0]) <= 0:
        raise CloneError("В ссылке нет числового параметра id", todo="Нужна ссылка вида https://funpay.com/lots/offer?id=83609577")
    return int(ids[0])
SELLER_HINT = ("Нужна ссылка на профиль продавца вида https://funpay.com/users/123456/ "
               "или на лот вида https://funpay.com/lots/offer?id=83609577")
def parse_seller_url(url: str):
    """Ссылка на профиль продавца → int(id). Ссылка на лот → None (её разбирает parse_offer_url).
    Некорректная ссылка → CloneError."""
    try:
        parts = urlsplit(url.strip())
    except Exception:
        raise CloneError("Ссылка не распознана", todo=SELLER_HINT)
    host = (parts.hostname or "").lower()
    if parts.scheme not in ("http", "https") or host not in ("funpay.com", "www.funpay.com"):
        raise CloneError("Это не ссылка на FunPay", todo=SELLER_HINT)
    path = re.sub(r"^/(?:en|ru|uk)(?=/)", "", parts.path).rstrip("/")
    if path == "/lots/offer":
        return None
    m = re.fullmatch(r"/users/(\d{1,12})", path)
    if not m or int(m.group(1)) <= 0:
        raise CloneError("Это не ссылка на профиль продавца и не ссылка на лот", todo=SELLER_HINT)
    return int(m.group(1))
def _sym(short) -> str:
    name = getattr(getattr(short, "currency", None), "name", "") if short is not None else ""
    return {"RUB": "₽", "USD": "$", "EUR": "€"}.get(name, "₽" if name in ("", "UNKNOWN") else name)
# ───────────────────────── лоты продавца ─────────────────────────
def _is_common_sub(sub) -> bool:
    """Обычный раздел (не «валюта»). Требует проверки: точное имя признака в FunPayAPI 0.1.17.18."""
    v = getattr(sub, "is_common", None)
    if v is not None:
        return bool(v)
    t = getattr(sub, "type", None)
    if t is not None and fp_enums is not None:
        try:
            return t == fp_enums.SubCategoryTypes.COMMON
        except Exception:
            return True
    return True
def _section_name(acc, node_id: int, cache: dict) -> str:
    """Название раздела через crd.account.get_subcategory (локальный справочник Cardinal), с кешем на время запроса."""
    if node_id in cache:
        return cache[node_id]
    name = ""
    try:
        sub = acc.get_subcategory(fp_enums.SubCategoryTypes.COMMON, node_id)
        if sub is not None:
            name = str(getattr(sub, "fullname", None) or getattr(sub, "name", "") or "")
    except Exception:
        logger.debug("Clone: get_subcategory(%s) не сработал", node_id, exc_info=True)
    cache[node_id] = name or f"раздел {node_id}"
    return cache[node_id]
def _get_user_ru(acc, uid: int):
    if "locale" in inspect.signature(acc.get_user).parameters:
        return acc.get_user(int(uid), locale="ru")
    return acc.get_user(int(uid))
def get_seller_entry(crd, seller_id: int, force: bool = False) -> dict:
    """Профиль продавца + сгруппированные лоты, с кешем на SELLER_TTL. Один запрос профиля на всю пачку."""
    with SELLER_LOCK:
        ent = SELLER_LOTS_CACHE.get(seller_id)
        if ent and not force and time.time() - ent["at"] < SELLER_TTL:
            return ent
        acc = crd.account
        if not getattr(acc, "is_initiated", True):
            raise CloneError("Cardinal ещё подключается к FunPay", todo="Подожди минуту и пришли ссылку снова.")
        try:
            THROTTLE.wait()
            prof = _get_user_ru(acc, seller_id)
        except CloneError:
            raise
        except Exception as e:
            clog_exc("Clone: get_user(%s) не сработал", seller_id)
            kind = classify_exc(e)
            raise CloneError(f"Не удалось загрузить профиль продавца {seller_id} ({type(e).__name__})",
                             kind=kind, todo="Проверь, что профиль существует и открывается в браузере; "
                                             "если FunPay просит подождать — повтори позже.")
        try:
            lots = list(prof.get_lots())
        except Exception as e:
            clog_exc("Clone: profile.get_lots() не сработал")
            raise CloneError(f"Не удалось прочитать лоты профиля ({type(e).__name__})",
                             todo="Требует проверки: UserProfile.get_lots() в этой версии Cardinal.")
        names: dict = {}
        raw: dict = {}
        for lot in lots:
            sub = getattr(lot, "subcategory", None)
            if sub is None or not _is_common_sub(sub):
                continue                                    # валюту не клонируем
            if not getattr(lot, "active", True):
                continue                                    # только активные
            try:
                nid = int(sub.id)
                int(lot.id)
            except (TypeError, ValueError, AttributeError):
                continue
            g = raw.get(nid)
            if g is None:
                g = raw[nid] = {"name": _section_name(acc, nid, names), "lots": []}
            g["lots"].append(lot)
        data = dict(sorted(raw.items(), key=lambda kv: (kv[1]["name"].casefold(), kv[0])))
        ent = {"at": time.time(), "data": data, "profile": prof,
               "name": str(getattr(prof, "username", "") or "")}
        SELLER_LOTS_CACHE[seller_id] = ent
        while len(SELLER_LOTS_CACHE) > SELLER_CACHE_MAX:             # не копим профили в памяти
            oldest = min(SELLER_LOTS_CACHE, key=lambda k: SELLER_LOTS_CACHE[k]["at"])
            SELLER_LOTS_CACHE.pop(oldest, None)
        return ent
def fetch_seller_lots(crd, seller_id: int, force: bool = False) -> dict:
    """{node_id: {"name": sub_name, "lots": [lot, ...]}} — активные лоты обычных разделов продавца (кеш 5 мин)."""
    return get_seller_entry(crd, seller_id, force)["data"]
def build_plan(crd, lot_id: int, st: dict, log=None, seller_profile=None, my_lots_cache: dict | None = None) -> Plan:
    """seller_profile — уже загруженный профиль продавца (для пачки: не запрашивать его заново на каждый лот).
    my_lots_cache — {node_id: [мои лоты раздела]}: проверка дубликатов один раз на раздел в пачке."""
    acc = crd.account
    if not getattr(acc, "is_initiated", True):
        raise CloneError("Cardinal ещё подключается к FunPay", todo="Подожди минуту и пришли ссылку снова.")
    my_id = getattr(acc, "id", None)
    notes, warnings = EvList(log, "note"), EvList(log, "warning")
    # 1) страница лота (RU) — основной источник для чужого лота
    page = None
    try:
        page = parse_offer_page(http_get(crd, f"lots/offer?id={lot_id}"), my_id)
        _ev(log, "page_parsed", lang="ru", detected=page.lang, params_count=len(page.params))
        _ev(log, "source", source="page", note=f"страница лота загружена (язык {page.lang}, параметров {len(page.params)})")
        if page.lang == "en":
            warnings.append("Страница лота пришла на английском — RU-поля могут оказаться английскими (проверь локаль аккаунта)")
    except CloneError as e:
        if e.kind == "rate":
            raise
        logger.warning("Clone: страница лота %s: %s", lot_id, e.reason)
        _ev(log, "source", source="page", note=f"страница лота недоступна: {e.reason}")
    except Exception as e:
        clog_exc("Clone: не удалось загрузить/разобрать страницу лота %s", lot_id)
        _ev(log, "source", source="page", note=f"страница лота не разобрана: {type(e).__name__}")
    # 2) get_lot_fields — штатно работает только для своих лотов; для чужих ожидаем исключение
    orig: dict = {}
    sub_from_fields = None
    try:
        THROTTLE.wait()
        lf = acc.get_lot_fields(lot_id)
        f = dict(getattr(lf, "fields", None) or {})
        if f.get("fields[summary][ru]"):
            orig = f
            sub_from_fields = getattr(getattr(lf, "subcategory", None), "id", None)
            notes.append("поля прочитаны через get_lot_fields")
            _ev(log, "source", source="get_lot_fields", note=f"прочитано полей: {len(f)}")
        else:
            _ev(log, "source", source="get_lot_fields", note="ответ без fields[summary][ru] — не используется")
    except Exception as e:
        logger.info("Clone: get_lot_fields(%s) недоступен (%r) — это нормально для чужого лота", lot_id, e)
        _ev(log, "source", source="get_lot_fields", note=f"недоступен: {type(e).__name__} (нормально для чужого лота)")
    # 3) запасной путь: Account.get_lot_page (если есть в этой версии)
    lp = None
    if page is None and not orig and hasattr(acc, "get_lot_page"):
        try:
            THROTTLE.wait()
            lp = acc.get_lot_page(lot_id)
            page = OfferPage(title=getattr(lp, "short_description", "") or "",
                             desc=getattr(lp, "full_description", "") or "",
                             seller_id=getattr(lp, "seller_id", None),
                             node_id=getattr(getattr(lp, "subcategory", None), "id", None))
            _ev(log, "source", source="get_lot_page", note="страница получена через Account.get_lot_page")
            warnings.append("Страница разобрана через get_lot_page: поля категории (платформа, уровни…) недоступны")
        except Exception as e:
            clog_exc("Clone: get_lot_page(%s) не сработал", lot_id)
            _ev(log, "source", source="get_lot_page", note=f"не сработал: {type(e).__name__}")
    if page is None and not orig:
        raise CloneError("Не удалось получить данные лота (страница недоступна, лот удалён или нужна капча)",
                         todo="Открой ссылку в браузере; если лот есть — смотри лог Cardinal.")
    # 4) карточка лота у продавца: цена, автовыдача, раздел
    short = None
    seller_id = page.seller_id if page else None
    prof = seller_profile                                  # пачка: профиль уже загружен один раз
    if prof is not None and not seller_id:
        seller_id = getattr(prof, "id", None)
    if prof is not None:
        _ev(log, "seller_profile", via="batch_cache")
    try:
        if prof is None and seller_id:
            THROTTLE.wait()
            if "locale" in inspect.signature(acc.get_user).parameters:
                prof = acc.get_user(int(seller_id), locale="ru")
            else:
                prof = acc.get_user(int(seller_id))
        if prof is not None:
            if hasattr(prof, "get_lot"):
                short = prof.get_lot(lot_id)
            if short is None:
                short = next((l for l in prof.get_lots() if int(l.id) == lot_id), None)
    except Exception:
        clog_exc("Clone: get_user(%s) не сработал", seller_id)
    _ev(log, "seller_card", seller_id=seller_id, found=short is not None)
    if short is None and not orig:
        warnings.append("Лот не найден в профиле продавца — цена/автовыдача/раздел могут быть неизвестны")
    # 5) раздел
    node_id = None
    node_via = ""
    if short is not None and getattr(short, "subcategory", None) is not None:
        if not getattr(short.subcategory, "is_common", True):
            raise CloneError("Это лот раздела «валюта» — такие лоты плагин не клонирует",
                             todo="Поддерживаются только обычные разделы (/lots/…).")
        node_id = short.subcategory.id
        node_via = "seller_card"
    if not node_id and sub_from_fields:
        node_id, node_via = sub_from_fields, "get_lot_fields"
    if not node_id and page and page.node_id:
        node_id, node_via = page.node_id, "page_heuristic"
        warnings.append("Раздел определён по ссылке на странице (эвристика) — проверь название раздела в отчёте")
    if not node_id:
        raise CloneError("Не удалось определить раздел (node_id) лота",
                         todo="Требует проверки: см. блок «ТРЕБУЕТ ПРОВЕРКИ» в описании плагина.")
    node_id = int(node_id)
    _ev(log, "node", node_id=node_id, via=node_via, page_node=page.node_id if page else None)
    if node_via != "page_heuristic" and page and page.node_id and int(page.node_id) != node_id:
        warnings.append(f"Раздел по карточке/полям лота ({node_id}) и по ссылке на странице ({page.node_id}) не совпали — "
                        f"использую {node_id}")
    sub = None
    try:
        THROTTLE.wait()
        sub = acc.get_subcategory(fp_enums.SubCategoryTypes.COMMON, node_id)
    except Exception:
        clog_exc("Clone: get_subcategory(%s) не сработал", node_id)
    if sub is None:
        raise CloneError(f"Раздел {node_id} не найден среди обычных разделов аккаунта",
                         todo="Cardinal мог не загрузить категории — перезапусти бота.")
    plan = Plan(lot_id=lot_id, node_id=node_id, sub=sub, notes=notes, warnings=warnings,
                sub_name=getattr(sub, "fullname", None) or getattr(sub, "name", str(node_id)),
                cur=_sym(short))
    plan.source = "get_lot_fields" if orig else "страница лота"
    _ev(log, "plan", sub_name=plan.sub_name, node_id=node_id, currency=plan.cur, source=plan.source)
    # 6) форма создания лота — список полей категории и признак обязательности
    metas: dict = {}
    ff = FORM_FAIL.get(node_id)
    if not orig and ff and time.time() - ff[0] < FORM_FAIL_TTL:        # раздел недавно уже не отдал форму — не долбим FunPay
        _ev(log, "form_missing", node_id=node_id, cached=True, reason=ff[1])
        raise CloneError(ff[1], kind="section", todo=ff[2] or None)
    try:
        metas = parse_create_form(http_get(crd, f"lots/offerEdit?node={node_id}"), node_id, log)
        FORM_FAIL.pop(node_id, None)
    except CloneError as e:
        if e.kind == "section":
            FORM_FAIL[node_id] = (time.time(), e.reason, e.todo or "")
        if not orig:
            raise
        warnings.append(f"Форма создания недоступна ({e.reason}) — обязательность полей не проверена")
    except Exception:
        clog_exc("Clone: форма создания лота node=%s", node_id)
        if not orig:
            raise CloneError("Не удалось загрузить форму создания лота", todo="Смотри лог Cardinal.")
        warnings.append("Форма создания недоступна — обязательность полей не проверена")
    form_fallback = False
    if not metas:
        form_fallback = True
        metas = {k: FormMeta(name=k, kind="hidden" if k in CORE_NAMES else "text", value=str(v))
                 for k, v in orig.items()}
    _ev(log, "form_parsed", fields=list(metas), required=[n for n, m in metas.items() if m.required],
        fallback_from_orig=form_fallback,
        info=[{"name": n, "label": m.label, "kind": m.kind, "required": m.required, "options": len(m.options),
               "default": clip(m.value, 60) if m.kind != "hidden" else ""}
              for n, m in list(metas.items())[:80] if m.kind != "hidden"])
    # 7) значения полей категории из оригинала
    params = page.params if page else {}
    page_labels = [k for k in params if k not in SERVICE_PARAMS]
    values: dict = {}
    diag: dict = {}                 # имя поля → (текст на странице, код причины, подпись параметра): что осталось пустым и почему
    filled = plan.filled            # что подставлено НЕ из оригинала: (имя, подпись, значение, как)
    mode_fill = st["auto_fill_required"]
    for name, m in metas.items():
        if name in CORE_NAMES or name.startswith("fields[summary]") or name.startswith("fields[desc]"):
            continue
        ov = orig.get(name)
        src, shown, code, pkey = "empty", None, "", None
        if m.kind == "hidden":
            if ov not in (None, "") and name.startswith("fields["):
                values[name], src = str(ov), "orig"
            else:
                values[name], src = m.value, "form"
        elif ov not in (None, ""):
            values[name], src = str(ov), "orig"
        elif m.kind == "checkbox":
            values[name] = ""
        else:
            pkey, shown, how = find_param(params, m.label) if m.label else (None, None, "")
            if how == "partial":
                notes.append(f"«{m.label}»: сопоставлено с параметром «{pkey}» по неточной подписи")
            if m.kind in ("select", "radio"):
                val, code = match_option_ex(m, shown)
                if val:
                    values[name], src = val, "option_match"
                elif code == "no_param" and m.explicit_default and m.value:
                    values[name], src = m.value, "form_default"      # оригинал поле не показывает — берём выбор самой формы
                    filled.append((name, m.label or name, m.value, "form_default"))
                else:
                    values[name] = ""
            else:
                txt = (number_text(shown) if m.kind == "number" else (shown or "")).strip()
                values[name] = txt
                if txt:
                    src, code = "page_param", "ok"
                else:
                    code = "no_param" if shown is None else "empty_param"
        if m.kind not in ("hidden", "checkbox") and not str(values.get(name, "")).strip():
            diag[name] = (shown, code or "empty_param", pkey)
        _log_field(log, name, values[name], src, label=m.label, shown=shown, reason=code or None)

    def apply_default(name: str, dv: str, how: str):
        """Подставляет дефолт; для списков переводит текст варианта в его value."""
        m0 = metas.get(name)
        real = dv
        if m0 is not None and m0.options and not any(v == dv for v, _ in m0.options):
            mv, _c = match_option_ex(m0, dv)
            if mv:
                real = mv
                notes.append(f"{name}: дефолт «{dv}» сопоставлен с вариантом {mv}")
            elif m0.kind in ("select", "radio"):
                warnings.append(f"{name}: дефолт «{dv}» не найден среди вариантов формы — FunPay может отклонить лот")
        values[name] = real
        diag.pop(name, None)
        label0 = (m0.label if m0 is not None else "") or name
        filled.append((name, label0, real, how))
        notes.append(f"{name}: взят дефолт из настроек")
        _log_field(log, name, real, "default", label=label0, reason=how)
        metas.setdefault(name, FormMeta(name=name, kind="text", label=name))

    label_to_name = {nlabel(m.label): n for n, m in metas.items() if m.label and m.kind != "hidden"}
    for name, dv in st["defaults"].items():                       # дефолты из настроек — только вместо пустых
        if name not in metas and nlabel(name) in label_to_name:   # ключ — название поля, а не имя: разберём ниже
            if mode_fill == "off":
                warnings.append(f"Дефолт «{name}» задан по названию поля — включи «Дозаполнение: только из defaults» "
                                f"или укажи имя поля ({label_to_name[nlabel(name)]})")
            continue
        if not str(values.get(name, "")).strip():
            apply_default(name, dv, "defaults")
    if mode_fill != "off" and st["defaults"]:                     # дефолты по человекочитаемому названию поля
        by_label = {nlabel(k): v for k, v in st["defaults"].items()}
        for name in list(diag):
            m = metas.get(name)
            if m is None or not m.label or str(values.get(name, "")).strip():
                continue
            dv = by_label.get(nlabel(m.label))
            if dv is not None and name not in st["defaults"]:
                apply_default(name, dv, "defaults_label")
    # 8) RU-поля
    title_ru = (orig.get("fields[summary][ru]") or (page.title if page else "") or
                (getattr(short, "description", "") if short else "")).strip()
    desc_ru = (orig.get("fields[desc][ru]") or (page.desc if page else "") or "").strip()
    if not title_ru:
        raise CloneError("Не удалось прочитать русское название лота", field="fields[summary][ru]",
                         todo="Требует проверки: страница лота не отдала «Краткое описание».")
    values["fields[summary][ru]"] = title_ru[:SUMMARY_MAX]
    values["fields[desc][ru]"] = desc_ru[:DESC_MAX]
    plan.title_ru = values["fields[summary][ru]"]
    if log is not None:
        log.title_ru = plan.title_ru
    _ev(log, "ru_fields", title=plan.title_ru, desc_len=len(values["fields[desc][ru]"]))
    # 9) EN-поля (без кириллицы)
    page_en = None
    try:
        page_en = parse_offer_page(http_get(crd, f"lots/offer?id={lot_id}", locale="en"), my_id)
        _ev(log, "page_parsed", lang="en", detected=page_en.lang, params_count=len(page_en.params))
    except Exception as e:
        if isinstance(e, CloneError) and e.kind == "rate":
            raise
        logger.warning("Clone: EN-страница лота %s недоступна — перейду к ручному тексту/словарю", lot_id)
        _ev(log, "source", source="page", note=f"EN-страница недоступна: {type(e).__name__}")
    t_en = resolve_en(title_ru, orig.get("fields[summary][en]"), page_en.title if page_en and page_en.lang != "ru" else None,
                      st["en_title_override"], st, "EN-название", notes, log)
    d_en = resolve_en(desc_ru, orig.get("fields[desc][en]"), page_en.desc if page_en and page_en.lang != "ru" else None,
                      st["en_desc_override"], st, "EN-описание", notes, log)
    if len(t_en) > SUMMARY_MAX:
        t_en = clip_words(t_en, SUMMARY_MAX)
        warnings.append(f"EN-название обрезано до {SUMMARY_MAX} символов")
    values["fields[summary][en]"] = t_en
    values["fields[desc][en]"] = d_en[:DESC_MAX]
    plan.title_en = t_en
    # прочие пары [ru]/[en] (например payment_msg): EN из RU через ту же цепочку
    for name in [n for n in list(values) if n.endswith("[en]") and not n.startswith(("fields[summary]", "fields[desc]"))]:
        ru_val = values.get(name[:-4] + "[ru]", "")
        if CYR.search(values[name] or "") or (not values[name] and ru_val):
            values[name] = resolve_en(ru_val, values[name], None, "", st, name, notes, log) if ru_val else ""
    # 10) цена
    price_src = to_float(orig.get("price"), 0) or (to_float(getattr(short, "price", 0), 0) if short else 0)
    if price_src <= 0:
        raise CloneError("Не удалось определить цену оригинала", field="price",
                         todo="Требует проверки: лот не найден в профиле продавца. Пришли ссылку ещё раз позже.")
    plan.orig_price = price_src
    plan.new_price, plan.price_note = calc_price(price_src, st)
    _ev(log, "price", orig=price_src, new=plan.new_price, note=plan.price_note, mode=st["price_mode"])
    if plan.new_price <= 0:
        raise CloneError(f"Итоговая цена {plan.new_price} ≤ 0", field="price", todo="Проверь наценку в настройках.")
    values["price"] = f"{plan.new_price:.2f}"
    # 11) автовыдача / secrets / количество
    if orig:
        orig_auto = orig.get("auto_delivery") == "on"
    elif short is not None and hasattr(short, "auto"):
        orig_auto = bool(short.auto)
    else:
        orig_auto = False
        warnings.append("Автовыдачу оригинала определить не удалось — считаю, что её нет (требует проверки)")
    mode = st["auto_delivery_mode"]
    plan.auto = True if mode == "force_on" else False if mode == "force_off" else orig_auto
    if plan.auto:
        lines = [x.strip() for x in st["secrets_template"].replace("\r", "").split("\n") if x.strip()]
        _ev(log, "secrets_count", count=len(lines), mask="<hidden>")      # содержимое secrets в лог не пишется
        if not lines:
            raise CloneError("Нужна автовыдача, но шаблон secrets в настройках пуст", field="secrets",
                             todo="Заполни шаблон secrets в меню /clone (одна строка = один товар).")
        plan.secrets, plan.amount = lines, len(lines)
        values["auto_delivery"], values["secrets"] = "on", "\n".join(lines)
    else:
        plan.amount = st["default_amount"]
        values.pop("auto_delivery", None)
        values["secrets"] = ""
    _ev(log, "auto", orig_auto=orig_auto, mode=mode, auto=plan.auto, amount=plan.amount)
    values["amount"] = str(plan.amount)
    values["active"] = "on"
    values["offer_id"], values["node_id"] = "0", str(node_id)
    for k in ("csrf_token", "location"):
        if k in metas and k not in values:
            values[k] = metas[k].value
    plan.values = values
    # 12) проверка EN-полей на кириллицу
    for name, val in values.items():
        if name.endswith("[en]") and CYR.search(val or ""):
            what = "EN-название" if "summary" in name else "EN-описание" if "desc" in name else f"EN-поле {name}"
            raise CloneError(f"{what} содержит кириллицу: «{find_cyrillic(val)}»", field=name,
                             todo="измени шаблон перевода или добавь ручной EN-текст в настройки.")
    # 13) обязательные поля категории (+ управляемое дозаполнение auto_fill_required)
    required_extra = set(st["required_fields"])
    problems, details = [], []
    for name, m in metas.items():
        if m.kind == "hidden" or name in SKIP_REQUIRED:
            continue
        is_req = m.required or name in required_extra
        if not is_req or str(values.get(name, "")).strip():
            continue
        if mode_fill == "first_option" and m.kind in ("select", "radio"):
            first = next(((v, t) for v, t in m.options if v != ""), None)
            if first is not None:
                values[name] = first[0]
                filled.append((name, m.label or name, first[0], "first_option"))
                warnings.append(f"Поле «{m.label or name}» дозаполнено первой опцией «{clip(first[1], 40)}» ({first[0]}) — "
                                f"в оригинале значения не нашлось; проверь, что это верно")
                _log_field(log, name, first[0], "auto_first_option", label=m.label, options=len(m.options))
                diag.pop(name, None)
                continue
        shown, code, pkey = diag.get(name) or (None, "empty_param", None)
        det = field_detail(m, shown, code, pkey, page_labels, True)
        details.append(det)
        hint = ""
        if det["options"]:
            hint = (" Варианты: " + "; ".join(f"{v}={clip(t, 20)}" for v, t in det["options"][:OPTS_SHOW])
                    + (f"… (всего {det['options_total']})" if det["options_total"] > OPTS_SHOW else "") + ".")
        orig_txt = f" В оригинале: «{det['shown']}»." if det["shown"] else ""
        problems.append((name, f"⚠️ Поле «{m.label or name}» ({name}) пустое: {det['reason']}.{orig_txt}{hint} "
                               f'Добавь дефолт: defaults:{{"{name}": "значение"}} или включи «Дозаполнение».'))
        _ev(log, "field_diag", **det)
    if problems:
        names_txt = ", ".join(clip(d["label"] or d["name"], 25) for d in details[:4])
        if len(details) > 4:
            names_txt += f" и ещё {len(details) - 4}"
        raise CloneError(f"Обязательных полей пусто: {len(problems)} ({names_txt})",
                         field=", ".join(n for n, _ in problems),
                         todo="задай значения в «Дефолты полей» (по имени поля или по названию) либо включи «🔧 Дозаполнение» "
                              "в «🧩 Поля лота», и повтори.",
                         problems=problems, details=details)
    # 14) статистика заполненности полей категории
    cat = [m for n, m in metas.items() if m.kind != "hidden" and n not in CORE_NAMES
           and not n.startswith(("fields[summary]", "fields[desc]"))]
    plan.cat_total = len(cat)
    plan.cat_filled = sum(1 for m in cat if str(values.get(m.name, "")).strip())
    plan.cat_empty_optional = [m.label or m.name for m in cat if not str(values.get(m.name, "")).strip()]
    _ev(log, "fields_summary", total=plan.cat_total, filled=plan.cat_filled)
    _ev(log, "cat_empty_optional", count=len(plan.cat_empty_optional), labels=plan.cat_empty_optional[:30])
    # 15) дубликат у меня (в пачке мои лоты раздела читаются один раз и берутся из my_lots_cache)
    try:
        if my_lots_cache is not None and node_id in my_lots_cache:
            mine = my_lots_cache[node_id]
            _ev(log, "my_lots", via="batch_cache", count=len(mine))
        else:
            THROTTLE.wait()
            mine = list(acc.get_my_subcategory_lots(node_id))
            if my_lots_cache is not None:
                my_lots_cache[node_id] = mine
        plan.my_ids = {int(l.id) for l in mine}
        dup = None
        if st["skip_duplicates"]:
            key = " ".join(plan.title_ru.casefold().split())
            dup = next((l for l in mine if getattr(l, "active", True) and
                        " ".join((l.description or "").casefold().split()) == key), None)
        _ev(log, "duplicates", checked=bool(st["skip_duplicates"]), my_lots=len(plan.my_ids),
            found=getattr(dup, "id", None))
        if dup is not None:
            raise CloneError(f"У вас уже есть активный лот с таким названием (id {dup.id})", field="fields[summary][ru]",
                             todo="Если нужен дубль — выключи skip_duplicates в настройках.", kind="duplicate")
    except CloneError:
        raise
    except Exception:
        clog_exc("Clone: не прочитал мои лоты раздела %s", node_id)
        warnings.append("Не удалось проверить дубликаты среди моих лотов")
    return plan
# ───────────────────────── LotFields и сохранение ─────────────────────────
def _set_attr(lf, attr: str, value):
    if not hasattr(lf, attr):
        return
    cur = getattr(lf, attr, None)
    try:
        if isinstance(cur, list) and isinstance(value, str):
            value = value.split("\n") if value else []
        elif isinstance(cur, str) and isinstance(value, list):
            value = "\n".join(value)
        setattr(lf, attr, value)
    except Exception:
        logger.debug("Clone: не удалось выставить LotFields.%s", attr, exc_info=True)
def make_lot_fields(plan: Plan, log=None):
    """Собирает LotFields(lot_id=0, …) и проверяет, что renew_fields() не потерял наши значения."""
    if LotFields is None:
        raise CloneError("FunPayAPI.types.LotFields недоступен в этой версии Cardinal",
                         todo="Требует проверки: см. блок «ТРЕБУЕТ ПРОВЕРКИ».")
    v = plan.values
    try:
        kwargs = {}
        if "subcategory" in inspect.signature(LotFields.__init__).parameters:
            kwargs["subcategory"] = plan.sub
        lf = LotFields(0, dict(v), **kwargs)
    except Exception as e:
        clog_exc("Clone: конструктор LotFields не подошёл")
        raise CloneError(f"Не удалось создать LotFields: {type(e).__name__}",
                         todo="Требует проверки: сигнатура LotFields в этой версии Cardinal.")
    _set_attr(lf, "title_ru", v["fields[summary][ru]"])
    _set_attr(lf, "title_en", v["fields[summary][en]"])
    _set_attr(lf, "description_ru", v["fields[desc][ru]"])
    _set_attr(lf, "description_en", v["fields[desc][en]"])
    _set_attr(lf, "price", plan.new_price)
    _set_attr(lf, "amount", plan.amount)
    _set_attr(lf, "active", True)
    _set_attr(lf, "auto_delivery", plan.auto)
    _set_attr(lf, "secrets", plan.secrets if plan.auto else [])
    renew = getattr(lf, "renew_fields", None)
    final = None
    renew_state = "нет метода renew_fields"
    if callable(renew):
        try:
            res = renew()
            final = (getattr(res, "fields", None) if res is not None else None) or lf.fields
            renew_state = "ok"
        except Exception as e:
            clog_exc("Clone: renew_fields упал")
            renew_state = f"упал: {type(e).__name__}"
            _ev(log, "warning", text=f"renew_fields упал ({type(e).__name__}: {clip(str(e), 150)}) — использую lf.fields")
    final = final if isinstance(final, dict) else lf.fields
    # финальная проверка того, что реально уйдёт в FunPay
    checks = ["fields[summary][ru]", "fields[summary][en]", "fields[desc][ru]", "fields[desc][en]"]
    for k in checks:
        if str(final.get(k) or "") != v[k]:
            raise CloneError("LotFields изменил/потерял значение поля перед отправкой", field=k,
                             todo="Требует проверки: имена атрибутов LotFields в этой версии Cardinal.")
    if abs(to_float(final.get("price"), -1) - plan.new_price) > 0.001:
        raise CloneError("LotFields изменил цену перед отправкой", field="price", todo="Требует проверки: LotFields.price.")
    if final.get("active") not in ("on", True, "1", 1):
        raise CloneError("LotFields не включил лот (active)", field="active", todo="Требует проверки: LotFields.active.")
    if plan.auto and final.get("auto_delivery") not in ("on", True, "1", 1):
        raise CloneError("LotFields не включил автовыдачу", field="auto_delivery", todo="Требует проверки: LotFields.auto_delivery.")
    for k in [n for n in final if isinstance(n, str) and n.endswith("[en]")]:
        if CYR.search(str(final.get(k) or "")):
            raise CloneError(f"В итоговых данных {k} найдена кириллица: «{find_cyrillic(str(final[k]))}»", field=k,
                             todo="измени шаблон перевода или добавь ручной EN-текст в настройки.")
    plan.values = {k: ("" if val is None else str(val)) for k, val in final.items() if k != "csrf_token"}
    _ev(log, "make_lot_fields", result="ok", renew=renew_state,
        keys=sorted(str(k) for k in plan.values if not _is_sensitive(k)))
    return lf
def do_save(crd, plan: Plan, lf, log=None, my_lots_cache: dict | None = None):
    acc = crd.account
    if CANCEL_EVENT.is_set():
        raise CloneCancelled("before_do_save")
    THROTTLE.wait()
    if CANCEL_EVENT.is_set():                  # последняя точка отмены: save_lot ещё не вызывался
        raise CloneCancelled("before_do_save")
    try:
        acc.save_lot(lf)
    except Exception as e:
        errs = getattr(e, "errors_dict", None)
        if errs is not None or type(e).__name__ == "LotSavingError":
            msg = getattr(e, "error_message", None) or str(e)
            clog_exc("Clone: FunPay отклонил сохранение лота")
            raise CloneError(f"FunPay отклонил сохранение: {clip(msg, 200)}",
                             field=", ".join(errs) if errs else None,
                             problems=[(str(k), str(v)) for k, v in (errs or {}).items()],
                             todo="исправь указанные поля (defaults в настройках) и повтори.")
        raise
    new_id = None
    try:
        THROTTLE.wait()
        after = list(acc.get_my_subcategory_lots(plan.node_id))
        if my_lots_cache is not None:                      # кеш пачки остаётся актуальным без лишних запросов
            my_lots_cache[plan.node_id] = after
        key = " ".join(plan.title_ru.casefold().split())
        fresh = [l for l in after if plan.my_ids is None or int(l.id) not in plan.my_ids]
        match = [l for l in fresh if " ".join((l.description or "").casefold().split()) == key] or fresh
        if len(match) >= 1:
            new_id = int(match[0].id)
    except Exception:
        clog_exc("Clone: не удалось определить id созданного лота")
        if my_lots_cache is not None:
            my_lots_cache.pop(plan.node_id, None)          # кеш мог устареть — следующий лот раздела перечитает
    _ev(log, "save", result="ok", new_lot_id=new_id,
        note="" if new_id else "save_lot выполнен, но id созданного лота определить не удалось")
    return new_id
# ───────────────────────── отчёты ─────────────────────────
def budget(lines: list) -> str:
    out, size = [], 0
    for ln in lines:
        if size + len(ln) + 1 > REPORT_BUDGET:
            out.append("…(сообщение сокращено)")
            break
        out.append(ln)
        size += len(ln) + 1
    return "\n".join(out)
def _core_lines(plan: Plan) -> list:
    cur = plan.cur
    lines = [f"   Цена: {plan.new_price:.2f} {cur} (было {plan.orig_price:.2f} {cur}, {esc(plan.price_note)})",
             f"   Название RU: {esc(clip(plan.title_ru, 120))}",
             f"   Название EN: {esc(clip(plan.title_en, 120))}",
             f"   Раздел: {esc(clip(plan.sub_name, 80))} (node {plan.node_id})"]
    if plan.cat_total:
        if plan.cat_filled == plan.cat_total:
            lines.append(f"   Поля: все заполнены ({plan.cat_filled}/{plan.cat_total})")
        else:
            empty = ", ".join(esc(clip(x, 30)) for x in plan.cat_empty_optional[:6])
            lines.append(f"   Поля: заполнено {plan.cat_filled}/{plan.cat_total}; необязательные пустые: {empty}")
    else:
        lines.append("   Поля: дополнительных полей в категории нет")
    if plan.auto:
        lines.append(f"   Автовыдача: вкл., secrets: {len(plan.secrets)} шт., количество {plan.amount}")
    else:
        lines.append(f"   Автовыдача: выкл., количество {plan.amount}")
    return lines
def _filled_lines(plan: Plan) -> list:
    """Блок «🔧 Дозаполнено» — что уйдёт в FunPay не из оригинала."""
    if not plan.filled:
        return []
    lines = ["", "🔧 <b>Дозаполнено (не из оригинала):</b>"]
    for name, label, val, how in plan.filled[:12]:
        title = clip(label or name, 40)
        extra = f" — {esc(HOW_TITLE.get(how, how))}"
        if label and label != name:
            title += f" ({name})"
        lines.append(f"   • {esc(clip(title, 70))} = <code>{esc(clip(val, 60))}</code>{extra}")
    if len(plan.filled) > 12:
        lines.append(f"   … и ещё {len(plan.filled) - 12}")
    return lines
def clone_report_ok(plan: Plan, new_id) -> str:
    if new_id:
        link = f"https://funpay.com/lots/offer?id={new_id}"
        head = f'✅ Лот создан: <a href="{link}">{link}</a>'
    else:
        head = "✅ Лот создан (ссылку определить не удалось — проверь «Мои предложения» в разделе)"
    lines = [head] + _core_lines(plan) + _filled_lines(plan)
    lines += [f"   ℹ️ {esc(n)}" for n in plan.notes[-6:]]
    lines += [f"   ⚠️ {esc(w)}" for w in plan.warnings]
    return budget(lines)
def clone_report_test(plan: Plan) -> str:
    lines = ["🧪 Тест: лот был бы создан с такими полями:"] + _core_lines(plan) + _filled_lines(plan)
    lines.append("   Проверки пройдены: EN без кириллицы, обязательные поля, дубликаты, сборка LotFields. save_lot НЕ вызывался.")
    lines.append("")
    for k, val in plan.values.items():
        if k in ("offer_id", "csrf_token", "location") or not str(val).strip():
            continue
        shown = f"<{len(plan.secrets)} строк, скрыто>" if k == "secrets" else clip(str(val).replace("\n", " ⏎ "), 70)
        lines.append(f"<code>{esc(k)}</code> = {esc(shown)}")
    lines += [""] + [f"ℹ️ {esc(n)}" for n in plan.notes] + [f"⚠️ {esc(w)}" for w in plan.warnings]
    return budget(lines)
def _detail_lines(d: dict) -> list:
    """Человекочитаемое описание одного пустого обязательного поля (для отчёта и экрана лога)."""
    kind_t = {"select": "список", "radio": "выбор", "text": "текст", "textarea": "текст",
              "number": "число"}.get(d.get("kind"), d.get("kind") or "поле")
    label = d.get("label") or d.get("name") or "?"
    lines = [f"   • <b>{esc(clip(label, 60))}</b> <code>{esc(d.get('name'))}</code> — {esc(kind_t)}, обязательное"]
    if d.get("shown"):
        lines.append(f"      В оригинале: «{esc(clip(d.get('shown'), 80))}»")
    else:
        lines.append("      В оригинале: значения нет")
    if d.get("reason"):
        lines.append(f"      Почему пусто: {esc(d.get('reason'))}")
    opts = d.get("options") or []
    if opts:
        total = int(d.get("options_total") or len(opts))
        pairs = "; ".join(f"{esc(o[0])}={esc(clip(o[1], 20))}" for o in opts[:OPTS_SHOW] if isinstance(o, (list, tuple)) and len(o) == 2)
        lines.append(f"      Варианты: {pairs}" + (f" … (ещё {total - OPTS_SHOW})" if total > OPTS_SHOW else ""))
    elif d.get("page_labels") and d.get("reason_code") == "no_param":
        lines.append("      На странице лота есть: " + esc(clip(", ".join(str(x) for x in d["page_labels"]), 120)))
    example = "значение из вариантов" if opts else "значение"
    lines.append(f"      Дефолт: <code>{esc(json.dumps({d.get('name'): example}, ensure_ascii=False))}</code>")
    return lines
def format_all_options(details: list) -> list:
    """Полный список вариантов всех полей → список сообщений (каждое укладывается в лимит Telegram)."""
    chunks, cur = [], ""
    for d in details:
        head = f"📋 <b>{esc(d.get('label') or d.get('name'))}</b> <code>{esc(d.get('name'))}</code>"
        if d.get("shown"):
            head += f"\nВ оригинале: «{esc(clip(d.get('shown'), 100))}»"
        body = [f"<code>{esc(o[0])}</code> = {esc(o[1])}" for o in (d.get("options") or [])
                if isinstance(o, (list, tuple)) and len(o) == 2]
        block = [head] + body
        for ln in block:
            if len(cur) + len(ln) + 1 > REPORT_BUDGET:
                chunks.append(cur)
                cur = ""
            cur += ln + "\n"
        cur += "\n"
    if cur.strip():
        chunks.append(cur)
    return chunks
def clone_report_fail(e: CloneError) -> str:
    lines = ["❌ Не удалось создать лот", f"   Причина: {esc(e.reason)}"]
    if e.details:
        for d in e.details[:6]:
            lines += _detail_lines(d)
        if len(e.details) > 6:
            lines.append(f"   … и ещё полей: {len(e.details) - 6} (см. лог операции)")
        if any(len(d.get("options") or []) > OPTS_SHOW for d in e.details):
            lines.append("   Остальные варианты — кнопка «📋 Все варианты» под отчётом.")
    else:
        if e.field:
            lines.append(f"   Поле: {esc(e.field)}")
        for name, text in e.problems[:12]:
            lines.append(f"   • {esc(text)}" if text.startswith("⚠️") else f"   • {esc(name)}: {esc(clip(text, 150))}")
    if e.todo:
        lines.append(f"   Что делать: {esc(e.todo)}")
    return budget(lines)
def clone_report_cancel(plan, created: bool, new_id=None) -> str:
    """Итог отменённого одиночного клонирования. created=True — отмена пришла, когда save_lot уже отработал."""
    if not created:
        return "⏹ Отменено до создания лота. Ничего не изменено."
    if new_id:
        link = f"https://funpay.com/lots/offer?id={new_id}"
        head = (f'⏹ Отменено после создания лота <a href="{link}">{new_id}</a>. '
                "Лот создан, его можно оставить или удалить вручную.")
    else:
        head = ("⏹ Отменено после создания лота (id определить не удалось — проверь «Мои предложения» в разделе). "
                "Лот создан, его можно оставить или удалить вручную.")
    lines = [head]
    if plan is not None:
        lines += _core_lines(plan)
    return budget(lines)
def run_clone(crd, url: str, out: dict | None = None, seller_profile=None, my_lots_cache: dict | None = None,
              st: dict | None = None) -> str:
    """Единая точка входа. out (необязательно): сюда кладутся log_file и (по завершении) outcome, reason, kind,
    title_ru, price, cur, new_id. seller_profile / my_lots_cache / st — для пачки (по умолчанию как раньше)."""
    st = st or clone_snapshot()
    log = None
    plan = None
    step = "parse_offer_url"
    outcome, reason, new_id, kind = "fail", "", None, ""
    nested = bool(out is not None and out.get("in_batch"))       # внутри пачки отмену разбирает и сбрасывает сама пачка
    try:
        lot_id = parse_offer_url(url)
        logger.info("Clone: старт клонирования лота %s (test_mode=%s)", lot_id, st["test_mode"])
        log = open_log(lot_id, st["test_mode"])
        if log is not None and log.path and out is not None:
            out["log_file"] = log.file
        if out is not None and out.get("batch_file"):
            _ev(log, "batch", file=out["batch_file"])
        _ev(log, "step", name="parse_offer_url", state="ok")
        step = "build_plan"
        if CANCEL_EVENT.is_set():
            raise CloneCancelled("before_build_plan")
        _ev(log, "step", name=step, state="begin")
        plan = build_plan(crd, lot_id, st, log, seller_profile, my_lots_cache)
        step = "make_lot_fields"
        _ev(log, "step", name=step, state="begin")
        lf = make_lot_fields(plan, log)
        if CANCEL_EVENT.is_set():                  # до do_save: ничего не создано, отмена безопасна (и в тесте тоже)
            raise CloneCancelled("before_do_save")
        if st["test_mode"]:
            logger.info("Clone: тест лота %s пройден", lot_id)
            _ev(log, "save", result="test_skip", note="тест-режим: save_lot не вызывался")
            text = clone_report_test(plan)
            outcome, reason = "test", "тест пройден, save_lot не вызывался"
            return text
        step = "do_save"
        _ev(log, "step", name=step, state="begin")
        try:
            new_id = do_save(crd, plan, lf, log, my_lots_cache)
        except CloneCancelled:
            raise
        except Exception as e:
            _ev(log, "save", result="fail", error=clip(getattr(e, "reason", None) or str(e), 300),
                field=getattr(e, "field", None))
            raise
        logger.info("Clone: лот %s склонирован → %s", lot_id, new_id)
        text = clone_report_ok(plan, new_id)
        outcome, reason = "success", ""
        if not nested and CANCEL_EVENT.is_set():   # отмена пришла во время save_lot: лот уже создан, честно сообщаем
            outcome, reason = "cancelled", "user_cancel"
            _ev(log, "cancel", reason="user_cancel", at_step="during_do_save", created=True, new_lot_id=new_id)
            return clone_report_cancel(plan, True, new_id)
        return text
    except CloneCancelled as e:
        outcome, reason = "cancelled", "user_cancel"
        _ev(log, "cancel", reason="user_cancel", at_step=e.at_step)
        if out is not None:
            out["cancel_step"] = e.at_step
        logger.info("Clone: клонирование отменено пользователем (%s)", e.at_step)
        return clone_report_cancel(plan, False)
    except CloneError as e:
        logger.warning("Clone: отказ: %s | поле: %s", e.reason, e.field)
        reason, kind = e.reason, e.kind
        _ev(log, "error", step=step, reason=e.reason, field=e.field, todo=e.todo, kind=e.kind,
            problems=[[n, clip(t, 300)] for n, t in e.problems[:12]], details=e.details)
        if out is not None and any(d.get("options") for d in e.details):
            out["opts_more"] = True
        _ev(log, "traceback", text=traceback.format_exc(), expected=True)
        return clone_report_fail(e)
    except Exception as e:
        clog_exc("Clone: непредвиденная ошибка клонирования", source="clone", level="error", lot_id=locals().get("lot_id"), step=step)
        kind = classify_exc(e)
        reason = f"Внутренняя ошибка ({type(e).__name__}): {clip(str(e), 150)}"
        _ev(log, "error", step=step, reason=reason, unexpected=True, kind=kind)
        _ev(log, "traceback", text=traceback.format_exc())
        return clone_report_fail(CloneError(reason, todo="Полный traceback — в логе Cardinal и в логе операции (меню «Логи»).",
                                      kind=kind))
    finally:
        if log is not None:
            log.finish(outcome, reason, new_id)
        if out is not None:
            out["outcome"], out["reason"], out["kind"], out["new_id"] = outcome, reason, kind, new_id
            out["title_ru"] = (log.title_ru if log is not None else "") or (plan.title_ru if plan is not None else "")
            out["price"] = plan.new_price if plan is not None else None
            out["cur"] = plan.cur if plan is not None else "₽"
        if not nested:
            cancel_reset(BATCH_LOCK)               # следующая операция не должна стартовать «уже отменённой»
# ───────────────────────── разбор логов ─────────────────────────
def _first(ev: list, name: str):
    return next((e for e in ev if e.get("event") == name), None)
def _last(ev: list, name: str):
    return next((e for e in reversed(ev) if e.get("event") == name), None)
def _all(ev: list, name: str) -> list:
    return [e for e in ev if e.get("event") == name]
def clone_log_page_nav(offset: int, total: int, per: int, prefix: str) -> list:
    """Строка навигации по страницам (аналог add_page_nav): ◀️  N/M  ▶️. callback: <prefix>:<offset>."""
    pages = max(1, (total + per - 1) // per)
    cur = offset // per + 1
    row = []
    if offset > 0:
        row.append(B("◀️", callback_data=f"{prefix}:{max(0, offset - per)}"))
    row.append(B(f"{cur}/{pages}", callback_data=f"{prefix}:{offset}"))
    if offset + per < total:
        row.append(B("▶️", callback_data=f"{prefix}:{offset + per}"))
    return row
def _clone_detail_body(file: str, back_offset: int, flt: str, sid: str):
    """Сводка по одной операции. → (текст, клавиатура)."""
    kb = K(row_width=1)
    ev = read_log_events(file)
    if ev is None:
        kb.add(B("⬅️ К списку", callback_data=f"sw:lg:{back_offset}:{flt}"),
               B("🏠 В главное меню", callback_data="sw:home"))
        return ("⚠️ <b>Лог не найден</b>\n\nФайл мог быть удалён ротацией (хранятся последние "
                f"{LOG_KEEP} файлов логов) или очисткой логов."), kb
    start = _first(ev, "start") or {}
    end = _last(ev, "end")
    lines = ["📋 <b>Лог клонирования</b>", ""]
    lines.append(f"Лот: <code>{esc(start.get('lot_id', '?'))}</code> · "
                 f"{fmt_ts(start.get('ts'), True)} · {'🧪 тест' if start.get('test_mode') else '🔴 боевой'}")
    ru = _last(ev, "ru_fields")
    if ru:
        lines.append(f"Название: {esc(clip(ru.get('title'), 100))}")
    if end:
        oc = end.get("outcome")
        line = f"Исход: {OUTCOME_EMOJI.get(oc, '❔')} {esc(OUTCOME_TITLE.get(oc, oc))}"
        if end.get("reason") and oc == "fail":
            line += f" — {esc(clip(end.get('reason'), 200))}"
        lines.append(line)
    else:
        lines.append("Исход: ⏳ не завершён (операция прервана или ещё идёт)")
    plan_ev = _last(ev, "plan")
    if plan_ev:
        lines.append(f"Раздел: {esc(clip(plan_ev.get('sub_name'), 70))} (node {esc(plan_ev.get('node_id'))})")
    pr = _last(ev, "price")
    if pr:
        lines.append(f"Цена: {esc(pr.get('orig'))} → {esc(pr.get('new'))} ({esc(pr.get('note'))})")
    for e in _all(ev, "en_resolved"):
        src = e.get("src")
        src_txt = {"orig": "оригинал", "override": "ручной текст", "dict+tr": "словарь",
                   "empty": "пусто"}.get(src, str(src))
        if src == "dict+tr" and e.get("tr_used"):
            src_txt += " + транслитерация"
        lines.append(f"EN {esc(e.get('what'))}: {esc(src_txt)}")
    fs = _last(ev, "fields_summary")
    if fs:
        filled, total = fs.get("filled", 0), fs.get("total", 0)
    else:
        fvs = _all(ev, "field_value")
        total, filled = len(fvs), sum(1 for e in fvs if str(e.get("value", "")).strip())
    if total:
        lines.append(f"Поля категории: заполнено {filled}, пусто {max(0, total - filled)} (всего {total})")
    sc = _last(ev, "secrets_count")
    if sc:
        lines.append(f"Secrets: {esc(sc.get('count'))} шт. (содержимое не логируется)")
    sv = _last(ev, "save")
    if sv:
        extra = f", новый лот {esc(sv.get('new_lot_id'))}" if sv.get("new_lot_id") else ""
        lines.append(f"Сохранение: {esc(sv.get('result'))}{extra}")
    err = _last(ev, "error")
    if err:
        lines.append("")
        lines.append(f"❌ Причина: {esc(clip(err.get('reason'), 300))}")
        if err.get("field"):
            lines.append(f"   Поле: {esc(clip(err.get('field'), 200))}")
        dets = [d for d in (err.get("details") or []) if isinstance(d, dict)]
        if dets:
            for d in dets[:4]:
                lines += _detail_lines(d)
            if len(dets) > 4:
                lines.append(f"   … и ещё полей: {len(dets) - 4} (полностью — в выгруженном логе)")
            if any(d.get("options") for d in dets):
                kb.add(B("📋 Все варианты", callback_data=f"sw:cl:opx:{sid}"))
        else:
            for pb in (err.get("problems") or [])[:6]:
                if isinstance(pb, list) and len(pb) == 2:
                    lines.append(f"   • {esc(clip(pb[1], 200))}")
        if err.get("todo"):
            lines.append(f"   Что делать: {esc(clip(err.get('todo'), 200))}")
    warns = _all(ev, "warning")
    if warns:
        lines.append("")
        lines.append("⚠️ <b>Предупреждения</b>")
        lines += [f"• {esc(clip(w.get('text'), 200))}" for w in warns[:8]]
    notes = _all(ev, "note")
    if notes:
        lines.append("")
        lines += [f"ℹ️ {esc(clip(n.get('text'), 160))}" for n in notes[:5]]
    tb = _last(ev, "traceback")
    if tb and tb.get("text"):
        text = str(tb["text"]).strip()
        if len(text) > 1500:
            text = "…" + text[-1500:]
        lines.append("")
        lines.append("🧾 <b>Traceback</b>")
        lines.append(f"<pre>{esc(text)}</pre>")
    lines += ["", "Полный лог — кнопка ниже (файл JSONL)."]
    kb.add(B("⬇️ Выгрузить этот лог", callback_data=f"sw:cl:lgx:s:{sid}"),
           B("⬅️ К списку", callback_data=f"sw:lg:{back_offset}:{flt}"),
           B("🏠 В главное меню", callback_data="sw:home"))
    return budget(lines), kb
# ───────────────────────── экраны «клонирование по продавцу» ─────────────────────────
def clone_sv_key(chat_id, user_id, seller_id) -> tuple:
    return (chat_id, user_id, seller_id)
def clone_sv_order(data: dict) -> list:
    """Порядок категорий на экране (стабильный: данные уже отсортированы по названию)."""
    return list(data.keys())
def clone_sv_selected(key: tuple) -> set:
    with SV_LOCK:
        return set(SV_SEL.get(key, ()))
def clone_sv_set(key: tuple, nodes) -> None:
    with SV_LOCK:
        SV_SEL[key] = set(nodes)
        while len(SV_SEL) > SV_SEL_MAX:
            SV_SEL.pop(next(iter(SV_SEL)), None)
def clone_sv_toggle(key: tuple, node_id: int) -> None:
    with SV_LOCK:
        cur = set(SV_SEL.get(key, ()))
        cur.symmetric_difference_update({node_id})
    clone_sv_set(key, cur)
def clone_sv_clear(key: tuple) -> None:
    with SV_LOCK:
        SV_SEL.pop(key, None)
def clone_sv_expired_screen():
    kb = K(row_width=1)
    kb.add(B("👥 Другой продавец", callback_data="sw:cl:sell"), B("🏠 В главное меню", callback_data="sw:home"))
    return ("⚠️ <b>Список лотов продавца недоступен</b>\n\nКеш пуст (перезапуск бота или давно не обновлялся). "
            "Пришлите ссылку на профиль продавца ещё раз."), kb
def clone_sv_screen(seller_id: int, chat_id, user_id, page: int = 0):
    """Экран выбора категорий продавца с чекбоксами. → (текст, клавиатура)."""
    ent = SELLER_LOTS_CACHE.get(seller_id)
    if not ent or not ent.get("data"):
        return clone_sv_expired_screen()
    data = ent["data"]
    order = clone_sv_order(data)
    key = clone_sv_key(chat_id, user_id, seller_id)
    sel = clone_sv_selected(key) & set(order)
    pages = max(1, (len(order) + SV_PAGE - 1) // SV_PAGE)
    try:
        page = int(page)
    except (TypeError, ValueError):
        page = 0
    page = max(0, min(page, pages - 1))
    chunk = order[page * SV_PAGE:(page + 1) * SV_PAGE]
    total_lots = sum(len(g["lots"]) for g in data.values())
    sel_lots = sum(len(data[n]["lots"]) for n in sel)
    who = f" {esc(ent['name'])}" if ent.get("name") else ""
    lines = [f"👥 <b>Лоты продавца{who}</b> (id <code>{seller_id}</code>)",
             f"Активных лотов: {total_lots} · категорий: {len(order)}", "",
             "Отметьте категории, которые нужно клонировать, и нажмите «Клонировать выбранные». "
             "Галочки — это только фильтр: пока вы не подтвердите запуск, ничего не клонируется.", "",
             f"Выбрано: {len(sel)} из {len(order)} категорий · {sel_lots} лотов"]
    if pages > 1:
        lines.append(f"Стр. {page + 1}/{pages} (выбор сохраняется между страницами)")
    kb = K(row_width=1)
    for nid in chunk:
        g = data[nid]
        mark = "✅" if nid in sel else "⬜"
        kb.add(B(f"{mark} {clip(g['name'], 38)} · {len(g['lots'])}", callback_data=f"sw:cl:svt:{seller_id}:{nid}:{page}"))
    if pages > 1:
        kb.row(*clone_log_page_nav(page * SV_PAGE, len(order), SV_PAGE, f"sw:cl:svl:{seller_id}"))
    kb.row(B("✅ Все лоты продавца", callback_data=f"sw:cl:sva:{seller_id}"),
           B("♻️ Снять выбор", callback_data=f"sw:cl:svr:{seller_id}"))
    kb.row(B(f"✅ Клонировать выбранные ({sel_lots})", callback_data=f"sw:cl:svx:{seller_id}"))
    kb.row(B("⬅️ Назад", callback_data="sw:cl:home"), B("🏠 В главное меню", callback_data="sw:home"))
    return budget(lines), kb
def clone_sv_confirm_screen(seller_id: int, chat_id, user_id):
    """Экран «📋 Что клонируем». → (текст, клавиатура)."""
    ent = SELLER_LOTS_CACHE.get(seller_id)
    if not ent or not ent.get("data"):
        return clone_sv_expired_screen()
    data = ent["data"]
    sel = clone_sv_selected(clone_sv_key(chat_id, user_id, seller_id)) & set(data)
    chosen = [n for n in clone_sv_order(data) if n in sel]
    total = sum(len(data[n]["lots"]) for n in chosen)
    test = clone_snapshot()["test_mode"]
    lines = ["📋 <b>Что клонируем</b>", f"Продавец: <code>{seller_id}</code>", ""]
    for nid in chosen[:40]:
        lines.append(f"• {esc(clip(data[nid]['name'], 60))} · {len(data[nid]['lots'])}")
    if len(chosen) > 40:
        lines.append(f"… и ещё категорий: {len(chosen) - 40}")
    lines += ["", f"<b>Итого лотов: {total}</b> (категорий: {len(chosen)})",
              f"Режим: {'🧪 тест (лоты не создаются)' if test else '🔴 боевой (лоты будут созданы)'}", ""]
    if total > SV_LARGE:
        mins = max(1, int(total * REQ_PER_LOT * sum(REQ_GAP) / 2 / 60 + 0.5))
        lines.append(f"⚠️ Это долго — по ~{total * REQ_PER_LOT} запросов к FunPay (примерно {mins} мин). Запускать?")
    else:
        lines.append("Запускать?")
    kb = K(row_width=2)
    kb.row(B("✅ Запустить", callback_data=f"sw:cl:svy:{seller_id}"), B("❌ Отмена", callback_data=f"sw:cl:sv:{seller_id}:0"))
    return budget(lines), kb
def send_doc(bot, chat_id, path: str, caption: str) -> bool:
    """Отправляет файл документом (файл открывается заново на каждую попытку). → успех."""
    try:
        if os.path.getsize(path) > TG_FILE_MAX:
            return False
    except OSError:
        return False
    def _send():
        with open(path, "rb") as f:
            return bot.send_document(chat_id, f, caption=caption)
    return tg_call(_send) is not None
def _clean_export():
    try:
        for n in os.listdir(EXPORT_DIR):
            try:
                os.remove(os.path.join(EXPORT_DIR, n))
            except OSError:
                pass
    except FileNotFoundError:
        pass
def export_single(bot, chat_id, fn: str):
    path = log_path(fn)
    if not path or not os.path.isfile(path):
        return tg_call(bot.send_message, chat_id,
                       "⚠️ Файл лога не найден: он мог быть удалён ротацией "
                       f"(хранятся последние {LOG_KEEP} файлов логов) или очисткой логов.")
    if not send_doc(bot, chat_id, path, f"Лог клонирования: {fn}"):
        tg_call(bot.send_message, chat_id, "❌ Не удалось отправить файл лога (подробности в логе Cardinal).")
def export_batch(bot, chat_id, fn: str | None = None):
    """Все логи одной пачки одним файлом: лог пачки + (после разделителя) лог каждого лота. fn=None → последняя пачка."""
    if not EXPORT_LOCK.acquire(blocking=False):
        return tg_call(bot.send_message, chat_id, "⏳ Уже готовлю выгрузку — подождите немного.")
    try:
        if not fn:
            for r in reversed(read_index()):
                p = batch_path(r.get("file"))
                if r.get("kind") == "batch" and p and os.path.isfile(p):
                    fn = r["file"]
                    break
        path = batch_path(fn)
        if not path or not os.path.isfile(path):
            return tg_call(bot.send_message, chat_id,
                           "⚠️ Лог пачки не найден: он мог быть удалён ротацией "
                           f"(хранятся последние {LOG_KEEP} файлов логов) или очисткой логов.")
        with open(path, encoding="utf-8") as f:
            head = f.read()
        lot_events = []
        for line in head.splitlines():
            try:
                e = json.loads(line)
            except ValueError:
                continue
            if isinstance(e, dict) and e.get("event") == "lot":
                lot_events.append(e)
        os.makedirs(EXPORT_DIR, exist_ok=True)
        _clean_export()
        out_path = os.path.join(EXPORT_DIR, f"sellerwatch_{fn}")
        missing = 0
        with open(out_path, "w", encoding="utf-8") as out:
            out.write(head if (not head or head.endswith("\n")) else head + "\n")
            for e in lot_events:
                src = log_path(e.get("log_file"))
                marker = {"event": "file", "file": e.get("log_file"), "lot_id": e.get("lot_id"),
                          "outcome": e.get("outcome")}
                if not src or not os.path.isfile(src):
                    marker["missing"] = True
                    missing += 1
                    out.write(json.dumps(marker, ensure_ascii=False) + "\n")
                    continue
                with open(src, encoding="utf-8") as f:
                    data = f.read()
                out.write(json.dumps(marker, ensure_ascii=False) + "\n")
                out.write(data if (not data or data.endswith("\n")) else data + "\n")
        caption = f"Логи пачки: {fn} (лотов: {len(lot_events)})"
        if missing:
            caption += f"\nЛогов лотов, удалённых ротацией: {missing}"
        if not send_doc(bot, chat_id, out_path, caption):
            tg_call(bot.send_message, chat_id, "❌ Не удалось отправить файл (слишком большой или ошибка Telegram).")
    except Exception:
        clog_exc("Clone: выгрузка логов пачки не удалась")
        tg_call(bot.send_message, chat_id, "❌ Не удалось подготовить файл — подробности в логе Cardinal.")
    finally:
        _clean_export()
        EXPORT_LOCK.release()
def cancel_kb() -> K:
    """Кнопка «⏹ Отменить» — только в стартовом сообщении одиночного клонирования и в сообщении-прогрессе пачки."""
    return K().row(B("⏹ Отменить", callback_data="sw:cl:cancel"))
def msg_id_of(r):
    if r is None:
        return None
    return getattr(r, "message_id", None) or getattr(r, "id", None)
class BatchProgress:
    """Одно сообщение пачки: старт → редактируемый прогресс → итоговый отчёт (тот же message_id).
    Прогресс редактируется не чаще PROGRESS_EDIT_MIN; итог при неудачном edit уходит новым сообщением."""
    def __init__(self, bot, chat_id: int):
        self.bot, self.chat_id = bot, chat_id
        self.msg_id = None
        self.last_at = 0.0
        self.last_text = ""
    def send(self, text: str, kb) -> None:
        r = tg_call(self.bot.send_message, self.chat_id, text, parse_mode="HTML", disable_web_page_preview=True,
                    reply_markup=kb)
        self.msg_id = msg_id_of(r)
        self.last_at, self.last_text = time.time(), text
    def _edit(self, text: str, kb) -> bool:
        if self.msg_id is None:
            return False
        for attempt in (1, 2):
            try:
                self.bot.edit_message_text(text, self.chat_id, self.msg_id, parse_mode="HTML",
                                           disable_web_page_preview=True, reply_markup=kb)
                return True
            except ApiTelegramException as e:
                if "message is not modified" in str(e):
                    return True
                retry = 0
                try:
                    retry = int(e.result_json.get("parameters", {}).get("retry_after", 0))
                except Exception:
                    pass
                if e.error_code == 429 and attempt == 1:
                    STOP.wait(min(retry + 1, 30))
                    continue
                logger.debug("Clone: Telegram: не удалось отредактировать прогресс: %s", e)
                return False
            except Exception:
                logger.debug("Clone: ошибка Telegram при редактировании прогресса", exc_info=True)
                return False
        return False
    def update(self, text: str, kb) -> None:
        """Промежуточный прогресс: молча пропускается, если слишком часто или текст не изменился."""
        if self.msg_id is None or text == self.last_text:
            return
        if time.time() - self.last_at < PROGRESS_EDIT_MIN:
            return
        self.last_at = time.time()
        if self._edit(text, kb):
            self.last_text = text
    def finish(self, text: str, kb) -> None:
        """Итоговый отчёт в то же сообщение; если не вышло (удалено и т.п.) — новым сообщением."""
        if self._edit(text, kb):
            self.last_text = text
            return
        tg_call(self.bot.send_message, self.chat_id, text, parse_mode="HTML", disable_web_page_preview=True,
                reply_markup=kb)
def clone_worker(crd, bot, chat_id: int, url: str, start_msg_id=None):
    out: dict = {}
    try:
        text = run_clone(crd, url, out)
    finally:
        with CANCEL_LOCK:                              # атомарно: сбросить отмену и освободить CLONE_LOCK
            if not BATCH_LOCK.locked():
                CANCEL_EVENT.clear()
            CLONE_LOCK.release()
    if start_msg_id:                                   # снимаем кнопку «⏹ Отменить» со стартового сообщения (чтобы старая кнопка
        tg_call(bot.edit_message_reply_markup, chat_id, start_msg_id, reply_markup=None)    # не отменила чужую операцию)
    kb = None
    fn = out.get("log_file")
    if fn:
        data = f"sw:cl:lg:{log_sid(fn)}:r"                  # «r» — открыть лог новым сообщением, не заменяя отчёт
        if len(data.encode()) <= 64:
            kb = K(row_width=1).add(B("📋 Лог операции", callback_data=data))
        opx = f"sw:cl:opx:{log_sid(fn)}"
        if out.get("opts_more") and kb is not None and len(opx.encode()) <= 64:
            kb.add(B("📋 Все варианты", callback_data=opx))
    tg_call(bot.send_message, chat_id, text, parse_mode="HTML", disable_web_page_preview=True, reply_markup=kb)
def start_clone(crd, bot, chat_id: int, url: str):
    if not CLONE_LOCK.acquire(blocking=False):
        return tg_call(bot.send_message, chat_id, "⏳ Уже клонирую другой лот — пришли ссылку чуть позже.")
    st = clone_snapshot()
    r = tg_call(bot.send_message, chat_id, "⏳ Принял ссылку, " + ("запускаю тест (лот создан не будет)…" if st["test_mode"]
                                                                  else "клонирую лот…"), reply_markup=cancel_kb())
    try:
        threading.Thread(target=clone_worker, args=(crd, bot, chat_id, url, msg_id_of(r)), daemon=True,
                         name="SellerWatch-clone").start()
    except Exception:
        CLONE_LOCK.release()
        raise
# ───────────────────────── пачка: клонирование по продавцу ─────────────────────────
def lot_url(lot_id) -> str:
    return f"{BASE_URL}lots/offer?id={lot_id}"
def home_only_kb() -> K:
    return K().row(B("🏠 В главное меню", callback_data="sw:home"))
# pending_batch.json: {"<batch_file>": {"seller_id": int, "at": ts, "test_mode": bool, "total": int, "done": int,
#                                        "lots": [[lot_id, title, node_id], ...],
#                                        "stop_reason": "rate_limit" | "busy" | "error" | "user_cancel"}}   — только НЕобработанные лоты
# stop_reason — для диагностики; старые записи без него читаются как "unknown" и продолжаются как обычно.
# При отмене пользователем (stop_kind="cancelled") запись НЕ создаётся (и удаляется, если была).
def pending_load() -> dict:
    with PENDING_LOCK:
        try:
            with open(PENDING_PATH, encoding="utf-8") as f:
                raw = json.load(f)
            return raw if isinstance(raw, dict) else {}
        except FileNotFoundError:
            return {}
        except Exception:
            clog_exc("Clone: не прочитал pending_batch.json")
            return {}
def pending_write(d: dict) -> bool:
    with PENDING_LOCK:
        try:
            os.makedirs(DIR, exist_ok=True)
            tmp = PENDING_PATH + ".tmp"
            with open(tmp, "w", encoding="utf-8") as f:
                json.dump(d, f, ensure_ascii=False, indent=1)
            os.replace(tmp, PENDING_PATH)
            return True
        except Exception:
            clog_exc("Clone: не удалось записать pending_batch.json")
            return False
def pending_put(key: str, entry: dict) -> bool:
    with PENDING_LOCK:
        d = pending_load()
        d[key] = entry
        if len(d) > PENDING_KEEP:
            for k in sorted(d, key=lambda x: to_float((d[x] or {}).get("at"), 0))[:len(d) - PENDING_KEEP]:
                d.pop(k, None)
        return pending_write(d)
def pending_get(key: str):
    """Валидная запись о прерванной пачке или None."""
    e = pending_load().get(key)
    if not isinstance(e, dict):
        return None
    try:
        lots = [[int(a), str(b), int(c)] for a, b, c in e.get("lots", [])]
        if not lots:
            return None
        return {"seller_id": int(e["seller_id"]), "at": e.get("at"), "test_mode": bool(e.get("test_mode", True)),
                "total": int(e.get("total", len(lots))), "done": int(e.get("done", 0)), "lots": lots,
                "stop_reason": str(e.get("stop_reason") or "unknown")}
    except (TypeError, ValueError, KeyError):
        return None
def pending_pop(key: str) -> None:
    with PENDING_LOCK:
        d = pending_load()
        if key in d:
            d.pop(key, None)
            pending_write(d)
def build_items(data: dict, nodes) -> list:
    """Очередь пачки: [(lot_id, title, node_id)] — по выбранным категориям в порядке экрана, без повторов."""
    items, seen = [], set()
    wanted = set(nodes)
    for nid in clone_sv_order(data):
        if nid not in wanted:
            continue
        for lot in data[nid]["lots"]:
            lid = int(lot.id)
            if lid in seen:
                continue
            seen.add(lid)
            items.append((lid, clip(getattr(lot, "description", "") or "", 100), nid))
    return items
def clone_report_batch(seller_id, total: int, counts: dict, fails: list, done: int, stop_kind: str, stop_reason: str,
                 remaining: int, test: bool, pending_ok: bool) -> str:
    lines = ["📊 <b>Итог клонирования</b>",
             f"Продавец: <code>{seller_id}</code> · {'🧪 тест' if test else '🔴 боевой'}", ""]
    ok_line = f"✅ Создано: {counts['ok']}"
    if counts["test"]:
        ok_line += f" (тест-режим: {counts['test']} — в FunPay не создавались)"
    lines.append(ok_line)
    lines.append(f"⏭ Пропущено (уже есть): {counts['skipped']}")
    lines.append(f"❌ Ошибок: {counts['failed']}")
    if stop_kind == "rate":
        lines.append(f"⏸ Остановлено по просьбе FunPay на {done}/{total}")
        lines.append("   FunPay просит подождать — я не стал его нагружать. Подождите несколько минут и нажмите «Продолжить».")
    elif stop_kind == "cancelled":
        lines.append(f"⏹ Отменено пользователем: на {done} из {total}")
        lines.append(f"⏹ Отменено. Создано до отмены: {counts['ok']}. Не начато: {remaining}")
        lines.append("   Уже созданные лоты не откатываются. Лот, который в момент отмены уже сохранялся, доведён до конца; "
                     "начатый, но ещё не сохранённый — не создавался.")
    elif stop_kind:
        why = {"busy": "слишком долго шло одиночное клонирование",
               "profile": "не удалось загрузить профиль продавца",
               "shutdown": "плагин выгружается",
               "error": "внутренняя ошибка пачки (см. лог Cardinal)"}.get(stop_kind, stop_kind)
        lines.append(f"⏸ Остановлено на {done}/{total}: {why}")
    if stop_kind and stop_reason and stop_kind != "cancelled":
        lines.append(f"   Причина: {esc(clip(stop_reason, 200))}")
    if remaining and stop_kind != "cancelled":
        lines.append(f"   Не обработано: {remaining} из {total}" +
                     ("" if pending_ok else " (⚠️ остаток сохранить не удалось — «Продолжить» недоступно)"))
    if fails:
        lines += ["", "<b>Ошибки:</b>"]
        for idx, title, reason in fails[:15]:
            lines.append(f"• {idx}/{total} · {esc(clip(title or '—', 50))} — {esc(clip(reason, 110))}")
        if len(fails) > 15:
            lines.append(f"… и ещё ошибок: {len(fails) - 15} (см. лог пачки)")
    lines += ["", "Посмотреть детали:"]
    return budget(lines)
def batch_progress_text(done: int, total: int, cur_title: str, counts: dict, test: bool, cancelling: bool) -> str:
    lines = [f"🔄 {done}/{total} · текущий: {esc(clip(cur_title or '—', 60))} · "
             f"✅ {counts['ok']} / ⏭ {counts['skipped']} / ❌ {counts['failed']}",
             "Режим: " + ("🧪 тест" if test else "🔴 боевой")]
    if cancelling:
        lines.append("⏹ Отмена запрошена, завершаю текущий шаг…")
    return budget(lines)
def process_seller_batch(crd, bot, chat_id: int, seller_id: int, items: list, st: dict, resumed_from: str | None = None):
    """Последовательно клонирует items [(lot_id, title, node_id)]. Каждый лот — через run_clone (свой CloneLog),
    CLONE_LOCK берётся на один лот и отпускается между лотами. Профиль продавца — один раз; мои лоты раздела — один раз на раздел.
    Прогресс — одно сообщение (BatchProgress): старт с «⏹ Отменить» → редактирование → итоговый отчёт.
    Отмена (CANCEL_EVENT) проверяется перед профилем, перед каждым лотом и внутри run_clone перед do_save."""
    total = len(items)
    test = bool(st["test_mode"])
    blog = BatchLog(seller_id, total, test, resumed_from)
    counts = {"ok": 0, "test": 0, "skipped": 0, "failed": 0}
    fails: list = []
    stop_kind, stop_reason = "", ""
    done = 0
    pending_ok = True
    progress = BatchProgress(bot, chat_id)
    try:
        cats = len({n for _, _, n in items})
        progress.send(f"🚀 Запустил клонирование: {total} лотов ({'🧪 тест' if test else '🔴 боевой'}), категорий {cats}."
                      + (" Это продолжение прерванной пачки." if resumed_from else "")
                      + "\nНажмите «⏹ Отменить», если нужно остановиться.", cancel_kb())
        if resumed_from:
            pending_pop(resumed_from)
        prof = None
        if CANCEL_EVENT.is_set():
            stop_kind, stop_reason = "cancelled", "user_cancel"
            blog.event("cancel", reason="user_cancel", at_step="before_batch")
        else:
            try:
                prof = get_seller_entry(crd, seller_id).get("profile")
            except CloneError as e:
                stop_kind, stop_reason = ("rate" if e.kind == "rate" else "profile"), e.reason
                blog.event("error", step="seller_profile", reason=e.reason, kind=e.kind)
            except Exception as e:
                clog_exc("Clone: профиль продавца для пачки не загрузился")
                stop_kind, stop_reason = "profile", f"{type(e).__name__}: {clip(str(e), 150)}"
                blog.event("error", step="seller_profile", reason=stop_reason)
        my_cache: dict = {}
        if not stop_kind:
            try:
                for idx, (lot_id, title, node_id) in enumerate(items, 1):
                    # проверка отмены — перед каждой итерацией (она же — «после run_clone перед следующей итерацией»)
                    if CANCEL_EVENT.is_set():
                        stop_kind, stop_reason = "cancelled", "user_cancel"
                        blog.event("cancel", reason="user_cancel", at_step="before_batch" if idx == 1 else "between_lots",
                                   i=idx, total=total)
                        break
                    if STOP.is_set():
                        stop_kind, stop_reason = "shutdown", "плагин выгружается"
                        break
                    got, deadline = False, time.time() + CLONE_WAIT
                    while not got:                           # ждём CLONE_LOCK короткими шагами, чтобы отмена не ждала 180 с
                        got = CLONE_LOCK.acquire(timeout=1.0)
                        if got or CANCEL_EVENT.is_set() or time.time() >= deadline:
                            break
                    if not got:
                        if CANCEL_EVENT.is_set():
                            stop_kind, stop_reason = "cancelled", "user_cancel"
                            blog.event("cancel", reason="user_cancel", at_step="between_lots", i=idx, total=total)
                        else:
                            stop_kind, stop_reason = "busy", f"CLONE_LOCK занят более {CLONE_WAIT} с"
                        break
                    out: dict = {"batch_file": blog.file, "in_batch": True}
                    try:
                        run_clone(crd, lot_url(lot_id), out, seller_profile=prof, my_lots_cache=my_cache, st=st)
                    finally:
                        CLONE_LOCK.release()
                    outcome = out.get("outcome", "fail")
                    kind = out.get("kind", "")
                    shown = out.get("title_ru") or title
                    reason = out.get("reason", "")
                    common = dict(i=idx, total=total, lot_id=lot_id, node_id=node_id, title_ru=shown,
                                  log_file=out.get("log_file"))
                    if outcome == "cancelled":                # лот не сохранялся: не считаем его обработанным
                        blog.event("lot", outcome="cancelled", reason="user_cancel", **common)
                        blog.event("cancel", reason="user_cancel", at_step=out.get("cancel_step") or "between_lots",
                                   i=idx, total=total)
                        stop_kind, stop_reason = "cancelled", "user_cancel"
                        break
                    if outcome == "fail" and kind == "rate":
                        blog.event("lot", outcome="stopped", reason=reason, **common)
                        stop_kind, stop_reason = "rate", reason
                        break
                    done = idx
                    if outcome in ("success", "test"):
                        counts["ok"] += 1
                        price = out.get("price")
                        if outcome == "test":
                            counts["test"] += 1
                        blog.event("lot", outcome="created" if outcome == "success" else "test",
                                   new_lot_id=out.get("new_id"), price=price, **common)
                    elif kind == "duplicate":
                        counts["skipped"] += 1
                        blog.event("lot", outcome="skipped", reason=reason, **common)
                    else:
                        counts["failed"] += 1
                        fails.append((idx, shown, reason))
                        blog.event("lot", outcome="failed", reason=reason, **common)
                    if idx < total:                           # одно сообщение редактируем, а не шлём новое на каждый лот
                        progress.update(batch_progress_text(done, total, items[idx][1], counts, test,
                                                            CANCEL_EVENT.is_set()), cancel_kb())
            except Exception as e:
                clog_exc("Clone: пачка прервана внутренней ошибкой", source="batch", level="error", uid=seller_id, step="batch_loop")
                stop_kind, stop_reason = "error", f"{type(e).__name__}: {clip(str(e), 150)}"
                blog.event("error", step="batch_loop", reason=stop_reason)
        remaining_items = items[done:] if stop_kind else []
        if stop_kind == "cancelled":
            pending_pop(blog.key)                             # осознанная отмена — продолжать нечего, запись не пишем
        elif remaining_items:
            pending_ok = pending_put(blog.key, {"seller_id": seller_id, "at": round(time.time(), 3), "test_mode": test,
                                                "total": total, "done": done,
                                                "lots": [[a, b, c] for a, b, c in remaining_items],
                                                "stop_reason": {"rate": "rate_limit", "busy": "busy"}.get(stop_kind, "error")})
        text = clone_report_batch(seller_id, total, counts, fails, done, stop_kind, stop_reason, len(remaining_items), test,
                            pending_ok)
        kb = K(row_width=1)
        if remaining_items and pending_ok and stop_kind != "cancelled":
            kb.add(B("🔁 Продолжить", callback_data=f"sw:cl:bch:{sid_of(blog.key)}"))
        if blog.file:
            kb.add(B("📋 Открыть логи операций", callback_data=f"sw:cl:lgx:b:{log_sid(blog.file)}"))
        kb.add(B("🏠 В главное меню", callback_data="sw:home"))
        blog.finish(counts, len(remaining_items), stop_kind, stop_reason)
        progress.finish(text, kb)
    finally:
        blog.finish(counts, max(0, total - done), stop_kind, stop_reason)          # no-op, если уже закрыт
        cancel_reset(CLONE_LOCK)
def batch_worker(crd, bot, chat_id: int, seller_id: int, nodes, pending, pending_key):
    """Поток пачки. BATCH_LOCK взят в start_batch и отпускается здесь."""
    try:
        st = clone_snapshot()
        if pending is not None:
            items = [(a, b, c) for a, b, c in pending["lots"]]
            st["test_mode"] = bool(pending.get("test_mode", True) or st["test_mode"])    # из тестового в боевой — не переключаем
        else:
            try:
                data = fetch_seller_lots(crd, seller_id)        # кеш ≤5 мин; устарел — один запрос профиля
            except CloneError as e:
                return tg_call(bot.send_message, chat_id, clone_report_fail(e), parse_mode="HTML", reply_markup=home_only_kb())
            items = build_items(data, nodes or [])
        if not items:
            return tg_call(bot.send_message, chat_id, "⚠️ В выбранных категориях не осталось активных лотов.",
                           reply_markup=home_only_kb())
        process_seller_batch(crd, bot, chat_id, seller_id, items, st, pending_key if pending is not None else None)
    except Exception:
        clog_exc("Clone: пачка упала", source="batch", level="error", uid=seller_id, step="batch_worker")
        tg_call(bot.send_message, chat_id, "❌ Пачка прервана из-за внутренней ошибки — подробности в логе Cardinal.",
                reply_markup=home_only_kb())
    finally:
        with CANCEL_LOCK:                                       # атомарно: сбросить отмену и освободить BATCH_LOCK
            if not CLONE_LOCK.locked():
                CANCEL_EVENT.clear()
            BATCH_LOCK.release()
def start_batch(crd, bot, chat_id: int, seller_id: int, nodes=None, pending=None, pending_key=None) -> bool:
    """Запускает пачку в daemon-потоке. False — другая пачка уже идёт."""
    if not BATCH_LOCK.acquire(blocking=False):
        return False
    try:
        threading.Thread(target=batch_worker, args=(crd, bot, chat_id, seller_id, nodes, pending, pending_key),
                         daemon=True, name="SellerWatch-batch").start()
    except Exception:
        BATCH_LOCK.release()
        raise
    return True
def seller_view_worker(crd, bot, chat_id: int, user_id: int, seller_id: int):
    try:
        data = fetch_seller_lots(crd, seller_id)
    except CloneError as e:
        return tg_call(bot.send_message, chat_id, clone_report_fail(e), parse_mode="HTML", reply_markup=home_only_kb())
    except Exception:
        clog_exc("Clone: не удалось получить лоты продавца %s", seller_id)
        return tg_call(bot.send_message, chat_id, "❌ Не удалось получить лоты продавца — подробности в логе Cardinal.",
                       reply_markup=home_only_kb())
    if not data:
        return tg_call(bot.send_message, chat_id,
                       f"⚠️ У продавца <code>{seller_id}</code> нет активных лотов в обычных разделах "
                       "(лоты раздела «валюта» не клонируются).", parse_mode="HTML", reply_markup=home_only_kb())
    text, kb = clone_sv_screen(seller_id, chat_id, user_id, 0)
    tg_call(bot.send_message, chat_id, text, parse_mode="HTML", reply_markup=kb)
def start_seller_view(crd, bot, chat_id: int, user_id: int, seller_id: int):
    tg_call(bot.send_message, chat_id, "⏳ Смотрю лоты продавца…")
    try:
        threading.Thread(target=seller_view_worker, args=(crd, bot, chat_id, user_id, seller_id), daemon=True,
                         name="SellerWatch-seller").start()
    except Exception:
        clog_exc("Clone: не удалось запустить поток просмотра продавца")
        tg_call(bot.send_message, chat_id, "❌ Не удалось запустить просмотр лотов продавца.")
# ───────────────────────── меню: главное и разделы ─────────────────────────
CLONE_HELP = ("❓ <b>Как пользоваться</b>\n\n"
        "1️⃣ Пришлите ссылку на лот. Плагин прочитает лот, форму создания в вашем разделе и соберёт все поля.\n"
        "2️⃣ EN-текст: берётся из оригинала; если его нет или там кириллица — ваш ручной текст; иначе словарь + транслитерация. "
        "Кириллица в EN-полях физически не пропускается.\n"
        "3️⃣ В тест-режиме лот не создаётся — приходит отчёт со всеми полями.\n"
        "4️⃣ Если обязательное поле пусто в оригинале — лот не создаётся; в отчёте: название поля, его варианты (кнопка «📋 Все варианты»), "
        "что было в оригинале и почему не сопоставилось. Исправить можно дефолтами или включить «🔧 Дозаполнение» в «🧩 Поля лота».\n"
        "5️⃣ Настройки сгруппированы по разделам главного меню: у каждого раздела есть пояснения к кнопкам.\n"
        "6️⃣ Каждая операция пишет подробный лог (раздел «📋 Логи клонирований»): его можно открыть и выгрузить файлом. "
        "Пароли, secrets и токены в лог не попадают.\n"
        f"7️⃣ Настройки клонирования лежат в <code>{esc(STATE_PATH)}</code> (раздел clone). Перенос между ботами — «💾 Экспорт/Импорт настроек».\n"
        "8️⃣ Ссылка на профиль продавца (<code>https://funpay.com/users/123456/</code>) — плагин покажет его активные лоты "
        "по категориям; отметьте нужные, подтвердите, и лоты будут клонироваться по очереди. Если FunPay попросит подождать, "
        "пачка остановится, а кнопка «Продолжить» доделает остаток.\n"
        "9️⃣ Пока идёт клонирование, в сообщении «Принял ссылку» (или в сообщении-прогрессе пачки) есть кнопка «⏹ Отменить»: "
        "новые лоты создаваться не будут, уже созданные не откатываются. После ручной отмены «Продолжить» не предлагается.\n"
        "🔟 Авто-клонирование (меню «🧬 Клонирование»): каждый новый лот отслеживаемого продавца создаётся у вас автоматически, "
        "но только когда тест-режим выключен. В тест-режиме ничего не создаётся.")
def tm_label(c: dict) -> str:
    return "🧪 Тест-режим: ВКЛ" if c["test_mode"] else "🔴 Тест-режим: ВЫКЛ"


def clone_section_text(section: str) -> str:
    """Текст экрана раздела: что тут настраивается + подпись к каждой кнопке."""
    if section == "help":
        return CLONE_HELP
    c = clone_snapshot()
    n_sec = len([x for x in c["secrets_template"].split("\n") if x.strip()])
    if section == "clone":
        mode = "🧪 ТЕСТ (лоты не создаются)" if c["test_mode"] else "🔴 БОЕВОЙ (лоты создаются)"
        return ("🔗 <b>Клонирование</b>\n"
                "Здесь вы запускаете копирование чужого лота на свой аккаунт: даёте ссылку — плагин читает лот и готовит такой же у вас.\n\n"
                f"Режим сейчас: {mode}\n\n"
                "<i>🔗 Клонировать лот по ссылке</i> — бот попросит ссылку вида "
                "<code>https://funpay.com/lots/offer?id=83609577</code> (её можно и просто прислать в чат).\n"
                "<i>👥 Клонировать по продавцу</i> — пришлите ссылку на профиль "
                "<code>https://funpay.com/users/123456/</code>: плагин покажет активные лоты продавца по категориям, "
                "вы отметите нужные и подтвердите запуск. Лоты клонируются по очереди, по каждому приходит строка с результатом.\n"
                "<i>🧪 Тест-режим</i> — главный предохранитель: плагин всё читает и проверяет, показывает отчёт, "
                "но лот НЕ создаёт. Выключайте, только когда отчёты вас устраивают.")
    if section == "price":
        return ("💰 <b>Цена и количество</b>\n"
                "Здесь задаётся, по какой цене будет создан ваш лот и сколько штук в нём будет.\n\n"
                f"Сейчас: режим — {PRICE_MODE_TITLE[c['price_mode']]}; процент {c['price_percent']:+g}%; "
                f"фикс. наценка {c['price_fixed']:+g}; количество по умолчанию {c['default_amount']}\n\n"
                "<i>Режим цены</i> — как считать вашу цену от цены оригинала: «та же», «наценка %» "
                "(умножаем на процент) или «наценка +сумма» (прибавляем фиксированную сумму).\n"
                "<i>Процент</i> — на сколько % менять цену в режиме «наценка %». 10 = +10%, -5 = скидка 5%.\n"
                "<i>Фикс. наценка</i> — сумма, которую прибавляем в режиме «наценка +сумма» (в валюте аккаунта).\n"
                "<i>Количество по умолчанию</i> — сколько штук выставить, если у оригинала нет автовыдачи.")
    if section == "auto":
        return ("🤖 <b>Автовыдача</b>\n"
                "<b>Автовыдача</b> — если у оригинала включена, ваш лот тоже будет с автовыдачей. "
                "Товары берутся из <b>шаблона secrets</b> (одна строка = один товар). "
                "Если у оригинала автовыдачи нет, количество лота берётся из настройки «Количество по умолчанию».\n\n"
                f"Сейчас: {AD_TITLE[c['auto_delivery_mode']]} · secrets: {n_sec} строк\n\n"
                "<i>Режим автовыдачи</i> — «как в оригинале», «всегда включена» (нужен непустой шаблон secrets) "
                "или «всегда выключена».\n"
                "<i>Шаблон secrets</i> — то, что FunPay будет выдавать покупателям: каждая строка — одна выдача. "
                "Количество лота равно числу строк. Содержимое в логи не попадает.")
    if section == "en":
        return ("🌐 <b>Английский текст</b>\n"
                "<b>EN-режим</b> — как получать английское название и описание (FunPay требует оба языка). "
                "auto — сначала берём из оригинала, если там нет — ваш ручной текст, если и его нет — "
                "словарь + транслитерация (кириллица в EN не попадёт). "
                "strict_original — только оригинал или ваш ручной текст, без автоперевода.\n\n"
                f"Сейчас: {EN_TITLE[c['en_mode']]} · словарь: {len(c['en_dictionary'])} · "
                f"ручное название: {'есть' if c['en_title_override'] else 'нет'} · "
                f"ручное описание: {'есть' if c['en_desc_override'] else 'нет'}\n\n"
                "<i>EN-режим</i> — переключает между «auto» и «strict_original» (см. выше).\n"
                "<i>Ручное EN-название</i> — ваш английский заголовок на случай, когда у оригинала нет чистого EN. "
                "Только латиница.\n"
                "<i>Ручное EN-описание</i> — то же для описания лота.\n"
                "<i>Свой словарь RU→EN</i> — ваши пары «слово по-русски → English» в формате JSON, "
                "они дополняют встроенный словарь при автопереводе.")
    if section == "fields":
        return ("🧩 <b>Поля лота</b>\n"
                '<b>Дефолты полей</b> — значения, которые плагин подставит, если в оригинальном лоте поле пустое. '
                'Нужно, чтобы FunPay принял лот (например, платформа, уровень). '
                'Формат: JSON {"имя_поля": "значение"}.\n\n'
                f"Сейчас: дефолтов — {len(c['defaults'])} · пропуск дублей: {'да' if c['skip_duplicates'] else 'нет'} · "
                f"дозаполнение: {AUTOFILL_TITLE[c['auto_fill_required']]}\n\n"
                "<i>Дефолты полей (JSON)</i> — пример: <code>{\"fields[platform]\": \"PC\"}</code>. "
                "Точное имя поля плагин подскажет в отчёте, если обязательное поле окажется пустым.\n\n"
                "<b>🔧 Дозаполнение обязательных полей</b> — что делать, если обязательное поле в оригинале пустое "
                "или плагин не смог найти для него подходящий вариант в форме FunPay. Переключатель по кругу:\n"
                "• <i>выкл</i> (по умолчанию, безопасно) — лот не создаётся; в отчёте будет список таких полей, их варианты и причина.\n"
                "• <i>первая опция</i> — для списков/выбора подставляется первый непустой вариант, для текстовых полей — значение "
                "из дефолтов, иначе поле остаётся пустым. ⚠️ Первый вариант может оказаться неверным (например, «Европа» вместо «Россия») — "
                "лучше задайте дефолт.\n"
                "• <i>только из defaults</i> — подставляются только ваши дефолты, причём можно задавать их не только по имени поля, "
                "но и по названию: <code>{\"Платформа\": \"PC\"}</code>. Ничего не угадывается.\n"
                "Всё, что подставлено не из оригинала, показывается в отчёте в блоке «🔧 Дозаполнено».\n\n"
                "<b>Пропускать дубли</b> — если у вас уже есть активный лот с точно таким же русским названием "
                "в этом разделе, новый создан не будет. Отключите, если хотите дублировать один и тот же товар несколько раз.")
    return clone_menu_text()
def clone_section_kb(section: str) -> K:
    kb = K(row_width=1)
    c = clone_snapshot()
    if section == "clone":
        kb.add(B("🔗 Клонировать лот по ссылке", callback_data="sw:cl:go:clone"),
               B("👥 Клонировать по продавцу", callback_data="sw:cl:sell"),
               B(tm_label(c), callback_data="sw:cl:tm:clone"))
    elif section == "price":
        kb.add(B(f"💰 Режим цены: {PRICE_MODE_TITLE[c['price_mode']]}", callback_data="sw:cl:cy:price_mode:price"),
               B(f"➗ Процент: {c['price_percent']:+g}%", callback_data="sw:cl:nm:price_percent:price"),
               B(f"➕ Фикс. наценка: {c['price_fixed']:+g}", callback_data="sw:cl:nm:price_fixed:price"),
               B(f"📦 Количество по умолчанию: {c['default_amount']}", callback_data="sw:cl:nm:default_amount:price"))
    elif section == "auto":
        kb.add(B(f"🤖 Автовыдача: {AD_TITLE[c['auto_delivery_mode']]}", callback_data="sw:cl:cy:auto_delivery_mode:auto"),
               B("🔑 Шаблон secrets", callback_data="sw:cl:tx:secrets_template:auto"))
    elif section == "en":
        kb.add(B(f"🌐 EN-режим: {EN_TITLE[c['en_mode']]}", callback_data="sw:cl:cy:en_mode:en"),
               B("✍️ Ручное EN-название", callback_data="sw:cl:tx:en_title_override:en"),
               B("✍️ Ручное EN-описание", callback_data="sw:cl:tx:en_desc_override:en"),
               B("📚 Свой словарь RU→EN (JSON)", callback_data="sw:cl:js:en_dictionary:en"))
    elif section == "fields":
        kb.add(B("🧩 Дефолты полей (JSON)", callback_data="sw:cl:js:defaults:fields"),
               B(f"🔧 Дозаполнение: {AUTOFILL_TITLE[c['auto_fill_required']]}", callback_data="sw:cl:cy:auto_fill_required:fields"),
               B(f"♊ Пропускать дубли: {'да' if c['skip_duplicates'] else 'нет'}", callback_data="sw:cl:sd:fields"))
    kb.row(B("⬅️ Назад", callback_data="sw:cl:home"), B("🏠 В главное меню", callback_data="sw:home"))
    return kb


# ═════════════════════════ ЯДРО НОВЫХ ВОЗМОЖНОСТЕЙ ═════════════════════════
# ───────────────────────── настройки клонирования в Store.data["clone"] ─────────────────────────
def normalize_clone(raw) -> dict:
    """Приводит настройки клонирования к валидному виду. Неизвестные ключи отбрасываются, ошибок не бросает."""
    d = copy.deepcopy(DEFAULT_CLONE)
    if isinstance(raw, dict):
        for key in DEFAULT_CLONE:
            if key in raw:
                d[key] = copy.deepcopy(raw[key])
    for key, options in CYCLES.items():
        if d.get(key) not in options:
            d[key] = DEFAULT_CLONE[key]
    d["price_percent"] = to_float(d.get("price_percent"), 10.0)
    d["price_fixed"] = to_float(d.get("price_fixed"), 5.0)
    try:
        d["default_amount"] = max(1, int(d.get("default_amount", 1)))
    except (TypeError, ValueError):
        d["default_amount"] = 1
    d["test_mode"] = d.get("test_mode") is not False          # безопасно: выключить тест можно только явным False
    d["auto_clone"] = d.get("auto_clone") is True             # безопасно: включить авто-клонирование можно только явным True
    d["notify_clone_test"] = d.get("notify_clone_test") is True
    d["skip_duplicates"] = d.get("skip_duplicates") is not False
    for key in ("secrets_template", "en_title_override", "en_desc_override"):
        d[key] = str(d.get(key) or "")
    for key in ("defaults", "en_dictionary"):
        val = d.get(key)
        d[key] = {str(k): str(v) for k, v in val.items()} if isinstance(val, dict) else {}
    rf = d.get("required_fields")
    d["required_fields"] = [str(x) for x in rf] if isinstance(rf, list) else []
    return d


def clone_snapshot() -> dict:
    with S.lock:
        return copy.deepcopy(S.data["clone"])


def clone_set(key, value):
    with S.lock:
        d = dict(S.data["clone"])
        d[key] = value
        S.data["clone"] = normalize_clone(d)
    S.save()


def clog_exc(msg, *args, source="clone", level="warn", uid=None, lot_id=None, step=None):
    """logger.exception + запись в errors.jsonl. По умолчанию без уведомления в чат (level=warn):
    так записываются проглоченные сбои внутри клонирования; level=error — с уведомлением."""
    try:
        text = (str(msg) % args) if args else str(msg)
    except Exception:
        text = str(msg)
    logger.exception(text)
    log_error(source, text, uid=uid, lot_id=lot_id, step=step, tb=traceback.format_exc(), level=level)


# ───────────────────────── единый журнал ошибок: errors.jsonl + index.jsonl + уведомления ─────────────────────────
def log_error(source, reason, *, uid=None, lot_id=None, step=None, field=None, tb=None, level="error", push=True):
    """Пишет запись в logs/errors.jsonl и строку kind=«error» в logs/index.jsonl (всё с маскированием секретов).
    level: error (по умолчанию) | warn (рутинное предупреждение) | info (важное событие, не ошибка).
    Уведомление в чат — только для level=error, если включён settings.notify_errors; не чаще 1 в минуту на чат.
    Никогда не бросает исключений."""
    try:
        ts = time.time()
        eid = f"{int(ts * 1000):x}{random.randrange(4096):03x}"
        rec = _scrub({"source": str(source), "uid": uid, "lot_id": lot_id, "step": step,
                      "reason": str(reason or ""), "field": field}, LOG_VALUE_MAX, True)
        if field is not None and _is_sensitive(field):
            rec["field"] = "<hidden>"
        rec = {"eid": eid, "ts": round(ts, 3), "level": level, **rec,
               "traceback": clip(redact_text(str(tb or "")), LOG_TB_MAX) if tb else None}
        row = {"ts": rec["ts"], "kind": "error", "file": "errors.jsonl", "eid": eid, "level": level,
               "source": rec["source"], "uid": rec["uid"], "lot_id": rec["lot_id"],
               "reason": clip(rec["reason"], 200)}
        with LOG_LOCK:
            os.makedirs(LOGS_DIR, exist_ok=True)
            with open(ERRORS_PATH, "a", encoding="utf-8") as f:
                f.write(json.dumps(rec, ensure_ascii=False, default=str) + "\n")
            with open(INDEX_PATH, "a", encoding="utf-8") as f:
                f.write(json.dumps(row, ensure_ascii=False, default=str) + "\n")
            ERR_STATE["writes"] += 1
            if ERR_STATE["writes"] % 25 == 0:
                rotate_errors()
        if push and level == "error" and S is not None and S.data["settings"].get("notify_errors", True):
            notify_error_chats(rec)
    except Exception:
        logger.debug("TRACEBACK", exc_info=True)


def notify_error_chats(rec: dict):
    tg = getattr(CRD, "telegram", None) if CRD is not None else None
    if not tg or S is None:
        return
    now = time.time()
    where = f" (продавец {esc(rec['uid'])})" if rec.get("uid") else (f" (лот {esc(rec['lot_id'])})" if rec.get("lot_id") else "")
    base = (f"⚠️ Ошибка: {esc(rec['source'])} · {esc(clip_text(rec['reason'], 160))}{where}. "
            f"Подробности — «📋 Логи».")
    kb = K().add(B("📋 Открыть логи", callback_data="sw:lg:0:err"))
    for chat in list(S.data["settings"].get("chats", [])):
        with ERR_LOCK:
            st = ERR_NOTIFY.setdefault(chat, {"last": 0.0, "skipped": 0})
            if now - st["last"] < ERR_NOTIFY_GAP:
                st["skipped"] += 1
                continue
            skipped, st["last"], st["skipped"] = st["skipped"], now, 0
        text = base + (f"\n…и ещё пропущено ошибок: {skipped}." if skipped else "")
        tg_call(tg.bot.send_message, chat, text, parse_mode="HTML", reply_markup=kb)


def flush_error_summary(crd):
    """В конце минуты сообщает, сколько ошибок не было показано из-за троттлинга."""
    tg = getattr(crd, "telegram", None)
    if not tg:
        return
    now = time.time()
    due = []
    with ERR_LOCK:
        for chat, st in ERR_NOTIFY.items():
            if st["skipped"] and now - st["last"] >= ERR_NOTIFY_GAP:
                due.append((chat, st["skipped"]))
                st["last"], st["skipped"] = now, 0
    for chat, n in due:
        tg_call(tg.bot.send_message, chat, f"⚠️ За последнюю минуту пропущено ещё {n} "
                f"{plural(n, 'ошибка', 'ошибки', 'ошибок')}. Подробности — «📋 Логи».",
                parse_mode="HTML", reply_markup=K().add(B("📋 Открыть логи", callback_data="sw:lg:0:err")))


def rotate_errors():
    """Оставляет последние ERR_KEEP записей errors.jsonl и соответствующие строки index.jsonl."""
    with LOG_LOCK:
        try:
            with open(ERRORS_PATH, encoding="utf-8") as f:
                lines = f.readlines()
        except FileNotFoundError:
            return
        if len(lines) <= ERR_KEEP:
            return
        keep = lines[-ERR_KEEP:]
        tmp = ERRORS_PATH + ".tmp"
        with open(tmp, "w", encoding="utf-8") as f:
            f.writelines(keep)
        os.replace(tmp, ERRORS_PATH)
        ids = set()
        for line in keep:
            try:
                ids.add(json.loads(line).get("eid"))
            except ValueError:
                continue
        rows = read_index()
        kept = [r for r in rows if r.get("kind") != "error" or r.get("eid") in ids]
        if len(kept) != len(rows):
            write_index(kept)


def read_error(eid) -> dict | None:
    """Полная запись об ошибке из errors.jsonl по eid или None."""
    if not eid:
        return None
    with LOG_LOCK:
        try:
            with open(ERRORS_PATH, encoding="utf-8") as f:
                for line in f:
                    if str(eid) not in line:
                        continue
                    try:
                        rec = json.loads(line)
                    except ValueError:
                        continue
                    if isinstance(rec, dict) and rec.get("eid") == eid:
                        return rec
        except FileNotFoundError:
            return None
        except Exception:
            logger.debug("TRACEBACK", exc_info=True)
    return None


def log_sid(row_or_file, eid="") -> str:
    """Короткий id записи журнала для callback_data (лимит 64 байта): md5 от «файл|eid»."""
    if isinstance(row_or_file, dict):
        file, eid = row_or_file.get("file", ""), row_or_file.get("eid") or ""
    else:
        file = row_or_file
    return sid_of(f"{file}|{eid}")


def find_log_row(sid: str) -> dict | None:
    for r in reversed(read_index()):
        if log_sid(r) == sid:
            return r
    return None

# ───────────────────────── меню «🧬 Клонирование» ─────────────────────────
def clone_menu_text() -> str:
    c = clone_snapshot()
    price = {"same": "та же", "percent": f"{c['price_percent']:+g}%", "fixed": f"{c['price_fixed']:+g}"}[c["price_mode"]]
    n_sec = len([x for x in c["secrets_template"].split("\n") if x.strip()])
    with QUEUE_LOCK:
        nq = sum(1 for e in S.data["clone_queue"].values() if e.get("source", "auto") == "auto")
    lines = ["🧬 <b>Клонирование лотов</b>", "",
             f"🤖 Авто-клонирование новых лотов: <b>{'ВКЛ' if c['auto_clone'] else 'ВЫКЛ'}</b>",
             f"Режим: {'🧪 ТЕСТ (лоты не создаются)' if c['test_mode'] else '🔴 БОЕВОЙ (лоты создаются)'}"]
    if c["auto_clone"] and c["test_mode"]:
        lines.append("ℹ️ Пока включён тест-режим, авто-клонирование ничего не создаёт — это сделано намеренно.")
    if nq:
        lines.append(f"В очереди авто-клонирования: {nq}")
    lines += ["",
              f"Цена: {price} · количество (без автовыдачи): {c['default_amount']}",
              f"Автовыдача: {AD_TITLE[c['auto_delivery_mode']]} · secrets: {n_sec} строк",
              f"EN: {EN_TITLE[c['en_mode']]}",
              f"Дефолты полей: {len(c['defaults'])} · словарь: {len(c['en_dictionary'])} · "
              f"пропуск дублей: {'да' if c['skip_duplicates'] else 'нет'}", "",
              "Авто-клонирование берёт каждый <i>новый</i> лот у отслеживаемых продавцов и создаёт такой же у вас "
              "по этим настройкам (только при выключенном тест-режиме). Кнопка «🚀 Клонировать всё» — в списке «🆕 Новые лоты».",
              "Или просто пришлите ссылку вида <code>https://funpay.com/lots/offer?id=83609577</code> (лот) "
              "либо <code>https://funpay.com/users/123456/</code> (продавец)."]
    return "\n".join(lines)


def clone_menu_kb() -> K:
    c = clone_snapshot()
    with QUEUE_LOCK:
        nq = sum(1 for e in S.data["clone_queue"].values() if e.get("source", "auto") == "auto")
    kb = K(row_width=1)
    kb.add(B(f"🤖 Авто-клонирование: {'ВКЛ' if c['auto_clone'] else 'ВЫКЛ'}", callback_data="sw:cl:tg:auto_clone"),
           B(tm_label(c), callback_data="sw:cl:tg:test_mode"),
           B("🔗 Клонировать лот по ссылке", callback_data="sw:cl:go:home"),
           B("👥 Клонировать по продавцу", callback_data="sw:cl:sell"))
    kb.add(*[B(CLONE_SECTION_TITLES[s], callback_data=f"sw:cl:sec:{s}") for s in ("price", "auto", "en", "fields")])
    kb.add(B(f"🔔 Сообщать о лотах в тест-режиме: {'да' if c['notify_clone_test'] else 'нет'}",
             callback_data="sw:cl:tg:notify_clone_test"))
    if nq:
        kb.add(B(f"🧹 Очистить очередь авто-клонирования ({nq})", callback_data="sw:cl:cqc"))
    kb.add(B("📋 Логи клонирований", callback_data="sw:lg:0:clone"),
           B(CLONE_SECTION_TITLES["help"], callback_data="sw:cl:sec:help"),
           B("🏠 В главное меню", callback_data="sw:home"))
    return kb


def clone_section_screen(section: str):
    """(текст, клавиатура) для раздела настроек клонирования или меню «🧬 Клонирование» (для 'home' и неизвестных значений)."""
    if section in CLONE_SECTIONS:
        return clone_section_text(section), clone_section_kb(section)
    return clone_menu_text(), clone_menu_kb()

# ───────────────────────── авто-клонирование и «🚀 Клонировать всё»: clone_queue ─────────────────────────
# data["clone_queue"] = {"<lot_id>": {"u": uid продавца, "t": название, "s": id раздела, "at": ts, "attempts": n,
#                                     "source": "auto" | "manual_bulk", "k": ключ в «Новых лотах», "next_at": ts,
#                                     "err": последняя ошибка, "bulk": id сессии «Клонировать всё»}}
# Обрабатывает одна фоновая нить clone_queue_worker: по одной записи, через общие THROTTLE и CLONE_LOCK.
def lot_id_from_item(item: dict):
    """id лота у продавца: поле lid/id (из снимка) либо ссылка .../lots/offer?id=N. Нет — None (id не выдумываю)."""
    for raw in (item.get("lid"), item.get("id")):
        try:
            value = int(raw)
            if value > 0:
                return value
        except (TypeError, ValueError):
            continue
    url = str(item.get("url") or "")
    m = re.search(r"lots/offer\?(?:[^#]*&)?id=(\d+)", url)
    return int(m.group(1)) if m else None


def clone_queue_add(lot_id, uid, title, sub_id, qkey, source: str, bulk=None) -> bool:
    """Идемпотентно: один лот — одна запись. Ручной запуск «Клонировать всё» забирает уже стоящую авто-запись."""
    lid = str(int(lot_id))
    with QUEUE_LOCK:
        cq = S.data["clone_queue"]
        old = cq.get(lid)
        if old is not None:
            if source == "manual_bulk" and old.get("source") != "manual_bulk":
                old.update(source="manual_bulk", bulk=bulk, attempts=0, next_at=0)
                return True
            return False
        cq[lid] = {"u": uid, "t": str(title or ""), "s": sub_id, "at": time.time(), "attempts": 0,
                   "source": source, "k": qkey}
        if bulk:
            cq[lid]["bulk"] = bulk
    return True


def auto_clone_enqueue(crd, uid, name, entries: list) -> int:
    """Хук enqueue_new: новые лоты продавца → clone_queue (только auto_clone=ВКЛ и test_mode=ВЫКЛ)."""
    cl = clone_snapshot()
    if not cl.get("auto_clone") or not entries:
        return 0
    titles = [str(e.get("t", "лот")) for e in entries]
    if cl.get("test_mode"):
        logger.info(f"SellerWatch: авто-клонирование: тест-режим — не клонирую {len(entries)} шт. у «{name}»: "
                    + "; ".join(clip_text(t, 50) for t in titles[:5]))
        if cl.get("notify_clone_test"):
            if len(titles) == 1:
                text = f"🧪 Новый лот «{esc(clip_text(titles[0], 80))}» — в тест-режиме не клонирован."
            else:
                text = (f"🧪 Новые лоты ({len(titles)}): " + ", ".join(f"«{esc(clip_text(t, 40))}»" for t in titles[:5])
                        + " — в тест-режиме не клонированы.")
            notify(crd, text)
        return 0
    added = 0
    for entry in entries:
        lot_id = lot_id_from_item(entry)
        title = str(entry.get("t", ""))
        if lot_id is None:
            log_error("seller_watch", f"авто-клонирование: нет id лота «{clip_text(title, 60)}»",
                      uid=uid, step="auto_clone", level="warn")
            continue
        if clone_queue_add(lot_id, int(uid), title, entry.get("s"), mkkey(entry.get("s"), title), "auto"):
            added += 1
    if added:
        S.save()
        QUEUE_WAKE.set()
        logger.info(f"SellerWatch: авто-клонирование: в очередь поставлено {added} шт. (продавец {name}).")
    return added


def mark_queue_error(qkey, uid, reason: str):
    """Пометка ошибки в «Новых лотах»: лот остаётся в списке, причина видна на экране."""
    with QUEUE_LOCK:
        item = S.data["queue"].get(qkey) if qkey else None
        if item is not None and str(item.get("u")) == str(uid):
            item["clone_err"] = clip(reason, 120)
            item["clone_err_at"] = time.time()


def record_cloned_event(seller_name, title, new_id):
    now = time.time()
    with EVENT_LOCK:
        batch = EVENT_BATCHES.setdefault("cloned", {"first": now, "items": [], "count": 0})
        batch["count"] += 1
        if len(batch["items"]) < MAX_EVENT_LINKS:
            batch["items"].append({"t": title, "new_id": new_id, "seller": seller_name})


def format_cloned_batch(batch: dict):
    total = int(batch.get("count", 0))
    lines = [f"🧬 Авто-клонирование: создано {total} {plural(total, 'лот', 'лота', 'лотов')}:"]
    for it in batch.get("items", []):
        title = esc(clip_text(it.get("t", "лот"), 55))
        if it.get("new_id"):
            link = f"https://funpay.com/lots/offer?id={it['new_id']}"
            title = f'<a href="{html.escape(link, quote=True)}">{title}</a>'
        lines.append(f"• {title} — {esc(clip_text(it.get('seller', ''), 40))}")
    if total > len(batch.get("items", [])):
        lines.append(f"…ещё {total - len(batch['items'])} — см. «📋 Логи».")
    return "\n".join(lines), K().add(B("📋 Логи клонирований", callback_data="sw:lg:0:clone"))


# ── сессия «🚀 Клонировать всё» (один редактируемый прогресс, BatchProgress) ──
def bulk_progress_text(b: dict, note: str = "") -> str:
    done, total = b["done"], b["total"]
    lines = [f"🔄 {done}/{total} · текущий: {esc(clip(b.get('cur') or '—', 60))} · "
             f"✅ {b['ok'] + b['test']} / ⏭ {b['skipped']} / ❌ {b['failed']}",
             "Режим: " + ("🧪 тест" if b["test_mode"] else "🔴 боевой")]
    if b.get("cancelled"):
        lines.append("⏹ Отмена запрошена, завершаю текущий шаг…")
    if note:
        lines.append(note)
    return budget(lines)


def bulk_report(b: dict, remaining: int) -> str:
    head = f"✅ Создано: {b['ok']} / ❌ Ошибок: {b['failed']}"
    if b.get("cancelled"):
        head += f" / ⏹ Отменено на {b['done']} из {b['total']}"
    lines = ["📊 <b>Итог «🚀 Клонировать всё»</b>", head,
             f"Режим: {'🧪 тест (лоты не создавались)' if b['test_mode'] else '🔴 боевой'}"]
    if b["test"]:
        lines.append(f"🧪 Тест пройден: {b['test']}")
    lines.append(f"⏭ Пропущено (уже есть): {b['skipped']}")
    if b.get("dropped"):
        lines.append(f"🗑 Убрано из списка пользователем по ходу работы: {b['dropped']}")
    if b.get("noid"):
        lines.append(f"❔ Без id лота (нельзя клонировать): {b['noid']}")
    if b.get("cancelled"):
        lines.append(f"⏹ Не начато: {remaining}. Уже созданные лоты не откатываются.")
    if b["fails"]:
        lines += ["", "<b>Ошибки</b> (лоты остались в «Новых лотах» с пометкой):"]
        for title, reason in b["fails"][:15]:
            lines.append(f"• {esc(clip(title or '—', 50))} — {esc(clip(reason, 110))}")
        if len(b["fails"]) > 15:
            lines.append(f"… и ещё ошибок: {len(b['fails']) - 15} (см. «📋 Логи»)")
    return budget(lines)


def bulk_touch(entry: dict, what: str, title: str = "", reason: str = "", note: str = ""):
    """Учёт результата записи в сессии «Клонировать всё». Прогресс редактируется не чаще PROGRESS_EDIT_MIN."""
    with BULK_LOCK:
        if not BULK or entry.get("bulk") != BULK.get("id"):
            return
        b = BULK
        if what == "dropped":
            b["total"] = max(0, b["total"] - 1)
            b["dropped"] = b.get("dropped", 0) + 1
        elif what != "cancelled" and what != "note":
            b["done"] += 1
            b[what] += 1
            if what == "failed":
                b["fails"].append((title, reason))
        text, progress = bulk_progress_text(b, note), b["progress"]
    progress.update(text, cancel_kb())


def bulk_finish_if_done():
    """Закрывает сессию, когда в clone_queue не осталось её записей (или нажата «⏹ Отменить»)."""
    with BULK_LOCK:
        if not BULK or BULK.get("starting"):
            return
        bid = BULK["id"]
        with QUEUE_LOCK:
            mine = [lid for lid, e in S.data["clone_queue"].items() if e.get("bulk") == bid]
            if BULK.get("cancelled"):
                for lid in mine:
                    S.data["clone_queue"].pop(lid, None)
            elif mine:
                return
        remaining = len(mine) if BULK.get("cancelled") else 0
        b = dict(BULK)
        BULK.clear()
    S.save()
    cancel_reset(BATCH_LOCK)                      # отмена исполнена — следующая операция не должна стартовать «отменённой»
    kb = K(row_width=1).add(B("🆕 Новые лоты", callback_data="sw:nw:0"),
                            B("📋 Логи клонирований", callback_data="sw:lg:0:clone"),
                            B("🏠 В главное меню", callback_data="sw:home"))
    b["progress"].finish(bulk_report(b, remaining), kb)


def start_bulk(crd, bot, chat_id) -> tuple:
    """«🚀 Клонировать всё» (подтверждено). → (запущено, сообщение для пользователя)."""
    with BULK_LOCK:
        if BULK:
            return False, "Массовое клонирование уже идёт — дождитесь итога или нажмите «⏹ Отменить»."
        cands, noid = [], 0
        for key, item in new_items_sorted():
            lot_id = lot_id_from_item(item)
            if lot_id is None:
                noid += 1
                continue
            cands.append((lot_id, key, item))
        if not cands:
            return False, ("Список пуст." if not noid else
                           "Ни у одного лота нет id (старые записи). Запустите «Проверить всех сейчас» и повторите.")
        cl = clone_snapshot()
        b = {"id": uuid.uuid4().hex[:8], "starting": True, "chat": chat_id, "total": len(cands), "done": 0, "ok": 0, "test": 0,
             "skipped": 0, "failed": 0, "dropped": 0, "fails": [], "cancelled": False, "noid": noid, "cur": "",
             "test_mode": bool(cl["test_mode"]), "progress": BatchProgress(bot, chat_id)}
        BULK.update(b)
    b["progress"].send(f"🚀 Запустил клонирование: {len(cands)} лотов ({'🧪 тест' if b['test_mode'] else '🔴 боевой'}).\n"
                       f"Нажмите «⏹ Отменить», если нужно остановиться.", cancel_kb())
    for lot_id, key, item in cands:
        clone_queue_add(lot_id, item.get("u"), item.get("t", ""), item.get("s"), key, "manual_bulk", b["id"])
    S.save()
    with BULK_LOCK:
        BULK["starting"] = False                                # записи добавлены — сессию можно закрывать по опустошению
    QUEUE_WAKE.set()
    return True, ""


def bulk_check_cancel():
    with BULK_LOCK:
        cancelled = bool(BULK) and bool(BULK.get("cancelled"))
    if cancelled:
        bulk_finish_if_done()


# ── обработка одной записи очереди ──
def clone_queue_pick():
    """Самая старая готовая запись. Авто-записи ждут, пока auto_clone=ВКЛ и test_mode=ВЫКЛ (иначе остаются в очереди)."""
    now = time.time()
    cl = clone_snapshot()
    auto_ok = bool(cl.get("auto_clone")) and not cl.get("test_mode")
    with QUEUE_LOCK:
        best = None
        for lid, e in S.data["clone_queue"].items():
            if e.get("source", "auto") == "auto" and not auto_ok:
                continue
            if float(e.get("next_at") or 0) > now:
                continue
            at = float(e.get("at") or 0)
            if best is None or at < best[0]:
                best = (at, lid)
        return (best[1], dict(S.data["clone_queue"][best[1]])) if best else None


def clone_queue_result(crd, lid: str, entry: dict, out: dict):
    source = entry.get("source", "auto")
    qkey, uid = entry.get("k"), entry.get("u")
    outcome, kind, reason = out.get("outcome", "fail"), out.get("kind", ""), out.get("reason", "")
    title = out.get("title_ru") or entry.get("t", "")
    now = time.time()
    if outcome == "cancelled":                                # не ошибка: попытку не считаем
        with QUEUE_LOCK:
            cur = S.data["clone_queue"].get(lid)
            if cur is not None:
                cur["next_at"] = now + 60
        bulk_touch(entry, "cancelled")
        return
    if outcome == "fail" and kind == "rate":                  # FunPay просит подождать: пауза всей очереди
        CQ_STATE["pause_until"] = now + CLONE_Q_PAUSE
        log_error("clone", f"FunPay просит подождать, очередь клонирования на паузе {fmt_min(CLONE_Q_PAUSE // 60)}: {reason}",
                  uid=uid, lot_id=lid, step="clone_queue", level="warn")
        bulk_touch(entry, "note", note=f"⏸ FunPay просит подождать — продолжу автоматически через {fmt_min(CLONE_Q_PAUSE // 60)}.")
        return
    if outcome in ("success", "test") or (outcome == "fail" and kind == "duplicate"):
        with QUEUE_LOCK:
            S.data["clone_queue"].pop(lid, None)
        if outcome == "success" or kind == "duplicate":       # у меня теперь есть такой лот — из «Новых лотов» убираем
            if qkey:
                remove_queued_for_source(qkey, str(uid), "клонирован" if outcome == "success" else "уже есть у меня")
            MYLOTS.drop(entry.get("s"))
        S.save()
        if outcome == "success" and source == "auto":
            record_cloned_event(S.data["sellers"].get(str(uid), {}).get("name", str(uid)), title, out.get("new_id"))
        bulk_touch(entry, {"success": "ok", "test": "test"}.get(outcome, "skipped"), title)
        return
    attempts = int(entry.get("attempts", 0)) + 1              # обычная ошибка
    limit = 1 if (source == "manual_bulk" or kind == "section") else CLONE_Q_MAX_ATTEMPTS
    mark_queue_error(qkey, uid, reason)
    if attempts >= limit:
        with QUEUE_LOCK:
            S.data["clone_queue"].pop(lid, None)
        S.save()
        if source == "auto":
            log_error("clone", f"не удалось клонировать «{clip_text(title, 60)}» за {attempts} поп.: {reason}",
                      uid=uid, lot_id=lid, step="clone_queue")
        bulk_touch(entry, "failed", title, reason)
    else:
        with QUEUE_LOCK:
            cur = S.data["clone_queue"].get(lid)
            if cur is not None:
                cur.update(attempts=attempts, err=clip(reason, 200), next_at=now + CLONE_Q_RETRY_GAP * attempts)
        S.save()
        logger.info(f"SellerWatch: клонирование лота {lid} не удалось (попытка {attempts}/{limit}): {reason}")


def clone_queue_step(crd) -> bool:
    """Одна запись очереди. Шаги взаимоисключающие (CQ_STEP_LOCK): одну запись не возьмут две нити.
    True — что-то сделано (можно сразу брать следующую)."""
    if not CQ_STEP_LOCK.acquire(blocking=False):
        return False
    try:
        return _clone_queue_step(crd)
    finally:
        CQ_STEP_LOCK.release()


def _clone_queue_step(crd) -> bool:
    bulk_check_cancel()
    if time.time() < CQ_STATE["pause_until"]:
        return False
    picked = clone_queue_pick()
    if picked is None:
        bulk_finish_if_done()
        return False
    lid, entry = picked
    qkey = entry.get("k")
    with QUEUE_LOCK:
        gone = bool(qkey) and qkey not in S.data["queue"]
    if gone:                                                  # пользователь убрал лот из «Новых лотов» — не клонируем
        with QUEUE_LOCK:
            S.data["clone_queue"].pop(lid, None)
        S.save()
        bulk_touch(entry, "dropped")
        return True
    if not CLONE_LOCK.acquire(timeout=1.0):                   # идёт одиночное клонирование/пачка — подождём
        return False
    with BULK_LOCK:
        if BULK and entry.get("bulk") == BULK.get("id"):
            BULK["cur"] = entry.get("t", "")
    out: dict = {}
    try:
        run_clone(crd, lot_url(lid), out, st=clone_snapshot())
    except Exception as e:                                    # run_clone сам ловит всё, но запись не должна зациклиться
        out.update(outcome="fail", reason=f"{type(e).__name__}: {clip(str(e), 150)}", kind="")
        log_error("clone", f"run_clone: {e!r}", lot_id=lid, step="clone_queue", tb=traceback.format_exc())
    finally:
        with CANCEL_LOCK:                                     # атомарно: сбросить отмену и освободить CLONE_LOCK
            if not BATCH_LOCK.locked() and not BULK:
                CANCEL_EVENT.clear()
            CLONE_LOCK.release()
    clone_queue_result(crd, lid, entry, out)
    bulk_check_cancel()
    bulk_finish_if_done()
    return True


def clone_queue_worker(crd):
    """Фоновая нить. STOP.set() — выходит, очередь остаётся в state.json и продолжится при следующем запуске."""
    logger.info("SellerWatch: очередь клонирования запущена.")
    while not STOP.is_set():
        busy = False
        try:
            if enabled(crd) and crd.account.is_initiated:
                busy = clone_queue_step(crd)
        except Exception as e:
            log_error("clone", f"сбой очереди клонирования: {e!r}", step="clone_queue_worker", tb=traceback.format_exc())
            logger.debug("TRACEBACK", exc_info=True)
            STOP.wait(30)
        if not busy:
            QUEUE_WAKE.wait(5)
            QUEUE_WAKE.clear()
    logger.info("SellerWatch: очередь клонирования остановлена (записи сохранены в state.json).")


def run_todo_thread(crd, uid: str, forced: bool = False):
    """Фоновый запуск run_todo с записью сбоев в журнал."""
    try:
        run_todo(crd, uid, forced)
    except Exception as e:
        logger.error(f"SellerWatch: ошибка при выполнении отложенных действий для {uid}.")
        logger.debug("TRACEBACK", exc_info=True)
        log_error("seller_watch", f"run_todo: {e!r}", uid=uid, step="run_todo", tb=traceback.format_exc())

# ───────────────────────── экран «📋 Логи» (клоны + пачки + ошибки) ─────────────────────────
def logs_nav_row(offset: int, total: int, per: int, flt: str) -> list:
    """◀️ N/M ▶️ для «📋 Логи»: callback sw:lg:<offset>:<фильтр> (фильтр нужен в callback, поэтому не add_page_nav)."""
    pages = max(1, (total + per - 1) // per)
    row = []
    if offset > 0:
        row.append(B("◀️", callback_data=f"sw:lg:{max(0, offset - per)}:{flt}"))
    row.append(B(f"{offset // per + 1}/{pages}", callback_data=f"sw:lg:{offset}:{flt}"))
    if offset + per < total:
        row.append(B("▶️", callback_data=f"sw:lg:{offset + per}:{flt}"))
    return row


def log_row_matches(r: dict, flt: str) -> bool:
    kind = r.get("kind", "clone")
    if flt == "all":
        return True
    if flt == "err":
        return kind == "error" and r.get("level", "error") in ("error", "warn")
    return kind == flt


def clone_logs_screen(offset: int = 0, flt: str = "all"):
    """Единый список из index.jsonl (новые сверху): 📦 пачка, 🔧 клон, ⚠️ ошибка. → (текст, клавиатура)."""
    flt = flt if flt in LOG_FILTERS else "all"
    rows = [r for r in reversed(read_index()) if log_row_matches(r, flt)]
    total, per = len(rows), LOG_PAGE
    try:
        offset = int(offset)
    except (TypeError, ValueError):
        offset = 0
    offset = max(0, min(offset, max(0, (total - 1) // per * per))) // per * per
    chunk = rows[offset:offset + per]
    lines = ["📋 <b>Логи</b>",
             f"Фильтр: <b>{esc(LOG_FILTER_TITLES[flt])}</b>. Клонирования (в т. ч. тестовые), пачки и ошибки плагина. "
             f"Хранятся последние {LOG_KEEP} файлов логов и {ERR_KEEP} записей об ошибках.", ""]
    btns = []
    if not chunk:
        lines.append("Пока записей нет.")
    for i, r in enumerate(chunk, start=offset + 1):
        kind, when = r.get("kind", "clone"), fmt_ts(r.get("ts"))
        if kind == "batch":
            tail = f"✅ {esc(r.get('ok', 0))} · ⏭ {esc(r.get('skipped', 0))} · ❌ {esc(r.get('failed', 0))}"
            if r.get("stopped"):
                tail += f" · ⏸ не обработано {esc(r.get('stopped'))}"
            lines.append(f"{i}. {when} · 📦 пачка · продавец <code>{esc(r.get('seller_id'))}</code> · {tail}")
            if batch_path(r.get("file")):
                btns.append(B(f"📦 {i}", callback_data=f"sw:cl:lgx:b:{log_sid(r)}"))
        elif kind == "error":
            emoji = LEVEL_EMOJI.get(r.get("level", "error"), "⚠️")
            who = f" · продавец <code>{esc(r['uid'])}</code>" if r.get("uid") else (
                f" · лот <code>{esc(r['lot_id'])}</code>" if r.get("lot_id") else "")
            lines.append(f"{i}. {when} · {emoji} {esc(r.get('source', '?'))}{who} · {esc(clip(r.get('reason') or '—', 55))}")
            btns.append(B(f"{emoji} {i}", callback_data=f"sw:cl:lg:{log_sid(r)}:{offset}:{flt}"))
        else:
            emoji = OUTCOME_EMOJI.get(r.get("outcome"), "❔")
            lines.append(f"{i}. {when} · 🔧 лот <code>{esc(r.get('lot_id'))}</code> · {emoji} · "
                         f"{esc(clip(r.get('title_ru') or '—', 40))}")
            if log_path(r.get("file")):
                btns.append(B(f"🔎 {i}", callback_data=f"sw:cl:lg:{log_sid(r)}:{offset}:{flt}"))
    kb = K(row_width=5)
    kb.row(*[B(("✅ " if f == flt else "") + LOG_FILTER_TITLES[f], callback_data=f"sw:lg:0:{f}") for f in LOG_FILTERS[:2]])
    kb.row(*[B(("✅ " if f == flt else "") + LOG_FILTER_TITLES[f], callback_data=f"sw:lg:0:{f}") for f in LOG_FILTERS[2:]])
    if chunk:
        lines += ["", f"Стр. {offset // per + 1}/{max(1, (total + per - 1) // per)} · записей: {total}",
                  "Нажмите номер: 🔎 подробный лог, ⚠️ запись об ошибке, 📦 выгрузить лог пачки файлом."]
        kb.add(*btns)
        if total > per:
            kb.row(*logs_nav_row(offset, total, per, flt))
    kb.row(B(f"⬇️ Выгрузить последние {LOG_EXPORT_LAST} (zip)", callback_data="sw:cl:lgx:last"))
    kb.row(B("⬇️ Выгрузить только ошибки", callback_data="sw:cl:lgx:err"))
    if chunk or total:
        kb.row(B("🧹 Очистить все логи", callback_data="sw:cl:lgc"))
    kb.row(B("🏠 В главное меню", callback_data="sw:home"))
    return budget(lines), kb


def _error_detail(row: dict, back: str):
    rec = read_error(row.get("eid")) or {}
    src = {**row, **rec}
    kb = K(row_width=1)
    lines = [f"{LEVEL_EMOJI.get(src.get('level', 'error'), '⚠️')} <b>Запись журнала</b>", "",
             f"Время: {fmt_ts(src.get('ts'), True)}",
             f"Источник: <code>{esc(src.get('source', '?'))}</code> · уровень: {esc(src.get('level', 'error'))}"]
    for label, key in (("Продавец", "uid"), ("Лот", "lot_id"), ("Шаг", "step"), ("Поле", "field")):
        if src.get(key) not in (None, ""):
            lines.append(f"{label}: <code>{esc(clip(src.get(key), 120))}</code>")
    lines += ["", f"Причина: {esc(clip(src.get('reason') or '—', 700))}"]
    tb = str(src.get("traceback") or "").strip()
    if tb:
        if len(tb) > 1500:
            tb = "…" + tb[-1500:]
        lines += ["", "🧾 <b>Traceback</b>", f"<pre>{esc(tb)}</pre>"]
    elif not rec:
        lines += ["", "ℹ️ Полная запись уже удалена ротацией — осталась только краткая строка."]
    kb.add(B("⬇️ Выгрузить ошибки (файл)", callback_data="sw:cl:lgx:err"),
           B("⬅️ К списку", callback_data=back), B("🏠 В главное меню", callback_data="sw:home"))
    return budget(lines), kb


def clone_log_detail_screen(row, back_offset: int = 0, flt: str = "all"):
    """Подробности одной записи журнала: клон (kind=clone) или ошибка (kind=error). → (текст, клавиатура)."""
    flt = flt if flt in LOG_FILTERS else "all"
    try:
        back_offset = max(0, int(back_offset))
    except (TypeError, ValueError):
        back_offset = 0
    back = f"sw:lg:{back_offset}:{flt}"
    if not row:
        kb = K(row_width=1).add(B("⬅️ К списку", callback_data=back), B("🏠 В главное меню", callback_data="sw:home"))
        return ("⚠️ <b>Запись не найдена</b>\n\nОна могла быть удалена ротацией или очисткой логов."), kb
    if row.get("kind") == "error":
        return _error_detail(row, back)
    return _clone_detail_body(row.get("file"), back_offset, flt, log_sid(row))


# ───────────────────────── выгрузка логов ─────────────────────────
def export_zip(bot, chat_id, mode: str):
    """mode='last' — zip с последними LOG_EXPORT_LAST записями любого типа (+ index.jsonl, errors.jsonl);
    mode='err' — только errors.jsonl."""
    if not EXPORT_LOCK.acquire(blocking=False):
        return tg_call(bot.send_message, chat_id, "⏳ Уже готовлю выгрузку — подождите немного.")
    try:
        os.makedirs(EXPORT_DIR, exist_ok=True)
        _clean_export()
        stamp = time.strftime("%Y%m%d_%H%M%S")
        if mode == "err":
            if not os.path.isfile(ERRORS_PATH):
                return tg_call(bot.send_message, chat_id, "Ошибок пока нет.")
            path = os.path.join(EXPORT_DIR, f"sellerwatch_errors_{stamp}.jsonl")
            with LOG_LOCK:
                shutil.copyfile(ERRORS_PATH, path)
            caption = "Ошибки плагина (errors.jsonl)"
        else:
            rows = list(reversed(read_index()))[:LOG_EXPORT_LAST]
            if not rows:
                return tg_call(bot.send_message, chat_id, "Логов пока нет.")
            path = os.path.join(EXPORT_DIR, f"sellerwatch_logs_last{len(rows)}_{stamp}.zip")

            def build(sel: list):
                with zipfile.ZipFile(path, "w", zipfile.ZIP_DEFLATED) as z:
                    for r in sel:
                        p = log_path(r.get("file")) or batch_path(r.get("file"))
                        if p and os.path.isfile(p):
                            z.write(p, arcname=r.get("file"))
                    if os.path.isfile(INDEX_PATH):
                        z.write(INDEX_PATH, arcname="index.jsonl")
                    if any(r.get("kind") == "error" for r in sel) and os.path.isfile(ERRORS_PATH):
                        z.write(ERRORS_PATH, arcname="errors.jsonl")
            with LOG_LOCK:
                build(rows)
                while os.path.getsize(path) > ZIP_MAX_BYTES and len(rows) > 1:
                    rows = rows[:max(1, len(rows) // 2)]
                    build(rows)
            caption = f"Логи SellerWatch: последние {len(rows)} (zip)"
        if not send_doc(bot, chat_id, path, caption):
            tg_call(bot.send_message, chat_id, "❌ Не удалось отправить файл (слишком большой или ошибка Telegram).")
    except Exception as e:
        logger.error("SellerWatch: выгрузка логов не удалась.")
        logger.debug("TRACEBACK", exc_info=True)
        log_error("seller_watch", f"выгрузка логов: {e!r}", step="export_zip", tb=traceback.format_exc())
        tg_call(bot.send_message, chat_id, "❌ Не удалось подготовить файл — подробности в логе Cardinal.")
    finally:
        _clean_export()
        EXPORT_LOCK.release()

# ───────────────────────── экспорт / импорт настроек между ботами ─────────────────────────
def sections_checksum(sections: dict) -> str:
    raw = json.dumps(sections, ensure_ascii=False, sort_keys=True, separators=(",", ":"), default=str)
    return hashlib.sha256(raw.encode("utf-8")).hexdigest()


def build_export(selected) -> dict:
    """Собирает файл экспорта. Рантайм-состояние (снимки лотов, todo, clone_queue) намеренно не переносится."""
    sections: dict = {}
    with S.lock:
        if "sellers" in selected:
            sections["sellers"] = {
                str(uid): {k: copy.deepcopy(s.get(k)) for k in ("name", "note", "mode", "subs", "on_missing")}
                for uid, s in S.data["sellers"].items()}
        if "settings" in selected:
            sections["settings"] = {k: S.data["settings"].get(k) for k in EXPORT_SETTINGS_KEYS
                                    if k in S.data["settings"]}
        if "clone" in selected:
            sections["clone"] = copy.deepcopy(S.data["clone"])
        if "chats" in selected:
            sections["chats"] = list(S.data["settings"].get("chats", []))
        if "queue" in selected:
            with QUEUE_LOCK:
                sections["queue"] = copy.deepcopy(S.data["queue"])
        if not S.data.get("bot_uuid"):
            S.data["bot_uuid"] = uuid.uuid4().hex           # постоянный id этой установки (в Cardinal своего uuid бота нет)
    S.save()
    return {"format": EXPORT_FORMAT, "version": EXPORT_VERSION, "created_at": int(time.time()),
            "bot_uuid": S.data.get("bot_uuid", ""), "sections": sections,
            "checksum": sections_checksum(sections)}


def _int_in(value, lo, hi):
    if isinstance(value, bool):
        return None
    try:
        v = int(value)
    except (TypeError, ValueError):
        return None
    return v if lo <= v <= hi else None


def validate_setting(key: str, value):
    """→ проверенное значение или None (значение битое — ключ пропускается)."""
    if key in RANGES:
        return _int_in(value, *RANGES[key])
    if key == "history_days":
        v = _int_in(value, 1, 365)
        return v if v in HISTORY_PERIODS else None
    if key in ("notify_deleted", "remind_until_done", "notify_errors"):
        return value if isinstance(value, bool) else None
    if key == "on_missing":
        return value if value in ("delete", "disable") else None
    if key == "jitter":
        try:
            v = float(value)
        except (TypeError, ValueError):
            return None
        return v if 0.0 <= v <= 0.9 and not isinstance(value, bool) else None
    if key == "miss_confirm":
        return _int_in(value, 1, 10)
    if key == "max_auto_delete":
        return _int_in(value, 1, 1000)
    return None


def validate_import(payload) -> tuple:
    """Проверяет файл экспорта. → (проверенные секции, пояснения по секциям, предупреждения).
    Любая секция проверяется отдельно; битые записи отбрасываются. Фатальные проблемы → ValueError."""
    if not isinstance(payload, dict) or payload.get("format") != EXPORT_FORMAT:
        raise ValueError(f"Это не файл экспорта SellerWatch (ожидается format = {EXPORT_FORMAT}).")
    try:
        version = int(payload.get("version"))
    except (TypeError, ValueError):
        raise ValueError("В файле не указана версия формата.")
    if version < 1 or version > EXPORT_VERSION:
        raise ValueError(f"Версия формата {version} не поддерживается (максимум {EXPORT_VERSION}). Обновите плагин.")
    secs = payload.get("sections")
    if not isinstance(secs, dict) or not secs:
        raise ValueError("В файле нет секций с данными.")
    warnings: list = []
    cs = payload.get("checksum")
    if cs and cs != sections_checksum(secs):
        warnings.append("Контрольная сумма не совпала: файл мог быть изменён вручную или повреждён.")
    elif not cs:
        warnings.append("В файле нет контрольной суммы — целостность не проверена.")
    ok: dict = {}
    notes: dict = {}
    if "sellers" in secs:
        raw, clean, dropped = secs["sellers"], {}, 0
        if isinstance(raw, dict):
            for uid, rec in raw.items():
                u = str(uid).strip()
                if not re.fullmatch(r"\d{1,12}", u) or not isinstance(rec, dict):
                    dropped += 1
                    continue
                mode = rec.get("mode")
                subs_raw = rec.get("subs") if isinstance(rec.get("subs"), list) else []
                subs = sorted(subs_set({"subs": subs_raw}))
                if mode not in ("all", "cat") or (mode == "cat" and not subs):
                    dropped += 1
                    continue
                on_missing = rec.get("on_missing")
                clean[u] = {"name": clip_text(str(rec.get("name") or u), 80),
                            "note": " ".join(str(rec.get("note") or "").split())[:MAX_NOTE_LENGTH],
                            "mode": mode, "subs": subs if mode == "cat" else [],
                            "on_missing": on_missing if on_missing in ("delete", "disable") else "delete"}
        else:
            dropped = 1
        ok["sellers"] = clean
        notes["sellers"] = f"список продавцов ({len(clean)})" + (f", битых записей отброшено: {dropped}" if dropped else "")
    if "settings" in secs:
        raw, clean = secs["settings"], {}
        if isinstance(raw, dict):
            for key in EXPORT_SETTINGS_KEYS:
                if key in raw:
                    value = validate_setting(key, raw[key])
                    if value is not None:
                        clean[key] = value
        ok["settings"] = clean
        notes["settings"] = f"настройки слежки ({len(clean)} парам.)"
    if "clone" in secs:
        raw = secs["clone"]
        if isinstance(raw, dict):
            clean = normalize_clone({k: v for k, v in raw.items() if k in DEFAULT_CLONE})
            clean["test_mode"], clean["auto_clone"] = True, False      # безопасность: включить вручную после импорта
            ok["clone"] = clean
            notes["clone"] = "настройки клонирования (тест-режим ВКЛ и авто-клонирование ВЫКЛ — включите сами)"
        else:
            warnings.append("Секция clone повреждена — пропущена.")
    if "chats" in secs:
        raw = secs["chats"]
        if isinstance(raw, list):
            chats = [x for x in raw if isinstance(x, int) and not isinstance(x, bool)][:50]
            ok["chats"] = chats
            notes["chats"] = f"chats ({len(chats)})"
        else:
            warnings.append("Секция chats повреждена — пропущена.")
    if "queue" in secs:
        raw, clean, dropped = secs["queue"], {}, 0
        if isinstance(raw, dict):
            for _key, it in list(raw.items())[:2000]:
                try:
                    title, sub_id, uid = str(it["t"]).strip(), int(it["s"]), int(it["u"])
                except (KeyError, TypeError, ValueError):
                    dropped += 1
                    continue
                if not title:
                    dropped += 1
                    continue
                entry = {"t": title, "n": norm(title), "s": sub_id, "u": uid,
                         "seller_name": clip_text(str(it.get("seller_name") or "Продавец"), 80),
                         "url": normalize_funpay_url(it.get("url")), "added": time.time(),
                         "last": 0, "cnt": 0, "snooze": 0}
                lid = lot_id_from_item(it)
                if lid:
                    entry["lid"] = lid
                clean[mkkey(sub_id, title)] = entry
        ok["queue"] = clean
        notes["queue"] = f"очередь «Новые лоты» ({len(clean)})" + (f", битых отброшено: {dropped}" if dropped else "")
    for name in secs:
        if name not in EXPORT_SECTIONS:
            warnings.append(f"Неизвестная секция «{clip_text(name, 30)}» — игнорирую.")
    if not ok:
        raise ValueError("В файле нет ни одной корректной секции.")
    return ok, notes, warnings


def apply_import(ok: dict, chat_id) -> list:
    """Применяет проверенные секции. Перед записью делает копию state.json (state_before_import_<время>.json).
    → список строк-итогов. Бросает RuntimeError, если не удалось дождаться окончания проверки продавцов."""
    if not PROCESS_LOCK.acquire(timeout=30):
        raise RuntimeError("Сейчас идёт проверка продавца — повторите через минуту.")
    try:
        if not TODO_LOCK.acquire(timeout=30):
            raise RuntimeError("Сейчас выполняются действия с моими лотами — повторите через минуту.")
        try:
            done = []
            with S.lock:
                S.save()
                if os.path.exists(STATE_PATH):
                    backup = os.path.join(DIR, f"state_before_import_{time.strftime('%Y%m%d_%H%M%S')}.json")
                    shutil.copyfile(STATE_PATH, backup)
                    done.append(f"💾 Копия прежнего состояния: {backup}")
                if "sellers" in ok:
                    old, new = S.data["sellers"], {}
                    for uid, rec in ok["sellers"].items():
                        cur = old.get(uid)
                        if (isinstance(cur, dict) and cur.get("mode") == rec["mode"]
                                and sorted(subs_set(cur)) == rec["subs"]):
                            cur.update(name=rec["name"], note=rec["note"], on_missing=rec["on_missing"])
                            new[uid] = cur                                # снимок и состояние сохраняем
                        else:
                            new[uid] = {**rec, "base": False, "snap": {}, "miss": {}, "todo": {}, "pend": None,
                                        "fail": 0, "next_at": time.time() + random.uniform(20, 120)}
                    S.data["sellers"] = new
                    done.append(f"✅ Продавцы: {len(new)} (было {len(old)})")
                if "settings" in ok:
                    S.data["settings"].update(ok["settings"])
                    done.append(f"✅ Настройки слежки: {len(ok['settings'])} парам.")
                if "clone" in ok:
                    S.data["clone"] = normalize_clone(ok["clone"])
                    done.append("✅ Настройки клонирования (тест-режим ВКЛ, авто-клонирование ВЫКЛ)")
                if "chats" in ok:
                    chats = list(ok["chats"])
                    if chat_id not in chats:
                        chats.append(chat_id)                            # текущий чат не теряем
                    S.data["settings"]["chats"] = chats
                    done.append(f"✅ chats: {len(chats)}")
                if "queue" in ok:
                    with QUEUE_LOCK:
                        S.data["queue"].clear()
                        S.data["queue"].update(ok["queue"])
                    done.append(f"✅ «Новые лоты»: {len(ok['queue'])}")
                S.save()
            return done
        finally:
            TODO_LOCK.release()
    finally:
        PROCESS_LOCK.release()


def export_screen():
    text = ("💾 <b>Экспорт/Импорт настроек</b>\n\n"
            "Позволяет сохранить настройки плагина в файл и загрузить их на другом боте FunPay Cardinal.\n\n"
            "<b>⚠️ Опасные операции</b>\n"
            "• Импорт <b>перезаписывает</b> выбранные разделы state.json (продавцов, настройки, клонирование, chats, «Новые лоты»). "
            "Перед записью плагин сохраняет копию прежнего состояния рядом с state.json.\n"
            "• Файл с настройками клонирования содержит <b>шаблон secrets</b> (товары автовыдачи) — не передавайте его посторонним.\n"
            "• Снимки лотов продавцов и очередь авто-клонирования не переносятся: после импорта у новых продавцов "
            "первая проверка только запомнит лоты.\n"
            "• После импорта тест-режим клонирования ВКЛЮЧЁН, авто-клонирование ВЫКЛЮЧЕНО — включите вручную.")
    kb = K(row_width=1).add(B("📤 Сохранить настройки", callback_data="sw:ex:save"),
                            B("📥 Загрузить настройки", callback_data="sw:ex:imp"),
                            B("🏠 В главное меню", callback_data="sw:home"))
    return text, kb


def export_form_screen(sel: set):
    lines = ["📤 <b>Сохранить настройки</b>", "", "Отметьте, что включить в файл:"]
    kb = K(row_width=1)
    for sec in EXPORT_SECTIONS:
        kb.add(B(("✅ " if sec in sel else "⬜ ") + EXPORT_TITLES[sec], callback_data=f"sw:ex:tgl:{sec}"))
    if "clone" in sel:
        lines += ["", "⚠️ В настройки клонирования входит шаблон secrets — храните файл в тайне."]
    kb.add(B("📤 Сформировать файл", callback_data="sw:ex:gen"))
    kb.row(B("⬅️ Назад", callback_data="sw:ex"), B("🏠 В главное меню", callback_data="sw:home"))
    return "\n".join(lines), kb


def import_preview(ok: dict, notes: dict, warnings: list):
    parts = [notes[s] for s in EXPORT_SECTIONS if s in notes]
    lines = ["📥 <b>Файл прочитан</b>", "", f"Применить: {esc('; '.join(parts))}. Продолжить?", ""]
    if "sellers" in ok:
        lines.append(f"⚠️ Текущий список продавцов будет заменён: сейчас {len(S.data['sellers'])}, в файле {len(ok['sellers'])}.")
    if "queue" in ok:
        lines.append(f"⚠️ «Новые лоты» будут заменены: сейчас {len(S.data['queue'])}, в файле {len(ok['queue'])}.")
    lines += [f"⚠️ {esc(w)}" for w in warnings]
    lines.append("Применение — только после подтверждения.")
    kb = K().row(B("✅ Применить", callback_data="sw:ex:apply"), B("❌ Отмена", callback_data="sw:ex:cancel"))
    return "\n".join(lines), kb

# ───────────────────────── Telegram: экраны ─────────────────────────
def nav(back: str) -> list:
    return [B("⬅️ Назад", callback_data=back), B("🏠 В главное меню", callback_data="sw:home")]


def sub_name(crd, sid) -> str:
    try:
        sc = crd.account.get_subcategory(fp_enums.SubCategoryTypes.COMMON, int(sid))
        return sc.fullname if sc else f"раздел {sid}"
    except Exception:
        return f"раздел {sid}"


def home_text() -> str:
    d = S.data
    n, q, r = len(d["sellers"]), len(d["queue"]), d["settings"]["remind_min"]
    h = len(d.get("history", []))
    return (f"⚙️ <b>Слежка за продавцами</b>\n\n"
            f"Слежу за {n} {plural(n, 'продавцом', 'продавцами', 'продавцами')} · "
            f"Новых лотов: {q} · История: {h}\n"
            f"О новых лотах напоминаю каждые {fmt_min(r)}\n"
            f"Клонирование: авто {'ВКЛ' if d['clone'].get('auto_clone') else 'ВЫКЛ'} · "
            f"тест-режим {'ВКЛ' if d['clone'].get('test_mode', True) else 'ВЫКЛ'}")


def home_kb() -> K:
    q = len(S.data["queue"])
    kb = K(row_width=1).add(B("📋 Мои продавцы", callback_data="sw:sl:0"),
                            B(f"🆕 Новые лоты (ожидают добавления) · {q}", callback_data="sw:nw:0"),
                            B("🗂 История удалённых/выключенных", callback_data="sw:hist:0"),
                            B("🧬 Клонирование", callback_data="sw:cl:home"),
                            B("📋 Логи", callback_data="sw:lg:0:all"),
                            B("💾 Экспорт/Импорт настроек", callback_data="sw:ex"),
                            B("⚙️ Настройки", callback_data="sw:set"),
                            B("❓ Помощь", callback_data="sw:help"))
    if CBT:
        kb.add(B("🔙 Назад к плагину", callback_data=f"{CBT.EDIT_PLUGIN}:{UUID}:0"))
    return kb


def sellers_screen(offset=0):
    sl = S.data["sellers"]
    items = sorted(sl.items(), key=lambda pair: seller_label(pair[1], pair[0]).casefold())
    offset = normalize_offset(offset, len(items), SELLERS_PAGE_SIZE)
    if not items:
        text = "📋 <b>Мои продавцы</b>\n\nПока никого нет. Нажмите «Добавить продавца»."
    else:
        rows = []
        for i, (u, s) in enumerate(items[offset:offset + SELLERS_PAGE_SIZE], offset + 1):
            what = "все лоты" if s.get("mode") == "all" else f"категорий: {len(s.get('subs', []))}"
            rows.append(f"{i}. {esc(clip_text(seller_label(s, u), 55))} — {what} ({len(s.get('snap', {}))})")
        text = "📋 <b>Мои продавцы</b>\n\n" + "\n".join(rows)
    kb = K(row_width=1).add(B("➕ Добавить продавца", callback_data="sw:sa"))
    if items:
        kb.add(B("🔄 Проверить всех сейчас", callback_data="sw:sna"))
    for u, s in items[offset:offset + SELLERS_PAGE_SIZE]:
        kb.add(B(f"👤 {clip_text(seller_label(s, u), 55)}", callback_data=f"sw:sc:{u}"))
    add_page_nav(kb, offset, len(items), SELLERS_PAGE_SIZE, "sw:sl")
    kb.row(*nav("sw:home"))
    return text, kb


def seller_screen(crd, uid):
    s = S.data["sellers"][uid]
    if s.get("mode") == "all":
        mode = "все лоты"
    else:
        names = [sub_name(crd, i) for i in s.get("subs", [])]
        shown = ", ".join(esc(clip_text(x, 55)) for x in names[:8])
        if len(names) > 8:
            shown += f" и ещё {len(names) - 8}"
        mode = "только: " + (shown or "категория не выбрана")
    action = "Удалять" if s.get("on_missing", "delete") == "delete" else "Выключать"
    label = seller_label(s, uid)
    text = (f"👤 <b>{esc(clip_text(label, 120))}</b>\n\nРежим: {mode}\n"
            f"При пропаже: {action}\nПомню лотов: {len(s.get('snap', {}))}\nПроверял: {ago(s.get('last_ok'))}")
    kb = K(row_width=1).add(B("🔄 Проверить сейчас", callback_data=f"sw:sn:{uid}"),
                            B("🎯 Сменить режим/категории", callback_data=f"sw:sm:{uid}"),
                            B(f"⚙️ При пропаже: {action}", callback_data=f"sw:sp:{uid}"),
                            B("📝 Изменить заметку" if s.get("note") else "📝 Добавить заметку",
                              callback_data=f"sw:ne:{uid}"))
    if s.get("note"):
        kb.add(B("✖️ Удалить заметку", callback_data=f"sw:nc:{uid}"))
    kb.add(B("🗑 Удалить продавца", callback_data=f"sw:sd:{uid}"))
    kb.row(*nav("sw:sl:0"))
    return text, kb


def queue_items_sorted():
    with QUEUE_LOCK:
        return list(S.data["queue"].items())


def new_items_sorted():
    items = queue_items_sorted()
    for _, item in items:
        if not item.get("seller_name"):
            seller = S.data["sellers"].get(str(item.get("u")), {})
            item["seller_name"] = seller.get("name", "Продавец")
    return sorted(items, key=lambda pair: (str(pair[1].get("seller_name", "")).casefold(),
                                          norm(pair[1].get("t", "")), str(pair[0])))


def new_lots_screen(offset=0):
    items = new_items_sorted()
    cfg = S.data["settings"]
    offset = normalize_offset(offset, len(items), NEW_PAGE_SIZE)
    if not items:
        text = ("🆕 <b>Новые лоты (ожидают добавления)</b>\n\n"
                "Список пуст. Когда у отслеживаемых продавцов появятся лоты, которых нет у вас, они будут здесь.")
        return text, K().row(*nav("sw:home"))
    page = items[offset:offset + NEW_PAGE_SIZE]
    if cfg.get("remind_until_done"):
        hint = (f"Напоминаю каждые {fmt_min(cfg['remind_min'])}, пока не добавите сами "
                f"или пока не пропадёт у продавца.\n")
    else:
        hint = (f"Напоминаю о них каждые {fmt_min(cfg['remind_min'])} "
                f"(не больше {cfg['remind_max_count']} раз на лот).\n")
    lines = ["🆕 <b>Новые лоты (ожидают добавления)</b>", hint]
    snoozed_until = 0.0
    for _, item in items:
        try:
            snoozed_until = max(snoozed_until, float(item.get("snooze") or 0))
        except (TypeError, ValueError):
            pass
    if snoozed_until > time.time():
        lines.insert(2, f"😴 Напоминания отложены до {time.strftime('%H:%M', time.localtime(snoozed_until))}\n")
    previous_seller = None
    for _, item in page:
        seller = str(item.get("seller_name", "Продавец"))
        if seller != previous_seller:
            lines.append(f"👤 <b>{esc(clip_text(seller, 40))}</b>")
            previous_seller = seller
        mark = f" ⚠️ <i>{esc(clip_text(item['clone_err'], 40))}</i>" if item.get("clone_err") else ""
        lines.append(f"• {lot_link_line(item, 45)}{mark}")
    if BULK:
        lines.append("\n🚀 Сейчас идёт «Клонировать всё» — прогресс в отдельном сообщении.")
    text = "\n".join(lines)
    kb = K(row_width=1)
    kb.add(B("😴 Отложить всё на 1 час", callback_data="sw:snz"))
    for key, item in page:
        kb.add(B(f"✖️ Убрать «{clip_text(item.get('t', ''), 26)}»",
                 callback_data=f"sw:nd:{sid_of(key)}:{offset}"))
    add_page_nav(kb, offset, len(items), NEW_PAGE_SIZE, "sw:nw")
    kb.add(B("🚀 Клонировать всё", callback_data="sw:cl:all"))
    kb.add(B("🧹 Очистить список", callback_data=f"sw:qc:nw:{offset}"))
    kb.row(*nav("sw:home"))
    return text, kb


def history_screen(offset=0):
    changed = prune_history(save=False)
    if changed:
        S.save()
    items = sorted(S.data.get("history", []), key=lambda x: float(x.get("at", 0)), reverse=True)
    offset = normalize_offset(offset, len(items), HISTORY_PAGE_SIZE)
    days = int(S.data["settings"].get("history_days", 3))
    if not items:
        text = ("🗂 <b>История удалённых/выключенных</b>\n\n"
                f"За последние {days} {plural(days, 'день', 'дня', 'дней')} записей нет.")
    else:
        lines = []
        for item in items[offset:offset + HISTORY_PAGE_SIZE]:
            action = "удалён" if item.get("action") == "deleted" else "выключен"
            lines.append(f"• <b>{esc(clip_text(item.get('t', 'лот'), 55))}</b> — {action} · "
                         f"{local_time(item.get('at'))}")
        text = ("🗂 <b>История удалённых/выключенных</b>\n\n" + "\n".join(lines) +
                f"\n\nХранить: последние {days} {plural(days, 'день', 'дня', 'дней')}.")
    kb = K(row_width=3)
    period_buttons = []
    for value, label in ((1, "24 часа"), (3, "3 дня"), (7, "неделя")):
        mark = "✅ " if value == days else ""
        period_buttons.append(B(mark + label, callback_data=f"sw:hp:{value}"))
    kb.row(*period_buttons)
    add_page_nav(kb, offset, len(items), HISTORY_PAGE_SIZE, "sw:hist")
    kb.row(*nav("sw:home"))
    return text, kb


def settings_screen():
    c = S.data["settings"]
    text = "⚙️ <b>Настройки</b>\n\nНажмите на пункт, чтобы изменить. Действие для уже добавленного продавца задаётся отдельно в его карточке."
    default_action = "Удалять" if c["on_missing"] == "delete" else "Выключать"
    until_done = bool(c.get("remind_until_done"))
    suffix = " (не действует)" if until_done else ""
    kb = K(row_width=1).add(
        B(f"🔎 Проверять продавцов: каждые {fmt_min(c['poll_min'])}", callback_data="sw:pv:poll_min"),
        B(f"🔔 Напоминать: каждые {fmt_min(c['remind_min'])}", callback_data="sw:pv:remind_min"),
        B(f"♾ Напоминать до победного: {'Да' if until_done else 'Нет'}", callback_data="sw:tg:remind_until_done"),
        B(f"🔁 Напоминать не больше: {c['remind_max_count']} раз{suffix}", callback_data="sw:pv:remind_max_count"),
        B(f"⏳ Забыть про лот через: {fmt_min(c['remind_max_age_min'])}{suffix}", callback_data="sw:pv:remind_max_age_min"),
        B(f"⚙️ Действие по умолчанию для новых продавцов: {default_action}", callback_data="sw:tg:on_missing"),
        B(f"📨 Сообщать об удалении/выключении: {'Да' if c['notify_deleted'] else 'Нет'}",
          callback_data="sw:tg:notify_deleted"),
        B(f"⚠️ Ошибки плагина — в чат: {'Да' if c.get('notify_errors', True) else 'Нет'}",
          callback_data="sw:tg:notify_errors"))
    kb.row(*nav("sw:home"))
    return text, kb


def preset_screen(param: str):
    c = S.data["settings"]
    cur = c[param]
    unit = (lambda v: str(v)) if param == "remind_max_count" else fmt_min
    text = f"{TITLES[param]}\n\nСейчас: <b>{unit(cur)}</b>. Выберите значение:"
    btns = [B(("✅ " if v == cur else "") + unit(v), callback_data=f"sw:ps:{param}:{v}") for v in PRESETS[param]]
    kb = K(row_width=3).add(*btns)
    kb.add(B("✏️ Своё значение", callback_data=f"sw:pc:{param}"))
    kb.row(*nav("sw:set"))
    return text, kb


HELP = ("❓ <b>Как это работает</b>\n\n"
        "1️⃣ Вы добавляете продавцов и выбираете все лоты или несколько категорий "
        "(в списке только те категории, где у продавца есть активные лоты; можно искать по слову).\n"
        "2️⃣ Плагин запоминает снимки и проверяет пропажу повторно, прежде чем трогать ваши лоты.\n"
        "3️⃣ Для каждого продавца отдельно задаётся удаление или деактивация ваших аналогов.\n"
        "4️⃣ Новые лоты собираются в один список «🆕 Новые лоты»: там же можно убрать лот, очистить список "
        "или отложить напоминания на час. Ссылка на лот сохраняется, если её отдаёт FunPayAPI.\n"
        "5️⃣ Удалённые/выключенные лоты попадают в историю с ограниченным сроком хранения.\n"
        "6️⃣ «🔄 Проверить сейчас» (в карточке продавца) и «🔄 Проверить всех сейчас» (в «📋 Мои продавцы») "
        "проверяют сразу, по очереди и без спешки; лоты, которых у вас нет, попадают в «🆕 Новые лоты».\n"
        "7️⃣ При ошибке чтения, капче, пустом подозрительном снимке или массовом исчезновении лоты не трогаю.\n"
        "8️⃣ Режим «♾ Напоминать до победного» (в настройках): напоминаю про лот, пока вы не создадите такой же "
        "в том же разделе или пока он не пропадёт у продавца. Лимиты «не больше N раз» и «забыть через» тогда не "
        "действуют; интервал между напоминаниями постепенно растёт (до 8×).\n"
        "9️⃣ «🧬 Клонирование»: можно клонировать лот по ссылке или лоты продавца пачкой. «🤖 Авто-клонирование» "
        "сразу создаёт у вас каждый новый лот отслеживаемых продавцов (только при выключенном тест-режиме); "
        "«🚀 Клонировать всё» в «🆕 Новых лотах» клонирует весь список. Лоты, которые не удалось клонировать, "
        "остаются в списке с пометкой ⚠️.\n"
        "🔟 «📋 Логи» — журнал клонирований, пачек и ошибок плагина (ошибки приходят и в чат, не чаще раза в минуту; "
        "отключается в «⚙️ Настройки»). «💾 Экспорт/Импорт настроек» переносит настройки на другой бот.")


def show_at(bot, chat_id, msg_id, text: str, kb):
    """Редактирует сообщение; если не вышло — отправляет новое."""
    if not msg_id:
        tg_call(bot.send_message, chat_id, text, parse_mode="HTML", reply_markup=kb)
        return
    try:
        bot.edit_message_text(text, chat_id, msg_id, parse_mode="HTML", reply_markup=kb)
    except ApiTelegramException as e:
        if "message is not modified" not in str(e):
            tg_call(bot.send_message, chat_id, text, parse_mode="HTML", reply_markup=kb)
    except Exception:
        tg_call(bot.send_message, chat_id, text, parse_mode="HTML", reply_markup=kb)


def show(bot, c: CallbackQuery, text: str, kb):
    show_at(bot, c.message.chat.id, c.message.id, text, kb)


def confirm_kb(yes: str, no: str, yes_text="✅ Да, уверен") -> K:
    return K().row(B(yes_text, callback_data=yes), B("❌ Отмена", callback_data=no))


def common_cats(crd):
    res = []
    for cat in crd.account.categories:
        subs = [s for s in cat.get_subcategories() if s.is_common]
        if subs:
            res.append((cat, subs))
    return res


# ───────────────────────── Telegram: обработчики ─────────────────────────
# ───────────────────────── Telegram: обработчики клонирования, логов, экспорта/импорта ─────────────────────────
def init_clone(crd, tg, bot, allowed, ans):
    """Обработчики клонирования (роут sw:cl:*), диалоги clone_*, ссылки и команда /clone.
    → (ROUTES-фрагмент, clone_on_text)."""

    def sh(c, text, kb):
        show(bot, c, text, kb)

    def ask(c, ctx: dict, prompt: str):
        ans(c)
        DLG[(c.message.chat.id, c.from_user.id)] = ctx
        r = tg_call(bot.send_message, c.message.chat.id, prompt, parse_mode="HTML",
                    reply_markup=skb.CLEAR_STATE_BTN() if skb else None)
        if r:
            tg.set_state(c.message.chat.id, r.id, c.from_user.id, DLG_STATE)

    def sec_arg(p, i: int) -> str:
        """Раздел, из которого пришла кнопка (необязательный элемент callback_data)."""
        s = p[i] if len(p) > i else ""
        return s if (s in CLONE_SECTIONS or s == "home") else "home"

    def refresh(c, sec: str):
        sh(c, *clone_section_screen(sec))

    def crd_ready() -> bool:
        try:
            return bool(crd.account.is_initiated)
        except Exception:
            return False

    def int_at(p, i: int, default: int = 0) -> int:
        try:
            return int(p[i])
        except (IndexError, TypeError, ValueError):
            return default

    def seller_id_arg(p):
        try:
            return int(p[0])
        except (IndexError, TypeError, ValueError):
            return None

    # ── меню и настройки ──
    def r_home(c, p=()):
        ans(c)
        sh(c, clone_menu_text(), clone_menu_kb())

    def r_section(c, p):
        sec = p[0] if p else "home"
        if sec == "home":
            return r_home(c)
        if sec not in CLONE_SECTIONS:
            return ans(c, "Раздел не найден. Откройте меню заново.", True)
        ans(c)
        refresh(c, sec)

    def toggle(c, key: str, sec: str, confirmed: bool = False):
        if key not in ("auto_clone", "test_mode", "skip_duplicates", "notify_clone_test"):
            return ans(c, "Неизвестная настройка.", True)
        cur = bool(clone_snapshot()[key])
        if key == "test_mode" and cur and not confirmed:       # выключение тест-режима — только с подтверждением
            ans(c)
            return sh(c, "🔴 <b>Выключить тест-режим?</b>\n\nЛоты будут создаваться на вашем аккаунте по-настоящему. "
                         "Если включено авто-клонирование, оно тоже начнёт реально создавать лоты.",
                      confirm_kb(f"sw:cl:tgy:test_mode:{sec}", f"sw:cl:sec:{sec}", "✅ Да, выключить тест"))
        clone_set(key, not cur)
        ans(c, "✅ Готово")
        refresh(c, sec)

    def r_test(c, p):                                          # sw:cl:tm:<раздел>
        toggle(c, "test_mode", sec_arg(p, 0))

    def r_tg(c, p):                                            # sw:cl:tg:<настройка>[:<раздел>]
        toggle(c, p[0], sec_arg(p, 1))

    def r_tg_yes(c, p):                                        # sw:cl:tgy:<настройка>[:<раздел>]
        toggle(c, p[0], sec_arg(p, 1), confirmed=True)

    def r_dups(c, p):
        toggle(c, "skip_duplicates", sec_arg(p, 0))

    def r_cycle(c, p):
        opts = CYCLES[p[0]]
        cur = clone_snapshot()[p[0]]
        clone_set(p[0], opts[(opts.index(cur) + 1) % len(opts)] if cur in opts else opts[0])
        ans(c, "✅ Готово")
        refresh(c, sec_arg(p, 1))

    def r_go(c, p):
        ask(c, {"kind": "clone_link", "section": sec_arg(p, 0)},
            "🔗 Пришлите ссылку на лот: <code>https://funpay.com/lots/offer?id=83609577</code>")

    def r_num(c, p):
        names = {"price_percent": "процент наценки (например 10 = +10%, можно -5)",
                 "price_fixed": "фиксированную наценку (например 5 = +5, можно -2)",
                 "default_amount": "количество по умолчанию (целое число ≥ 1)"}
        ask(c, {"kind": "clone_num", "param": p[0], "section": sec_arg(p, 1)}, f"✏️ Пришлите {names[p[0]]}.")

    def r_text(c, p):
        names = {"secrets_template": "шаблон secrets для автовыдачи (одна строка = один товар)",
                 "en_title_override": "ручное EN-название (латиницей)",
                 "en_desc_override": "ручное EN-описание (латиницей)"}
        ask(c, {"kind": "clone_text", "param": p[0], "section": sec_arg(p, 1)},
            f"✏️ Пришлите {names[p[0]]}.\nОтправьте «-», чтобы очистить.")

    def r_json(c, p):
        ex = {"defaults": '{"fields[platform]": "PC", "fields[level]": "1"}',
              "en_dictionary": '{"интернот": "Intern", "исследование": "Research"}'}[p[0]]
        ask(c, {"kind": "clone_json", "param": p[0], "section": sec_arg(p, 1)},
            f"✏️ Пришлите JSON-объект, например:\n<code>{esc(ex)}</code>\nОтправьте «-», чтобы очистить.")

    def r_help(c, p):
        ans(c)
        sh(c, CLONE_HELP, K().row(B("⬅️ Назад", callback_data="sw:cl:home"), B("🏠 В главное меню", callback_data="sw:home")))

    # ── очередь авто-клонирования ──
    def r_queue_clear_ask(c, p):
        ans(c)
        n = sum(1 for e in S.data["clone_queue"].values() if e.get("source", "auto") == "auto")
        sh(c, f"🧹 Убрать из очереди авто-клонирования {n} {plural(n, 'лот', 'лота', 'лотов')}?\n\n"
              f"Лоты останутся в «Новых лотах», просто не будут клонироваться автоматически.",
           confirm_kb("sw:cl:cqy", "sw:cl:home", "✅ Да, очистить"))

    def r_queue_clear(c, p):
        with QUEUE_LOCK:
            for lid in [k for k, e in S.data["clone_queue"].items() if e.get("source", "auto") == "auto"]:
                S.data["clone_queue"].pop(lid, None)
        S.save()
        ans(c, "✅ Очередь очищена")
        r_home(c)

    # ── логи (детали, список, выгрузка, очистка) ──
    def r_log(c, p):                                           # sw:cl:lg:<sid>:<offset|r>[:<фильтр>]
        sid = p[0] if p else ""
        extra = p[1] if len(p) > 1 else ""
        flt = p[2] if len(p) > 2 else "all"
        ans(c)
        text, kb = clone_log_detail_screen(find_log_row(sid), int(extra) if extra.isdigit() else 0, flt)
        if extra == "r":                                       # пришли из отчёта — не заменяем сам отчёт
            tg_call(bot.send_message, c.message.chat.id, text, parse_mode="HTML", reply_markup=kb)
        else:
            sh(c, text, kb)

    def r_log_list(c, p):                                      # sw:cl:lgl:<offset>[:<фильтр>]
        ans(c)
        sh(c, *clone_logs_screen(int(p[0]) if p and p[0].isdigit() else 0, p[1] if len(p) > 1 else "all"))

    def r_log_export(c, p):                                    # sw:cl:lgx:last | err | s:<sid> | b:<sid>
        arg = p[0] if p else ""
        chat = c.message.chat.id
        ans(c, "⏳ Готовлю файл…")
        if arg in ("last", "err"):
            export_zip(bot, chat, arg)
        elif arg in ("s", "b"):
            row = find_log_row(p[1]) if len(p) > 1 else None
            if row is None:
                return tg_call(bot.send_message, chat, "⚠️ Запись не найдена: её могла удалить ротация или очистка логов.")
            if arg == "b":
                export_batch(bot, chat, row.get("file"))
            else:
                export_single(bot, chat, row.get("file"))
        else:
            raise KeyError(arg)

    def r_log_clear(c, p):
        ans(c)
        total = len(read_index())
        sh(c, f"🧹 <b>Очистить все логи?</b>\n\nБудет удалено записей: {total} (клонирования, пачки, ошибки). "
              f"Это действие нельзя отменить.",
           confirm_kb("sw:cl:lgd", "sw:lg:0:all", "✅ Да, удалить все логи"))

    def r_log_clear_do(c, p):
        if CLONE_LOCK.locked() or BATCH_LOCK.locked() or BULK:
            return ans(c, "Сейчас идёт клонирование — повторите чуть позже.", True)
        n = clear_logs()
        ans(c, f"✅ Удалено логов: {n}")
        sh(c, *clone_logs_screen(0, "all"))

    # ── клонирование по продавцу ──
    def r_sell(c, p):
        ask(c, {"kind": "clone_seller_link", "section": "home"},
            "👥 Пришлите ссылку на профиль продавца: <code>https://funpay.com/users/123456/</code>")

    def sv_show(c, sid: int, page: int):
        sh(c, *clone_sv_screen(sid, c.message.chat.id, c.from_user.id, page))

    def r_sv(c, p):
        sid = seller_id_arg(p)
        if sid is None:
            return ans(c, "Кнопка устарела. Откройте меню заново.", True)
        ans(c)
        sv_show(c, sid, int_at(p, 1))

    def r_svl(c, p):                                           # sw:cl:svl:<seller>:<offset> (offset кратен SV_PAGE)
        sid = seller_id_arg(p)
        if sid is None:
            return ans(c, "Кнопка устарела. Откройте меню заново.", True)
        ans(c)
        sv_show(c, sid, max(0, int_at(p, 1)) // SV_PAGE)

    def r_svt(c, p):                                           # sw:cl:svt:<seller>:<cat>:<page>
        sid = seller_id_arg(p)
        ent = SELLER_LOTS_CACHE.get(sid) if sid is not None else None
        if not ent:
            ans(c)
            return sh(c, *clone_sv_expired_screen())
        nid = int_at(p, 1, -1)
        if nid in ent["data"]:
            clone_sv_toggle(clone_sv_key(c.message.chat.id, c.from_user.id, sid), nid)
        ans(c)
        sv_show(c, sid, int_at(p, 2))

    def r_sva(c, p):
        sid = seller_id_arg(p)
        ent = SELLER_LOTS_CACHE.get(sid) if sid is not None else None
        if not ent:
            ans(c)
            return sh(c, *clone_sv_expired_screen())
        clone_sv_set(clone_sv_key(c.message.chat.id, c.from_user.id, sid), ent["data"].keys())
        ans(c, "✅ Выбраны все категории")
        sv_show(c, sid, 0)

    def r_svr(c, p):
        sid = seller_id_arg(p)
        if sid is None:
            return ans(c, "Кнопка устарела. Откройте меню заново.", True)
        clone_sv_clear(clone_sv_key(c.message.chat.id, c.from_user.id, sid))
        ans(c, "Выбор снят")
        sv_show(c, sid, 0)

    def r_svx(c, p):
        sid = seller_id_arg(p)
        ent = SELLER_LOTS_CACHE.get(sid) if sid is not None else None
        if not ent:
            ans(c)
            return sh(c, *clone_sv_expired_screen())
        sel = clone_sv_selected(clone_sv_key(c.message.chat.id, c.from_user.id, sid)) & set(ent["data"])
        if not sel:
            return ans(c, "Отметьте хотя бы одну категорию.", True)
        ans(c)
        sh(c, *clone_sv_confirm_screen(sid, c.message.chat.id, c.from_user.id))

    def r_svy(c, p):
        sid = seller_id_arg(p)
        ent = SELLER_LOTS_CACHE.get(sid) if sid is not None else None
        if not ent:
            ans(c)
            return sh(c, *clone_sv_expired_screen())
        key = clone_sv_key(c.message.chat.id, c.from_user.id, sid)
        order = clone_sv_order(ent["data"])
        sel = clone_sv_selected(key) & set(order)
        if not sel:
            return ans(c, "Ничего не выбрано.", True)
        if not start_batch(crd, bot, c.message.chat.id, sid, nodes=[n for n in order if n in sel]):
            return ans(c, "Уже идёт другая пачка — дождитесь её окончания.", True)
        clone_sv_clear(key)
        ans(c, "⏳ Запускаю…")
        sh(c, "▶️ Пачка запущена. Прогресс — в одном сообщении ниже (его можно отменить кнопкой «⏹ Отменить»).",
           home_only_kb())

    def r_bch(c, p):                                           # sw:cl:bch:<sid_of(ключ)> — продолжить прерванную пачку
        sid = p[0] if p else ""
        key = next((k for k in pending_load() if sid_of(k) == sid), None)
        entry = pending_get(key) if key else None
        if entry is None:
            return ans(c, "Продолжать нечего: пачка уже продолжена, завершена или запись удалена.", True)
        if not start_batch(crd, bot, c.message.chat.id, entry["seller_id"], pending=entry, pending_key=key):
            return ans(c, "Уже идёт другая пачка — дождитесь её окончания.", True)
        ans(c, "⏳ Продолжаю…")

    def r_opts(c, p):                                          # sw:cl:opx:<sid лога> — все варианты полей из ошибки операции
        row = find_log_row(p[0]) if p else None
        ev = None
        try:
            ev = read_log_events(row.get("file")) if row and row.get("kind") != "batch" else None
        except Exception:
            clog_exc("Clone: не удалось прочитать лог для «Все варианты»")
        err = _last(ev, "error") if ev else None
        dets = [d for d in ((err or {}).get("details") or []) if isinstance(d, dict) and d.get("options")]
        if not dets:
            return ans(c, "Вариантов нет: лог удалён ротацией или в нём нет списков.", True)
        ans(c)
        for text in format_all_options(dets):
            tg_call(bot.send_message, c.message.chat.id, text, parse_mode="HTML")

    def r_cancel(c, p=()):                                     # sw:cl:cancel — одиночное клонирование, пачка или «Клонировать всё»
        with CANCEL_LOCK:
            bulk_on = bool(BULK)
            if not (CLONE_LOCK.locked() or BATCH_LOCK.locked() or bulk_on):
                CANCEL_EVENT.clear()                           # на случай «залипшего» флага при свободных блокировках
                msg, alert = "Нечего отменять", True
            elif CANCEL_EVENT.is_set() or (bulk_on and BULK.get("cancelled")):
                msg, alert = "Уже отменяю…", False
            else:
                if bulk_on:
                    BULK["cancelled"] = True
                CANCEL_EVENT.set()
                msg, alert = "⏹ Отмена запрошена, завершаю текущий шаг…", True
        ans(c, msg, alert)
        if bulk_on:
            QUEUE_WAKE.set()

    # ── «🚀 Клонировать всё» из «Новых лотов» ──
    def r_all(c, p):                                           # sw:cl:all — подтверждение
        n = len(S.data["queue"])
        if not n:
            return ans(c, "Список «Новые лоты» пуст.", True)
        ans(c)
        mode = "🧪 тест (лоты не создаются)" if clone_snapshot()["test_mode"] else "🔴 боевой"
        sh(c, f"🚀 <b>Клонировать все {n} {plural(n, 'лот', 'лота', 'лотов')}?</b>\n\nРежим: {mode}.\n"
              f"Лоты, которые не удастся клонировать, останутся в списке с ошибкой в логе. "
              f"Если у вас уже есть активный аналог, лот будет пропущен.",
           K().row(B("✅ Да, запустить", callback_data="sw:cl:all_yes"), B("❌ Отмена", callback_data="sw:nw:0")))

    def r_all_yes(c, p):
        if not crd_ready():
            return ans(c, "Cardinal ещё подключается к FunPay. Попробуйте через минуту.", True)
        started, msg = start_bulk(crd, bot, c.message.chat.id)
        if not started:
            return ans(c, msg, True)
        ans(c, "⏳ Запускаю…")
        sh(c, "▶️ Клонирование запущено. Прогресс — в одном сообщении ниже (его можно отменить кнопкой «⏹ Отменить»).",
           K().row(B("🆕 Новые лоты", callback_data="sw:nw:0")))

    CL_ROUTES = {"home": r_home, "sec": r_section, "tm": r_test, "tg": r_tg, "tgy": r_tg_yes, "sd": r_dups,
                 "cy": r_cycle, "go": r_go, "nm": r_num, "tx": r_text, "js": r_json, "help": r_help,
                 "cqc": r_queue_clear_ask, "cqy": r_queue_clear,
                 "lg": r_log, "lgl": r_log_list, "lgx": r_log_export, "lgc": r_log_clear, "lgd": r_log_clear_do,
                 "sell": r_sell, "sv": r_sv, "svt": r_svt, "sva": r_sva, "svr": r_svr, "svx": r_svx, "svy": r_svy,
                 "svl": r_svl, "bch": r_bch, "opx": r_opts, "cancel": r_cancel, "all": r_all, "all_yes": r_all_yes}

    def r_clone(c, p):                                         # ROUTES["cl"]: sw:cl:<подтип>:<аргументы…>
        CL_ROUTES[p[0] if p else "home"](c, p[1:])

    # ── диалоги и ссылки ──
    def done(m: Message, ctx: dict, text: str):
        """Ответ на сохранение настройки + возврат в раздел, где пользователь был."""
        bot.reply_to(m, text)
        sec = ctx.get("section")
        if sec in CLONE_SECTIONS or sec == "home":
            t, k = clone_section_screen(sec)
            tg_call(bot.send_message, m.chat.id, t, parse_mode="HTML", reply_markup=k)

    def open_link(m: Message, text: str):
        mt = re.search(r"https?://[^\s<>\"']+", text or "")
        if not mt:
            return bot.reply_to(m, "❌ Не вижу ссылки. Пример: https://funpay.com/lots/offer?id=83609577 "
                                   "или https://funpay.com/users/123456/")
        url = mt.group(0)
        try:
            seller_id = parse_seller_url(url)                  # None → ссылка на лот
            if seller_id is None:
                parse_offer_url(url)
        except CloneError as e:
            return tg_call(bot.send_message, m.chat.id, clone_report_fail(e), parse_mode="HTML")
        if seller_id is not None:
            return start_seller_view(crd, bot, m.chat.id, m.from_user.id, seller_id)
        start_clone(crd, bot, m.chat.id, url)

    def clone_on_text(m: Message, ctx: dict, raw: str):
        kind, param = ctx["kind"], ctx.get("param")
        if kind in ("clone_link", "clone_seller_link"):
            return open_link(m, raw)
        if kind == "clone_num":
            val = to_float(raw, float("nan"))
            if not math.isfinite(val) or param not in ("price_percent", "price_fixed", "default_amount"):
                return bot.reply_to(m, "❌ Нужно число. Откройте «🧬 Клонирование» и попробуйте снова.")
            if param == "default_amount":
                if val < 1 or val != int(val):
                    return bot.reply_to(m, "❌ Нужно целое число ≥ 1.")
                val = int(val)
            elif abs(val) > 100000:
                return bot.reply_to(m, "❌ Слишком большое значение.")
            clone_set(param, val)
            return done(m, ctx, "✅ Сохранил.")
        if kind == "clone_text":
            if param not in ("secrets_template", "en_title_override", "en_desc_override"):
                return bot.reply_to(m, "❌ Неизвестная настройка.")
            val = "" if raw == "-" else (m.text or "").replace("\r", "").strip()
            if param in ("en_title_override", "en_desc_override") and CYR.search(val):
                return bot.reply_to(m, f"❌ В EN-тексте кириллица: «{esc(find_cyrillic(val))}». Не сохранил.")
            clone_set(param, val)
            return done(m, ctx, "✅ Сохранил.")
        if kind == "clone_json":
            if param not in ("defaults", "en_dictionary"):
                return bot.reply_to(m, "❌ Неизвестная настройка.")
            if raw == "-":
                clone_set(param, {})
                return done(m, ctx, "✅ Очистил.")
            try:
                obj = json.loads(raw)
                if not isinstance(obj, dict):
                    raise ValueError("нужен объект {…}")
                obj = {str(k): str(v) for k, v in obj.items()}
            except Exception as e:
                return bot.reply_to(m, f"❌ Не JSON-объект: {esc(e)}")
            if param == "en_dictionary":
                bad = [k for k, v in obj.items() if CYR.search(v)]
                if bad:
                    return bot.reply_to(m, f"❌ В EN-значении кириллица (ключ «{esc(bad[0])}»). Не сохранил.")
            clone_set(param, obj)
            return done(m, ctx, f"✅ Сохранил ({len(obj)} шт.).")
        if kind == "clone_import":
            return bot.reply_to(m, "❌ Нужен файл .json (отправьте его документом). "
                                   "Откройте «💾 Экспорт/Импорт настроек» и повторите.")

    def on_link(m: Message):
        if not allowed(m.from_user.id) or (m.chat.id, m.from_user.id) in DLG:
            return
        open_link(m, m.text or "")

    def cmd_clone(m: Message):
        if not allowed(m.from_user.id):
            return
        parts = (m.text or "").split(maxsplit=1)
        if len(parts) > 1:
            return open_link(m, parts[1])
        tg_call(bot.send_message, m.chat.id, clone_menu_text(), parse_mode="HTML", reply_markup=clone_menu_kb())

    tg.msg_handler(cmd_clone, commands=["clone"])
    tg.msg_handler(on_link, func=lambda m: bool(m.text) and "funpay.com" in m.text
                   and ("lots/offer" in m.text or "/users/" in m.text) and not m.text.startswith("/"))
    return {"cl": r_clone}, clone_on_text


def init_extras(crd, tg, bot, allowed, ans):
    """«📋 Логи» (sw:lg:*) и «💾 Экспорт/Импорт настроек» (sw:ex:*) + приём файла импорта. → (ROUTES-фрагмент)."""

    def sh(c, text, kb):
        show(bot, c, text, kb)

    def r_logs(c, p):                                          # sw:lg:<offset>:<all|err|clone|batch>
        ans(c)
        off = int(p[0]) if p and p[0].isdigit() else 0
        sh(c, *clone_logs_screen(off, p[1] if len(p) > 1 else "all"))

    def drop_import(key):
        IMPORT_PENDING.pop(key, None)
        if (DLG.get(key) or {}).get("kind") == "clone_import":
            DLG.pop(key, None)

    def r_ex(c, p):                                            # sw:ex[:save|tgl:<секция>|gen|imp|apply|cancel]
        sub = p[0] if p else ""
        key = (c.message.chat.id, c.from_user.id)
        if sub == "":
            ans(c)
            return sh(c, *export_screen())
        if sub == "save":
            ans(c)
            sel = EXPORT_SEL.setdefault(key, set(EXPORT_DEFAULT_SEL))
            return sh(c, *export_form_screen(sel))
        if sub == "tgl":
            sec = p[1] if len(p) > 1 else ""
            if sec not in EXPORT_SECTIONS:
                return ans(c, "Неизвестный раздел.", True)
            sel = EXPORT_SEL.setdefault(key, set(EXPORT_DEFAULT_SEL))
            sel.symmetric_difference_update({sec})
            ans(c)
            return sh(c, *export_form_screen(sel))
        if sub == "gen":
            sel = EXPORT_SEL.get(key) or set(EXPORT_DEFAULT_SEL)
            if not sel:
                return ans(c, "Отметьте хотя бы один раздел.", True)
            if not EXPORT_LOCK.acquire(blocking=False):
                return ans(c, "⏳ Уже готовлю файл — подождите немного.", True)
            ans(c, "⏳ Готовлю файл…")
            try:
                payload = build_export(sel)
                os.makedirs(EXPORT_DIR, exist_ok=True)
                _clean_export()
                path = os.path.join(EXPORT_DIR, f"sellerwatch_export_{time.strftime('%Y%m%d_%H%M%S')}.json")
                with open(path, "w", encoding="utf-8") as f:
                    json.dump(payload, f, ensure_ascii=False, indent=1)
                caption = "Настройки SellerWatch: " + ", ".join(EXPORT_TITLES[s] for s in EXPORT_SECTIONS if s in sel)
                if not send_doc(bot, c.message.chat.id, path, clip(caption, 900)):
                    tg_call(bot.send_message, c.message.chat.id, "❌ Не удалось отправить файл (подробности в логе Cardinal).")
            except Exception as e:
                logger.error("SellerWatch: не удалось сформировать файл экспорта.")
                logger.debug("TRACEBACK", exc_info=True)
                log_error("seller_watch", f"экспорт настроек: {e!r}", step="export", tb=traceback.format_exc())
                tg_call(bot.send_message, c.message.chat.id, "❌ Не удалось сформировать файл — подробности в логе Cardinal.")
            finally:
                _clean_export()
                EXPORT_LOCK.release()
            return
        if sub == "imp":
            ans(c)
            drop_import(key)
            DLG[key] = {"kind": "clone_import"}
            r = tg_call(bot.send_message, c.message.chat.id,
                        "📥 Пришлите файл настроек (<code>sellerwatch_export_….json</code>) документом.\n\n"
                        "⚠️ Ничего не будет применено, пока вы не подтвердите.", parse_mode="HTML",
                        reply_markup=skb.CLEAR_STATE_BTN() if skb else None)
            if r:
                tg.set_state(c.message.chat.id, r.id, c.from_user.id, DLG_STATE)
            return
        if sub == "apply":
            pend = IMPORT_PENDING.pop(key, None)
            if not pend or time.time() - pend["at"] > IMPORT_TTL:
                return ans(c, "Нет данных для применения или они устарели. Загрузите файл заново.", True)
            ans(c, "⏳ Применяю…")
            try:
                done = apply_import(pend["ok"], c.message.chat.id)
            except RuntimeError as e:
                IMPORT_PENDING[key] = pend                      # можно нажать ещё раз
                return ans(c, str(e), True)
            except Exception as e:
                logger.error("SellerWatch: не удалось применить импорт.")
                logger.debug("TRACEBACK", exc_info=True)
                log_error("seller_watch", f"импорт настроек: {e!r}", step="import_apply", tb=traceback.format_exc())
                return tg_call(bot.send_message, c.message.chat.id, "❌ Импорт не применён — подробности в логе Cardinal.")
            return sh(c, "✅ <b>Импорт выполнен</b>\n\n" + "\n".join(esc(x) for x in done),
                      K(row_width=1).add(B("🏠 В главное меню", callback_data="sw:home")))
        if sub == "cancel":
            drop_import(key)
            try:
                tg.clear_state(c.message.chat.id, c.from_user.id, True)
            except Exception:
                logger.debug("TRACEBACK", exc_info=True)
            ans(c, "👌 Отменено")
            return sh(c, *export_screen())
        raise KeyError(sub)

    def on_document(m: Message):
        if not allowed(m.from_user.id):
            return
        key = (m.chat.id, m.from_user.id)
        ctx = DLG.get(key)
        if not ctx or ctx.get("kind") != "clone_import":
            return
        DLG.pop(key, None)
        try:
            tg.clear_state(m.chat.id, m.from_user.id, True)
        except Exception:
            logger.debug("TRACEBACK", exc_info=True)
        doc = m.document
        name = str(getattr(doc, "file_name", "") or "")
        if not name.lower().endswith(".json"):
            return bot.reply_to(m, "❌ Нужен файл .json. Откройте «📥 Загрузить настройки» и повторите.")
        if int(getattr(doc, "file_size", 0) or 0) > EXPORT_MAX_BYTES:
            return bot.reply_to(m, f"❌ Файл слишком большой (максимум {EXPORT_MAX_BYTES // 1024 // 1024} МБ).")
        try:
            info = bot.get_file(doc.file_id)
            raw = bot.download_file(info.file_path)
            payload = json.loads(raw.decode("utf-8-sig"))
            ok, notes, warns = validate_import(payload)
        except ValueError as e:                                # в т. ч. JSONDecodeError / UnicodeDecodeError
            return bot.reply_to(m, f"❌ Не удалось прочитать файл: {esc(clip(str(e), 300))}")
        except Exception as e:
            logger.error("SellerWatch: не удалось скачать/прочитать файл импорта.")
            logger.debug("TRACEBACK", exc_info=True)
            log_error("seller_watch", f"импорт настроек (чтение файла): {e!r}", step="import_read", tb=traceback.format_exc())
            return bot.reply_to(m, "❌ Не удалось скачать файл — подробности в логе Cardinal.")
        for k in [k for k, v in IMPORT_PENDING.items() if time.time() - v["at"] > IMPORT_TTL]:
            IMPORT_PENDING.pop(k, None)
        IMPORT_PENDING[key] = {"ok": ok, "at": time.time(), "warn": warns}
        text, kb = import_preview(ok, notes, warns)
        tg_call(bot.send_message, m.chat.id, text, parse_mode="HTML", reply_markup=kb)

    tg.msg_handler(on_document, content_types=["document"],
                   func=lambda m: tg.check_state(m.chat.id, m.from_user.id, DLG_STATE))
    return {"lg": r_logs, "ex": r_ex}


def init(crd: "Cardinal", *args):
    global S, CRD
    S = Store()
    CRD = crd
    tg = crd.telegram
    if tg is None:
        logger.info("SellerWatch: Telegram выключен — плагин не нужен.")
        return
    bot = tg.bot

    def allowed(uid) -> bool:
        return uid in getattr(tg, "authorized_users", {})

    def remember_chat(chat_id):
        if chat_id not in S.data["settings"]["chats"]:
            S.data["settings"]["chats"].append(chat_id)
            S.save()

    def ans(c, text=None, alert=False):
        tg_call(bot.answer_callback_query, c.id, text, show_alert=alert)

    def draft_key(c, uid):
        return (str(uid), c.message.chat.id, c.from_user.id)

    def get_draft(c, uid):
        with CATEGORY_DRAFT_LOCK:
            return set(CATEGORY_DRAFTS.get(draft_key(c, uid), set()))

    def set_draft(c, uid, subs):
        with CATEGORY_DRAFT_LOCK:
            CATEGORY_DRAFTS[draft_key(c, uid)] = {int(x) for x in subs}

    def clear_draft(c, uid):
        with CATEGORY_DRAFT_LOCK:
            CATEGORY_DRAFTS.pop(draft_key(c, uid), None)
        clear_view(draft_key(c, uid))

    def get_draft_for_key(key):
        with CATEGORY_DRAFT_LOCK:
            return set(CATEGORY_DRAFTS.get(key, set()))

    # ---- один роутер на все кнопки sw:* ----
    def router(c: CallbackQuery):
        if not allowed(c.from_user.id):
            return ans(c, "Нет доступа", True)
        remember_chat(c.message.chat.id)
        p = c.data.split(":")
        a = p[1]
        try:
            ROUTES[a](c, p[2:])
        except KeyError:
            ans(c, "Эта кнопка устарела. Откройте меню заново.", True)
        except Exception as e:
            logger.error(f"SellerWatch: ошибка в кнопке {c.data}")
            logger.debug("TRACEBACK", exc_info=True)
            log_error("seller_watch", f"ошибка в кнопке {c.data[:40]}: {e!r}", step=f"cb:{c.data[:40]}",
                      tb=traceback.format_exc())
            ans(c, "Не получилось, подробности в логе.", True)

    def r_home(c, p):
        ans(c)
        show(bot, c, home_text(), home_kb())

    def r_sellers(c, p):
        ans(c)
        off = int(p[0]) if p else 0
        show(bot, c, *sellers_screen(off))

    def r_card(c, p):
        ans(c)
        if p[0] not in S.data["sellers"]:
            return show(bot, c, *sellers_screen())
        show(bot, c, *seller_screen(crd, p[0]))

    def r_add(c, p):
        ans(c)
        DLG[(c.message.chat.id, c.from_user.id)] = {"kind": "seller"}
        r = tg_call(bot.send_message, c.message.chat.id,
                    "➕ Пришлите ссылку на профиль продавца или его номер.\n\n"
                    "Например: <code>https://funpay.com/users/1234567/</code> или <code>1234567</code>\n\n"
                    "ℹ️ По нику найти продавца не получится — FunPay такого поиска не даёт. "
                    "Откройте его профиль и скопируйте ссылку из адресной строки.",
                    parse_mode="HTML", reply_markup=skb.CLEAR_STATE_BTN() if skb else None)
        if r:
            tg.set_state(c.message.chat.id, r.id, c.from_user.id, DLG_STATE)

    def r_mode(c, p):                                  # sw:sm:<uid> → выбор режима
        ans(c)
        uid = p[0]
        kb = K(row_width=1).add(B("📦 Все лоты", callback_data=f"sw:ma:{uid}"),
                                B("🎯 Выбрать категории (одну или несколько)", callback_data=f"sw:mc:{uid}"))
        kb.row(*nav(f"sw:sc:{uid}"))
        show(bot, c, f"Что отслеживать у «{esc(clip_text(seller_label(S.data['sellers'][uid], uid), 100))}»?\n\n"
                     f"⚠️ После подтверждённой смены режима я запомню лоты заново. Удалять/выключать при этом не буду.", kb)

    def reset_snapshot(s):
        s.update(base=False, snap={}, miss={}, todo={}, pend=None, asked=False, next_at=time.time() + 5)

    def r_mode_all(c, p):
        uid = p[0]
        s = S.data["sellers"].get(uid)
        if not s:
            return ans(c, "Продавца уже нет в списке.", True)
        s.update(mode="all", subs=[])
        reset_snapshot(s)
        clear_draft(c, uid)
        S.save()
        ans(c, "✅ Готово: слежу за всеми лотами")
        show(bot, c, *seller_screen(crd, uid))

    def game_picker(uid, page, key):
        s = S.data["sellers"].get(uid, {})
        counts = seller_cats(s)
        view = get_view(key)
        draft = get_draft_for_key(key)
        cats = filter_categories(common_cats(crd), counts, draft, view)
        page = normalize_offset(page, len(cats), CATEGORY_PAGE_SIZE)
        query = view.get("q", "")
        show_all = bool(view.get("all")) or counts is None
        lines = ["🎮 <b>Выберите игру/категорию</b>",
                 "Показаны все категории сайта." if show_all
                 else "Показаны только категории, где у продавца есть активные лоты."]
        if query:
            lines.append(f"🔍 Поиск: «{esc(clip_text(query, MAX_SEARCH_LENGTH))}»")
        lines.append(f"Выбрано разделов: {len(draft)}. Выбор сохраняется при перелистывании.")
        if not cats:
            if query:
                lines.append("\n😕 По этому слову ничего не нашлось. Нажмите «Сбросить поиск» или введите другое слово.")
            elif not show_all:
                lines.append("\n😕 Сейчас у продавца нет активных лотов в известных разделах. "
                             "Можно показать все категории сайта.")
            else:
                lines.append("\n😕 Категорий нет.")
        kb = K(row_width=1)
        for cat, subs in cats[page:page + CATEGORY_PAGE_SIZE]:
            total = sum(n for _sc, n in subs if n)
            chosen = any(int(sc.id) in draft for sc, _n in subs)
            label = ("✅ " if chosen else "") + clip_text(cat.name, 36) + (f" · {total}" if total else "")
            kb.add(B(label, callback_data=f"sw:gp:{uid}:{cat.id}:{page}:0"))
        add_page_nav(kb, page, len(cats), CATEGORY_PAGE_SIZE, f"sw:mc:{uid}")
        if query:
            kb.add(B("🔍 Другое слово", callback_data=f"sw:cs:{uid}"),
                   B("✖️ Сбросить поиск", callback_data=f"sw:cx:{uid}"))
        else:
            kb.add(B("🔍 Поиск по слову", callback_data=f"sw:cs:{uid}"))
        if counts is not None:
            kb.add(B("🎯 Только категории продавца" if view.get("all") else "📚 Показать все категории сайта",
                     callback_data=f"sw:ca:{uid}"))
        kb.add(B("✅ Готово", callback_data=f"sw:gd:{uid}"))
        kb.row(*nav(f"sw:sc:{uid}"))
        return "\n".join(lines), kb

    def load_cats_and_show(uid, key, chat_id, msg_id, page):
        """Фоновая загрузка списка категорий продавца: один запрос профиля через THROTTLE."""
        err = None
        try:
            err = refresh_seller_cats(crd, uid)
        except Exception as e:
            logger.error(f"SellerWatch: не удалось загрузить категории продавца {uid}.")
            logger.debug("TRACEBACK", exc_info=True)
            log_error("seller_watch", f"не удалось загрузить категории: {e!r}", uid=uid, step="load_cats",
                      tb=traceback.format_exc(), level="warn")
            err = FetchError("transient", "ошибка загрузки")
        finally:
            with CATS_LOADING_LOCK:
                CATS_LOADING.discard(uid)
        if err is not None:
            kb = K(row_width=1).add(B("🔁 Попробовать снова", callback_data=f"sw:mc:{uid}:0"),
                                    B("📚 Показать все категории сайта", callback_data=f"sw:ca:{uid}"))
            kb.row(*nav(f"sw:sc:{uid}"))
            text = (f"⚠️ Не смог получить список категорий продавца ({esc(human_err(err))}). "
                    f"Можно попробовать снова или выбрать из всех категорий сайта.")
        else:
            text, kb = game_picker(uid, page, key)
        show_at(bot, chat_id, msg_id, text, kb)

    def r_mode_cat(c, p):                              # sw:mc:<uid>[:page]
        uid = p[0]
        s = S.data["sellers"].get(uid)
        if not s:
            return ans(c, "Продавца уже нет в списке.", True)
        key = draft_key(c, uid)
        if len(p) == 1:
            initial = subs_set(s) if s.get("mode") == "cat" else set()
            set_draft(c, uid, initial)
            clear_view(key)
        page = int(p[1]) if len(p) > 1 else 0
        if seller_cats(s) is None and not get_view(key).get("all"):
            with CATS_LOADING_LOCK:
                busy = uid in CATS_LOADING
                if not busy:
                    CATS_LOADING.add(uid)
            if busy:
                return ans(c, "⏳ Уже загружаю, секунду…")
            ans(c)
            show(bot, c, "⏳ Смотрю, в каких категориях у продавца есть активные лоты…",
                 K().row(*nav(f"sw:sc:{uid}")))
            try:
                threading.Thread(target=load_cats_and_show,
                                 args=(uid, key, c.message.chat.id, c.message.id, page), daemon=True).start()
            except Exception:
                with CATS_LOADING_LOCK:
                    CATS_LOADING.discard(uid)
                raise
            return
        ans(c)
        show(bot, c, *game_picker(uid, page, key))

    def r_cat_all(c, p):                               # sw:ca:<uid> — «все категории» ↔ «только продавца»
        uid = p[0]
        s = S.data["sellers"].get(uid)
        if not s:
            return ans(c, "Продавца уже нет в списке.", True)
        key = draft_key(c, uid)
        turn_on = not get_view(key).get("all")
        set_view(key, all=turn_on)
        if not turn_on and seller_cats(s) is None:
            return r_mode_cat(c, [uid, "0"])           # списка продавца ещё нет — загрузим
        ans(c)
        show(bot, c, *game_picker(uid, 0, key))

    def r_cat_search(c, p):                            # sw:cs:<uid> — попросить слово для поиска
        uid = p[0]
        if uid not in S.data["sellers"]:
            return ans(c, "Продавца уже нет в списке.", True)
        ans(c)
        DLG[(c.message.chat.id, c.from_user.id)] = {"kind": "cat_search", "uid": uid, "msg": c.message.id}
        r = tg_call(bot.send_message, c.message.chat.id,
                    "🔍 Напишите слово для поиска по названиям игр и разделов, например: <code>Rust</code>.\n"
                    "Регистр не важен.", parse_mode="HTML",
                    reply_markup=skb.CLEAR_STATE_BTN() if skb else None)
        if r:
            tg.set_state(c.message.chat.id, r.id, c.from_user.id, DLG_STATE)

    def r_cat_search_reset(c, p):                      # sw:cx:<uid> — сбросить поиск
        uid = p[0]
        if uid not in S.data["sellers"]:
            return ans(c, "Продавца уже нет в списке.", True)
        key = draft_key(c, uid)
        set_view(key, q="")
        ans(c, "✖️ Поиск сброшен")
        show(bot, c, *game_picker(uid, 0, key))

    def picker(uid, cat_id, game_page, page, key):
        s = S.data["sellers"].get(uid, {})
        counts = seller_cats(s)
        view = get_view(key)
        draft = get_draft_for_key(key)
        cats = filter_categories(common_cats(crd), counts, draft, view)
        pair = next(((cat, subs) for cat, subs in cats if int(cat.id) == int(cat_id)), None)
        cat, subs = pair if pair else (None, [])
        page = normalize_offset(page, len(subs), CATEGORY_PAGE_SIZE)
        kb = K(row_width=1)
        for sc, n in subs[page:page + CATEGORY_PAGE_SIZE]:
            selected = int(sc.id) in draft
            mark = "✅ " if selected else "⬜ "
            kb.add(B(mark + clip_text(sc.name, 36) + (f" · {n}" if n else ""),
                     callback_data=f"sw:gt:{uid}:{cat_id}:{sc.id}:{game_page}:{page}"))
        add_page_nav(kb, page, len(subs), CATEGORY_PAGE_SIZE, f"sw:gp:{uid}:{cat_id}:{game_page}")
        kb.add(B("✅ Готово", callback_data=f"sw:gd:{uid}"))
        kb.add(B("🎮 К списку игр", callback_data=f"sw:mc:{uid}:{game_page}"))
        kb.row(*nav(f"sw:sc:{uid}"))
        count = len(draft)
        title = esc(clip_text(cat.name, 80)) if cat else f"раздел {cat_id}"
        text = f"📂 <b>{title}</b>\nОтметьте разделы галочками · выбрано: {count}"
        if not subs:
            text += "\n\n😕 Здесь сейчас ничего не подходит под фильтр. Вернитесь к списку игр."
        return text, kb

    def r_game(c, p):                              # sw:gp:<uid>:<cat_id>:<game_page>:<sub_page>
        uid, cat_id = p[0], p[1]
        game_page = int(p[2]) if len(p) > 2 else 0
        page = int(p[3]) if len(p) > 3 else 0
        if uid not in S.data["sellers"]:
            return ans(c, "Продавца уже нет в списке.", True)
        ans(c)
        show(bot, c, *picker(uid, cat_id, game_page, page, draft_key(c, uid)))

    def r_toggle_sub(c, p):
        uid, cat_id, sid = p[0], p[1], int(p[2])
        game_page = int(p[3]) if len(p) > 3 else 0
        page = int(p[4]) if len(p) > 4 else 0
        key = draft_key(c, uid)
        with CATEGORY_DRAFT_LOCK:
            draft = set(CATEGORY_DRAFTS.get(key, set()))
            if sid in draft:
                draft.remove(sid)
            else:
                draft.add(sid)
            CATEGORY_DRAFTS[key] = draft
        ans(c)
        show(bot, c, *picker(uid, cat_id, game_page, page, key))

    def category_review(uid, key):
        selected = sorted(get_draft_for_key(key))
        if not selected:
            return "🎯 <b>Категории не выбраны</b>\n\nОтметьте хотя бы один раздел. Текущий режим продавца не изменён.", \
                   K().row(B("⬅️ Вернуться к выбору", callback_data=f"sw:mc:{uid}:0"),
                           B("❌ Отмена", callback_data=f"sw:gx:{uid}"))
        names = [sub_name(crd, sid) for sid in selected]
        lines = [f"• {esc(clip_text(name, 55))}" for name in names[:8]]
        if len(names) > 8:
            lines.append(f"…и ещё {len(names) - 8} категорий")
        text = f"🎯 <b>Выбрано категорий: {len(selected)}</b>\n\n" + "\n".join(lines)
        kb = K().row(B("✅ Подтвердить", callback_data=f"sw:ga:{uid}"),
                     B("❌ Отмена", callback_data=f"sw:gx:{uid}"))
        return text, kb

    def r_done(c, p):
        uid = p[0]
        ans(c)
        show(bot, c, *category_review(uid, draft_key(c, uid)))

    def r_categories_apply(c, p):
        uid = p[0]
        s = S.data["sellers"].get(uid)
        if not s:
            return ans(c, "Продавца уже нет в списке.", True)
        chosen = sorted({int(x) for x in get_draft(c, uid)})   # ровно int — как sub.id в fetch_titles_ex
        if not chosen:
            return ans(c, "Отметьте хотя бы один раздел.", True)
        changed = s.get("mode") != "cat" or sorted(subs_set(s)) != chosen
        s.update(mode="cat", subs=chosen)
        if changed:
            reset_snapshot(s)
            prune_queue_outside_filter(uid, set(chosen), "смена категорий")
        logger.info(f"SellerWatch: продавец {uid}: режим «категории», разделов: {len(chosen)} "
                    f"({'снимок сброшен' if changed else 'выбор не изменился, снимок сохранён'}).")
        clear_draft(c, uid)
        S.save()
        ans(c, "✅ Категории подтверждены")
        show(bot, c, *seller_screen(crd, uid))

    def r_categories_cancel(c, p):
        uid = p[0]
        clear_draft(c, uid)
        ans(c, "👌 Изменения не применены")
        if uid in S.data["sellers"]:
            show(bot, c, *seller_screen(crd, uid))
        else:
            show(bot, c, *sellers_screen())

    def crd_ready() -> bool:
        try:
            return bool(crd.account.is_initiated)
        except Exception:
            return False

    def r_now(c, p):                                   # sw:sn:<uid> — «Проверить сейчас» (в фоне, сразу)
        uid = p[0]
        if uid not in S.data["sellers"]:
            return ans(c, "Продавца уже нет в списке.", True)
        if not crd_ready():
            return ans(c, "Cardinal ещё подключается к FunPay. Попробуйте через минуту.", True)
        with CHECK_ONE_LOCK:
            if uid in CHECK_ONE_RUNNING:
                return ans(c, "⏳ Этого продавца уже проверяю, подождите.", True)
            CHECK_ONE_RUNNING.add(uid)
        try:
            threading.Thread(target=check_one_worker, args=(crd, bot, c.message.chat.id, uid),
                             daemon=True, name="SellerWatch-checkone").start()
        except Exception:
            with CHECK_ONE_LOCK:
                CHECK_ONE_RUNNING.discard(uid)
            raise
        ans(c, "🔄 Проверяю…")

    def r_check_all(c, p):                             # sw:sna — «Проверить всех сейчас»
        sellers = S.data["sellers"]
        uids = sorted(sellers, key=lambda u: float(sellers[u].get("last_ok") or 0))   # давно не проверявшиеся — первыми
        if not uids:
            return ans(c, "Список продавцов пуст.", True)
        if not crd_ready():
            return ans(c, "Cardinal ещё подключается к FunPay. Попробуйте через минуту.", True)
        with CHECK_ALL_GUARD:
            if CHECK_ALL_RUNNING.is_set():
                return ans(c, "⏳ Уже проверяю, подождите.", True)
            CHECK_ALL_RUNNING.set()
        try:
            threading.Thread(target=check_all_worker, args=(crd, bot, c.message.chat.id, uids),
                             daemon=True, name="SellerWatch-checkall").start()
        except Exception:
            CHECK_ALL_RUNNING.clear()
            raise
        ans(c, f"🔄 Запустил проверку всех ({len(uids)}). По очереди, без спешки — сообщу по завершении.")

    def r_del_ask(c, p):
        ans(c)
        nm = esc(clip_text(seller_label(S.data["sellers"].get(p[0], {}), p[0]), 100))
        show(bot, c, f"🗑 Перестать следить за «{nm}»?\n\nВаши лоты это не затронет.",
             confirm_kb(f"sw:sy:{p[0]}", f"sw:sc:{p[0]}"))

    def r_del_yes(c, p):
        S.data["sellers"].pop(p[0], None)
        S.save()
        ans(c, "✅ Удалил продавца из списка")
        show(bot, c, *sellers_screen())

    def r_confirm(c, p):                               # «Да, это правда» / подтверждение массового действия
        s = S.data["sellers"].get(p[0])
        if not s:
            return ans(c, "Продавца уже нет в списке.")
        pend = s.get("pend") or {}
        if pend.get("why") == "mass":
            for k in pend.get("gone", []):
                if k in s["snap"]:
                    s["todo"][k] = s["snap"].pop(k)
        s["pend"], s["asked"] = None, False
        S.save()
        ans(c, "⏳ Принято, выполняю настроенное действие…")
        threading.Thread(target=run_todo_thread, args=(crd, p[0], True), daemon=True).start()

    def r_decline(c, p):
        s = S.data["sellers"].get(p[0])
        if s:
            s["pend"], s["asked"] = None, False
            s["miss"] = {}
            S.save()
        ans(c, "👌 Ничего не трогаю, проверю позже")

    def remove_queue_by_sid(sid):
        with QUEUE_LOCK:
            key = next((key for key in S.data["queue"] if sid_of(key) == sid), None)
            if key:
                S.data["queue"].pop(key, None)
                return key
        return None

    def r_new(c, p):
        # Он же обслуживает устаревшую кнопку «🔔 Напоминания» (sw:q:<offset>) — редирект на список новых лотов.
        ans(c)
        show(bot, c, *new_lots_screen(int(p[0]) if p else 0))

    def r_new_del(c, p):
        # Он же обслуживает устаревшую кнопку «✖️ Убрать» из старого экрана напоминаний (sw:qd:<sid>:<offset>).
        key = remove_queue_by_sid(p[0])
        if key:
            S.save()
        off = int(p[1]) if len(p) > 1 else 0
        ans(c, "✅ Убрал из списка новых лотов")
        show(bot, c, *new_lots_screen(off))

    def r_queue_snooze(c, p):
        until = time.time() + 3600
        with QUEUE_LOCK:
            for it in S.data["queue"].values():
                it["snooze"] = until
        S.save()
        ans(c, "😴 Не буду напоминать час")
        show(bot, c, *new_lots_screen(0))

    def r_queue_clear_ask(c, p):                       # sw:qc:<источник>:<offset> (источник сохранён для совместимости)
        offset = int(p[1]) if len(p) > 1 else 0
        n = len(S.data["queue"])
        ans(c)
        show(bot, c, f"🧹 Убрать все {n} {plural(n, 'лот', 'лота', 'лотов')} из списка новых лотов?\n\n"
                     f"Напоминания про них тоже прекратятся. Лоты в магазине не затрагиваются.",
             confirm_kb(f"sw:qy:nw:{offset}", f"sw:nw:{offset}", "✅ Да, очистить"))

    def r_queue_clear(c, p):
        with QUEUE_LOCK:
            S.data["queue"].clear()
        S.save()
        ans(c, "✅ Список очищен")
        show(bot, c, *new_lots_screen(0))

    def r_history(c, p):
        ans(c)
        show(bot, c, *history_screen(int(p[0]) if p else 0))

    def r_history_period(c, p):
        days = int(p[0])
        if days not in HISTORY_PERIODS:
            return ans(c, "Неизвестный срок хранения.", True)
        S.data["settings"]["history_days"] = days
        prune_history(save=False)
        S.save()
        ans(c, f"✅ История хранится: {days} дн.")
        show(bot, c, *history_screen(0))

    def r_settings(c, p):
        ans(c)
        show(bot, c, *settings_screen())

    def r_toggle_setting(c, p):
        cfg = S.data["settings"]
        if p[0] == "on_missing":
            cfg["on_missing"] = "disable" if cfg["on_missing"] == "delete" else "delete"
        elif p[0] == "notify_deleted":
            cfg["notify_deleted"] = not cfg["notify_deleted"]
        elif p[0] == "remind_until_done":
            cfg["remind_until_done"] = not bool(cfg.get("remind_until_done", False))
        elif p[0] == "notify_errors":
            cfg["notify_errors"] = not bool(cfg.get("notify_errors", True))
        S.save()
        ans(c, "✅ Готово")
        show(bot, c, *settings_screen())

    def r_policy(c, p):
        uid = p[0]
        s = S.data["sellers"].get(uid)
        if not s:
            return ans(c, "Продавца уже нет в списке.", True)
        ans(c)
        current = "Удалять" if s.get("on_missing", "delete") == "delete" else "Выключать"
        kb = K(row_width=1).add(B(("✅ " if current == "Удалять" else "") + "🗑 Удалять",
                                  callback_data=f"sw:pdy:{uid}"),
                                B(("✅ " if current == "Выключать" else "") + "⏸ Выключать",
                                  callback_data=f"sw:pds:{uid}"))
        kb.row(*nav(f"sw:sc:{uid}"))
        show(bot, c, f"⚙️ Что делать с вашими аналогами, если лот пропадёт у «{esc(clip_text(seller_label(s, uid), 90))}»?\n\n"
                     "Удаление необратимо. Выключение деактивирует лот, сохраняя его в магазине.", kb)

    def r_policy_delete_ask(c, p):
        uid = p[0]
        ans(c)
        show(bot, c, "🗑 <b>Подтвердите режим «Удалять»</b>\n\n"
                     "Когда пропажа будет подтверждена, аналогичный ваш лот будет удалён. "
                     "Вернуть его из истории нельзя; отменить удаление можно только созданием лота заново.",
             confirm_kb(f"sw:pdyes:{uid}", f"sw:sp:{uid}", "✅ Да, выбрать удаление"))

    def r_policy_delete_yes(c, p):
        uid = p[0]
        s = S.data["sellers"].get(uid)
        if not s:
            return ans(c, "Продавца уже нет в списке.", True)
        s["on_missing"] = "delete"
        S.save()
        ans(c, "✅ Для этого продавца выбрано удаление")
        show(bot, c, *seller_screen(crd, uid))

    def r_policy_disable(c, p):
        uid = p[0]
        s = S.data["sellers"].get(uid)
        if not s:
            return ans(c, "Продавца уже нет в списке.", True)
        s["on_missing"] = "disable"
        S.save()
        ans(c, "✅ Для этого продавца выбрано выключение")
        show(bot, c, *seller_screen(crd, uid))

    def r_note_edit(c, p):
        uid = p[0]
        if uid not in S.data["sellers"]:
            return ans(c, "Продавца уже нет в списке.", True)
        ans(c)
        DLG[(c.message.chat.id, c.from_user.id)] = {"kind": "note", "uid": uid}
        r = tg_call(bot.send_message, c.message.chat.id,
                    f"📝 Пришлите заметку к продавцу (до {MAX_NOTE_LENGTH} символов). "
                    "Заметка будет показана рядом с ником.",
                    reply_markup=skb.CLEAR_STATE_BTN() if skb else None)
        if r:
            tg.set_state(c.message.chat.id, r.id, c.from_user.id, DLG_STATE)

    def r_note_clear(c, p):
        uid = p[0]
        s = S.data["sellers"].get(uid)
        if not s:
            return ans(c, "Продавца уже нет в списке.", True)
        s["note"] = ""
        S.save()
        ans(c, "✅ Заметка удалена")
        show(bot, c, *seller_screen(crd, uid))

    def r_preset_view(c, p):
        ans(c)
        show(bot, c, *preset_screen(p[0]))

    def r_preset_set(c, p):
        S.data["settings"][p[0]] = int(p[1])
        S.save()
        ans(c, "✅ Готово")
        show(bot, c, *settings_screen())

    def r_preset_custom(c, p):
        ans(c)
        lo, hi = RANGES[p[0]]
        DLG[(c.message.chat.id, c.from_user.id)] = {"kind": "num", "param": p[0]}
        r = tg_call(bot.send_message, c.message.chat.id,
                    f"✏️ Пришлите число (от {lo} до {hi}).\n{TITLES[p[0]]}",
                    reply_markup=skb.CLEAR_STATE_BTN() if skb else None)
        if r:
            tg.set_state(c.message.chat.id, r.id, c.from_user.id, DLG_STATE)

    def r_help(c, p):
        ans(c)
        show(bot, c, HELP, K().row(*nav("sw:home")))

    ROUTES = {"home": r_home, "sl": r_sellers, "sc": r_card, "sa": r_add, "sm": r_mode,
              "ma": r_mode_all, "mc": r_mode_cat, "gp": r_game, "gt": r_toggle_sub,
              "gd": r_done, "ga": r_categories_apply, "gx": r_categories_cancel,
              "cs": r_cat_search, "cx": r_cat_search_reset, "ca": r_cat_all,
              "sn": r_now, "sna": r_check_all, "sd": r_del_ask, "sy": r_del_yes, "ok": r_confirm, "no": r_decline,
              "nw": r_new, "nd": r_new_del,
              "q": r_new, "qd": r_new_del,            # устаревшие кнопки старого экрана «Напоминания» → новый список
              "snz": r_queue_snooze, "qc": r_queue_clear_ask, "qy": r_queue_clear,
              "hist": r_history, "hp": r_history_period, "set": r_settings, "tg": r_toggle_setting,
              "sp": r_policy, "pdy": r_policy_delete_ask, "pdyes": r_policy_delete_yes,
              "pds": r_policy_disable, "ne": r_note_edit, "nc": r_note_clear,
              "pv": r_preset_view, "ps": r_preset_set, "pc": r_preset_custom, "help": r_help}

    # ---- диалоги: ввод продавца / заметки / числа / слова для поиска ----
    def on_text(m: Message):
        if not allowed(m.from_user.id):
            return
        tg.clear_state(m.chat.id, m.from_user.id, True)
        ctx = DLG.pop((m.chat.id, m.from_user.id), None)
        if not ctx:
            return
        text = (m.text or "").strip()
        if str(ctx.get("kind", "")).startswith("clone_"):      # диалоги клонирования и импорта
            return ext_text(m, ctx, text)
        if ctx["kind"] == "num":
            lo, hi = RANGES[ctx["param"]]
            if not text.isdigit() or not lo <= int(text) <= hi:
                return bot.reply_to(m, f"❌ Нужно число от {lo} до {hi}. Откройте «Настройки» и попробуйте снова.")
            S.data["settings"][ctx["param"]] = int(text)
            S.save()
            return bot.reply_to(m, "✅ Готово. Сохранил.")
        if ctx["kind"] == "note":
            uid = ctx["uid"]
            seller = S.data["sellers"].get(uid)
            if not seller:
                return bot.reply_to(m, "❌ Продавец уже удалён из списка.")
            note = " ".join(text.split())
            if not note or len(note) > MAX_NOTE_LENGTH:
                return bot.reply_to(m, f"❌ Заметка должна содержать от 1 до {MAX_NOTE_LENGTH} символов. "
                                       "Нажмите «📝 Добавить/изменить заметку» и попробуйте снова.")
            seller["note"] = note
            S.save()
            kb = K().add(B("👤 Открыть карточку продавца", callback_data=f"sw:sc:{uid}"))
            return bot.reply_to(m, "✅ Заметка сохранена.", reply_markup=kb)
        if ctx["kind"] == "cat_search":
            uid = ctx["uid"]
            if uid not in S.data["sellers"]:
                return bot.reply_to(m, "❌ Продавец уже удалён из списка.")
            word = " ".join(text.split())
            if not word or len(word) > MAX_SEARCH_LENGTH:
                return bot.reply_to(m, f"❌ Нужно слово до {MAX_SEARCH_LENGTH} символов. "
                                       "Нажмите «🔍 Поиск по слову» и попробуйте снова.")
            key = (str(uid), m.chat.id, m.from_user.id)
            set_view(key, q=word)
            picker_text, picker_kb = game_picker(uid, 0, key)
            return show_at(bot, m.chat.id, ctx.get("msg"), picker_text, picker_kb)
        mt = re.search(r"users/(\d+)", text) or re.fullmatch(r"(\d{1,10})", text)
        if not mt:
            return bot.reply_to(m, "❌ Не понял. Пришлите ссылку вида https://funpay.com/users/1234567/ "
                                   "или только номер. Нажмите «➕ Добавить продавца», чтобы повторить.")
        uid = mt.group(1)
        if uid in S.data["sellers"]:
            return bot.reply_to(m, "ℹ️ Этот продавец уже в списке.")
        bot.reply_to(m, "⏳ Проверяю продавца…")

        def check():
            try:
                name, titles, cats = fetch_titles_ex(crd, uid, None)
            except FetchError as e:
                msg = {"not_found": "Такого продавца не нашёл, проверьте ссылку.",
                       "banned": "Этот аккаунт заблокирован."}.get(e.kind, "FunPay сейчас не отвечает, попробуйте через минуту.")
                return tg_call(bot.send_message, m.chat.id, f"❌ Не получилось: {msg}")
            S.data["sellers"][uid] = {"name": name, "note": "", "mode": "all", "subs": [],
                                      "on_missing": S.data["settings"].get("on_missing", "delete"),
                                      "base": False, "snap": {}, "miss": {}, "todo": {}, "pend": None,
                                      "fail": 0, "next_at": time.time() + random.uniform(20, 120),
                                      "cats": cats, "cats_at": time.time()}
            S.save()
            kb = K(row_width=1).add(B("📦 Все лоты", callback_data=f"sw:ma:{uid}"),
                                    B("🎯 Выбрать одну или несколько категорий", callback_data=f"sw:mc:{uid}"))
            tg_call(bot.send_message, m.chat.id,
                    f"➕ Добавил «{esc(name)}» (лотов: {len(titles)}).\n\nЧто отслеживать?",
                    parse_mode="HTML", reply_markup=kb)
        threading.Thread(target=check, daemon=True).start()

    def cmd_open(m: Message):
        if not allowed(m.from_user.id):
            return
        remember_chat(m.chat.id)
        tg_call(bot.send_message, m.chat.id, home_text(), parse_mode="HTML", reply_markup=home_kb())

    tg.cbq_handler(r_home, lambda c: CBT and c.data.startswith(f"{CBT.PLUGIN_SETTINGS}:{UUID}"))
    tg.cbq_handler(router, lambda c: c.data.startswith("sw:"))
    tg.msg_handler(on_text, func=lambda m: tg.check_state(m.chat.id, m.from_user.id, DLG_STATE))
    tg.msg_handler(cmd_open, commands=["sellerwatch"])
    clone_routes, ext_text = init_clone(crd, tg, bot, allowed, ans)       # клонирование: sw:cl:*, /clone, ссылки
    ROUTES.update(clone_routes)
    ROUTES.update(init_extras(crd, tg, bot, allowed, ans))                # «📋 Логи» sw:lg:*, экспорт/импорт sw:ex:*
    try:
        crd.add_telegram_commands(UUID, [("sellerwatch", "Слежка за продавцами", True),
                                         ("clone", "Клонировать лот продавца", True)])
    except Exception:
        logger.debug("TRACEBACK", exc_info=True)
    threading.Thread(target=poll_loop, args=(crd,), daemon=True, name="SellerWatch-poll").start()
    threading.Thread(target=remind_loop, args=(crd,), daemon=True, name="SellerWatch-remind").start()
    threading.Thread(target=clone_queue_worker, args=(crd,), daemon=True, name="SellerWatch-clone-queue").start()
    logger.info(f"SellerWatch v{VERSION} запущен.")


def on_delete(crd, c=None):
    STOP.set()


BIND_TO_PRE_INIT = [init]
BIND_TO_DELETE = on_delete
