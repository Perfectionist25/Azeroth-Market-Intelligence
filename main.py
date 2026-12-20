#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
Azeroth Market Intelligence 2.0
Анализ аукциона WoW: Forever + личный кабинет учёта сделок.

Данные цен: Umbral Market — https://umbralmarket.com/forever
(ссылка «Data by Umbral Market» в окне — обязательное условие их бесплатного API).
Иконки предметов: wow.zamimg.com (© Blizzard Entertainment).
Для иконок нужен Pillow:   pip install pillow
"""
import csv
import gzip
import io
import json
import os
import queue
import re
import sqlite3
import time
import traceback
import urllib.error
import urllib.parse
import urllib.request
import webbrowser
from collections import defaultdict
from concurrent.futures import ThreadPoolExecutor
from datetime import datetime, timedelta, timezone
from pathlib import Path
import tkinter as tk
from tkinter import filedialog, messagebox, ttk

try:
    from PIL import Image, ImageDraw, ImageTk
    HAVE_PIL = True
except ImportError:  # приложение работает и без иконок
    HAVE_PIL = False

# ───────────────────────────── настройки ─────────────────────────────
APP_NAME = "Azeroth Market Intelligence"
APP_VERSION = "2.0"
API_BASE = os.environ.get("AMI_API_BASE", "https://umbralmarket.com/api/forever/v1").rstrip("/")
ICON_URL = os.environ.get("AMI_ICON_URL", "https://wow.zamimg.com/images/wow/icons/{size}/{icon}.jpg")
SITE_HOME = "https://umbralmarket.com/forever"
ITEM_PAGE = SITE_HOME + "/item/{id}"
USER_AGENT = f"AzerothMarketIntelligence/{APP_VERSION} (personal desktop tool)"

DATA_DIR = Path(os.environ.get("AMI_DATA_DIR") or Path.home() / ".azeroth_market")
ICON_DIR, CACHE_DIR = DATA_DIR / "icons", DATA_DIR / "cache"
DB_PATH, SETTINGS_PATH = DATA_DIR / "ledger.db", DATA_DIR / "settings.json"

MARKET_TTL = 3600      # Blizzard публикует каждый аукцион раз в час — чаще опрашивать нет смысла
HISTORY_TTL = 3600
DETAIL_TTL = 300
ROW_LIMIT = 1500       # строк в таблице рынка за раз

GOLD, SILVER = 10000, 100
FACTIONS = [("Альянс", "alliance"), ("Орда", "horde"), ("Blackwater (нейтр.)", "neutral")]
FACTION_CUT = {"alliance": 5.0, "horde": 5.0, "neutral": 15.0}   # комиссия аукциона, %

SELL_DEV = 12.0        # отклонение от средней за 30 дней (%), после которого даём сигнал
LIQUID_MIN = 0.5       # меньше продаж в день — сигнал считаем шумом

SIG_SELL, SIG_BUY, SIG_FLAT, SIG_THIN = "▲ Продавать", "▼ Покупать", "• Норма", "· Мало продаж"
SIGNAL_RANK = {SIG_SELL: 3, SIG_BUY: 2, SIG_FLAT: 1, SIG_THIN: 0}

QUALITY = {0: "#9d9d9d", 1: "#f2f2f2", 2: "#1eff00", 3: "#3d9bff",
           4: "#b45cf5", 5: "#ff8000", 6: "#e6cc80", 7: "#00ccff"}
QUALITY_FILTERS = [("Любое качество", 0), ("Обычное+", 1), ("Необычное+", 2),
                   ("Редкое+", 3), ("Эпическое+", 4)]
WEEKDAYS = ["пн", "вт", "ср", "чт", "пт", "сб", "вс"]

BG, PANEL, PANEL2 = "#14110e", "#1d1814", "#2a231b"
BORDER, GRID, SEL = "#3a3025", "#2f271e", "#4a3a22"
FG, MUTED, GOLD_C = "#eadfc8", "#9a8f7a", "#e0ae45"
GOOD, BAD, LINK = "#6fd36f", "#ef6a5a", "#7db7f0"
FONT, FONT_B, SMALL, BIG = ("Segoe UI", 10), ("Segoe UI", 10, "bold"), ("Segoe UI", 9), ("Segoe UI", 15, "bold")
ROW_H = 40 if HAVE_PIL else 26
ICON_PX = 36

for _d in (DATA_DIR, ICON_DIR, CACHE_DIR):
    _d.mkdir(parents=True, exist_ok=True)


# ───────────────────────────── утилиты ─────────────────────────────
def fmt_money(copper, precise=False):
    """Медь → '12g 50s' (в таблицах) или '12g 50s 03c' (precise)."""
    if copper is None:
        return "—"
    try:
        value = int(round(float(copper)))
    except (TypeError, ValueError):
        return "—"
    sign, value = ("-" if value < 0 else ""), abs(value)
    gold, rest = divmod(value, GOLD)
    silver, cop = divmod(rest, SILVER)
    if precise:
        text = f"{gold:,}g {silver:02d}s {cop:02d}c".replace(",", " ")
    elif gold >= 100:
        text = f"{gold:,}g".replace(",", " ")
    elif gold > 0:
        text = f"{gold}g {silver:02d}s"
    elif silver > 0:
        text = f"{silver}s {cop:02d}c"
    else:
        text = f"{cop}c"
    return sign + text


def fmt_pct(v):
    return "—" if v is None else f"{v:+.1f}%"


def fmt_num(v, digits=1):
    return "—" if v is None else f"{v:.{digits}f}"


def fmt_int(v):
    return "—" if v is None else f"{int(v):,}".replace(",", " ")


def to_float(text, default=None):
    try:
        return float(str(text).strip().replace(",", "."))
    except ValueError:
        return default


def read_json(path, default=None):
    try:
        return json.loads(Path(path).read_text(encoding="utf-8"))
    except (OSError, ValueError):
        return default


def write_json(path, data):
    tmp = Path(str(path) + ".tmp")
    tmp.write_text(json.dumps(data, ensure_ascii=False), encoding="utf-8")
    tmp.replace(path)


def read_cache(path, ttl):
    data = read_json(path)
    if isinstance(data, dict) and time.time() - data.get("_fetched", 0) < ttl:
        return data
    return None


def http_get(url, accept="application/json", timeout=30, allow_gzip=True):
    headers = {"User-Agent": USER_AGENT, "Accept": accept}
    if allow_gzip:
        headers["Accept-Encoding"] = "gzip"
    request = urllib.request.Request(url, headers=headers)
    with urllib.request.urlopen(request, timeout=timeout) as response:
        data = response.read()
        if (response.headers.get("Content-Encoding") or "").lower() == "gzip":
            data = gzip.decompress(data)
    return data


def api_get(path, **params):
    query = urllib.parse.urlencode({k: v for k, v in params.items() if v not in (None, "")})
    url = f"{API_BASE}/{path}" + (f"?{query}" if query else "")
    try:
        return json.loads(http_get(url).decode("utf-8"))
    except urllib.error.HTTPError as error:
        if error.code == 429:
            raise RuntimeError("Слишком много запросов к API (HTTP 429). Подождите минуту.") from error
        raise RuntimeError(f"Ошибка API: HTTP {error.code}") from error
    except urllib.error.URLError as error:
        raise RuntimeError(f"Нет соединения с сервером: {error.reason}") from error
    except ValueError as error:
        raise RuntimeError("API вернул некорректный JSON") from error


# ───────────────────────────── данные рынка ─────────────────────────────
REQUIRED_FIELDS = {"id", "name", "minp", "mkt", "med", "qty", "n"}


def parse_items(payload):
    fields, rows = payload.get("fields"), payload.get("rows")
    if not isinstance(fields, list) or not isinstance(rows, list):
        raise ValueError("Неизвестная структура ответа API")
    missing = REQUIRED_FIELDS - set(fields)
    if missing:
        raise ValueError(f"В ответе API нет полей: {', '.join(sorted(missing))}")
    items = []
    for row in rows:
        if not isinstance(row, list):
            continue
        it = dict(zip(fields, row))
        if it.get("id") is None or not it.get("name"):
            continue
        it["bkey"] = it.get("bkey") or ""
        it["sfx"] = it.get("sfx") or ""
        it["q"] = it["q"] if isinstance(it.get("q"), int) else 1
        it["disp"] = f'{it["name"]} {it["sfx"]}'.strip()
        it["disp_l"] = it["disp"].lower()
        items.append(it)
    return items


def make_signal(it):
    dev = it.get("dev")
    if dev is None:
        return ""
    spd = it.get("sold_per_day")
    if spd is not None and spd < LIQUID_MIN:
        return SIG_THIN
    if dev >= SELL_DEV:
        return SIG_SELL
    if dev <= -SELL_DEV:
        return SIG_BUY
    return SIG_FLAT


def enrich(it, cut_pct, avg30):
    """Производные показатели предмета (оборот, запас, флип, отклонение от нормы, сигнал)."""
    mkt, minp = it.get("mkt"), it.get("minp")
    spd, qty, avg_sale = it.get("sold_per_day"), it.get("qty"), it.get("avg_sale")
    keep = 1 - cut_pct / 100
    it["turnover"] = spd * mkt if spd and mkt else None
    it["stock_days"] = qty / spd if spd and qty else None
    it["flip"] = (avg_sale * keep - minp) / minp * 100 if avg_sale and minp else None
    it["avg30"] = avg30
    it["dev"] = (mkt / avg30 - 1) * 100 if avg30 and mkt else None
    it["signal"] = make_signal(it)


def summarize_history(payload):
    """Из истории всего аукциона (≈1 МБ) оставляем только среднюю Market-цену за 30 дней."""
    fields = payload.get("fields") or ["minp", "mkt", "med", "qty"]
    mi = fields.index("mkt")
    avg30 = {}
    for sid, days in (payload.get("items") or {}).items():
        vals = [d[mi] for d in days[-30:] if d and d[mi]]
        if len(vals) >= 5:
            avg30[sid] = sum(vals) / len(vals)
    return {"house": payload.get("house"), "ts": payload.get("ts"), "avg30": avg30}


def norm_points(payload):
    fields = payload.get("fields") or ["ts", "minp", "mkt", "med", "qty"]
    idx = {name: i for i, name in enumerate(fields)}
    out = []
    for p in payload.get("points") or []:
        try:
            out.append({k: p[idx[k]] for k in ("ts", "minp", "mkt", "med", "qty") if k in idx})
        except (IndexError, TypeError):
            continue
    return out


def _mean(values):
    return sum(values) / len(values)


def profile_by(points, key_fn, min_samples):
    """Среднее отклонение Market-цены (в %) от общей средней, сгруппированное по часу/дню недели."""
    vals = [p["mkt"] for p in points if p.get("mkt")]
    if len(vals) < 6:
        return {}
    mean, buckets = _mean(vals), defaultdict(list)
    for p in points:
        if p.get("mkt"):
            buckets[key_fn(p["ts"])].append(p["mkt"] / mean - 1)
    return {k: _mean(v) * 100 for k, v in buckets.items() if len(v) >= min_samples}


def build_insights(item, hourly, daily, cut_pct):
    """Текстовые выводы «когда и что продавать» → список (тег, текст)."""
    lines = []
    it = item or {}
    dev = it.get("dev")
    if dev is None:
        lines.append(("p", "Нет данных за 30 дней для оценки текущей цены."))
    elif dev >= SELL_DEV:
        lines.append(("good", f"Цена на {dev:+.0f}% выше средней за 30 дней — хороший момент продавать, пока рынок «разогрет»."))
    elif dev <= -SELL_DEV:
        lines.append(("warn", f"Цена на {abs(dev):.0f}% ниже средней за 30 дней — продавать невыгодно, лучше подождать. "
                              "Для закупки на перепродажу момент удачный."))
    else:
        lines.append(("p", f"Цена близка к средней за 30 дней ({dev:+.1f}%) — рынок спокойный."))

    spd, qty, days = it.get("sold_per_day"), it.get("qty"), it.get("stock_days")
    if spd:
        text = f"Продаётся ≈{spd:.1f} шт./день, на аукционе {fmt_int(qty)} шт. — запаса примерно на {days:.0f} дн."
        tag = "p"
        if days and days > 30:
            text, tag = text + " Рынок перенасыщен: продажа может затянуться.", "warn"
        elif days and days < 3:
            text, tag = text + " Запас быстро расходится.", "good"
        lines.append((tag, text))
    elif it:
        lines.append(("p", "Данных о скорости продаж нет — предмет продаётся редко."))

    if it.get("flip") is not None:
        net = it["avg_sale"] * (1 - cut_pct / 100) - it["minp"]
        lines.append(("good" if net > 0 else "warn",
                      f"Флип: купить по минимальной ({fmt_money(it['minp'])}) и продать по средней цене продажи "
                      f"({fmt_money(it['avg_sale'])}) → {fmt_money(net)} за шт. ({it['flip']:+.0f}%) после комиссии {cut_pct:g}%."))

    if daily:
        wd = profile_by(daily, lambda ts: datetime.fromtimestamp(ts, timezone.utc).weekday(), 3)
        if len(wd) >= 4:
            ranked = sorted(wd.items(), key=lambda kv: kv[1], reverse=True)
            if ranked[0][1] - ranked[-1][1] < 3:
                lines.append(("p", "Цена почти не зависит от дня недели — привязываться к нему не нужно."))
            else:
                best = ", ".join(f"{WEEKDAYS[d]} ({v:+.1f}%)" for d, v in ranked[:2])
                worst = f"{WEEKDAYS[ranked[-1][0]]} ({ranked[-1][1]:+.1f}%)"
                lines.append(("p", f"По дням недели ({len(daily)} дн. истории) цена выше всего: {best}; ниже всего: {worst}."))
    if hourly:
        hr = profile_by(hourly, lambda ts: datetime.fromtimestamp(ts).hour, 2)
        if len(hr) >= 8:
            ranked = sorted(hr.items(), key=lambda kv: kv[1], reverse=True)
            if ranked[0][1] - ranked[-1][1] < 3:
                lines.append(("p", "Внутри суток цена почти не меняется."))
            else:
                best = ", ".join(f"{h:02d}:00 ({v:+.1f}%)" for h, v in ranked[:3])
                worst = f"{ranked[-1][0]:02d}:00 ({ranked[-1][1]:+.1f}%)"
                lines.append(("p", f"По часам за последние 7 дней (время вашего компьютера) цена выше около {best}; ниже около {worst}."))
    lines.append(("muted", "Выводы строятся по истории цен и скорости продаж — это ориентир, а не гарантия."))
    return lines


def advise(position, item, cut_pct):
    """Короткая рекомендация по позиции из кабинета."""
    if position["qty"] <= 0:
        return ""
    if not item or not item.get("mkt"):
        return "нет данных рынка"
    net = item["mkt"] * (1 - cut_pct / 100)
    avg = position["cost"] / position["qty"]
    gain = (net / avg - 1) * 100 if avg > 0 else None
    sig = item.get("signal")
    if sig == SIG_SELL:
        return "Продавать сейчас" + (f" ({gain:+.0f}% к закупке)" if gain is not None else "")
    if gain is not None and gain < 0:
        return "Ниже закупки — ждать" + (", цена низкая" if sig == SIG_BUY else "")
    if sig == SIG_BUY:
        return "Цена низкая — подождать"
    if (item.get("stock_days") or 0) > 30:
        return "Рынок насыщен"
    return "Можно продавать" if gain is not None and gain > 0 else "Нейтрально"


# ───────────────────────────── кабинет: база и расчёты ─────────────────────────────
def trade_gross(t):
    return t["qty"] * t["unit_price"]


def trade_net(t):
    return trade_gross(t) * (1 - t["fee_pct"] / 100) if t["side"] == "sell" else trade_gross(t)


def compute_positions(trades):
    """Метод средней себестоимости. Продажа сверх остатка (фарм/крафт без записи покупки) идёт с себестоимостью 0."""
    positions, events, trade_profit = {}, [], {}
    for t in sorted(trades, key=lambda x: (x["ts"], x["id"])):
        key = t["item_name"].strip().lower()
        p = positions.get(key)
        if p is None:
            p = positions[key] = {"key": key, "name": t["item_name"], "item_id": None, "icon": None, "quality": None,
                                  "qty": 0, "cost": 0.0, "bought": 0, "sold": 0, "spent": 0.0,
                                  "revenue": 0.0, "realized": 0.0}
        for field in ("item_id", "icon", "quality"):
            if t.get(field) is not None:
                p[field] = t[field]
        if t["side"] == "buy":
            p["qty"] += t["qty"]
            p["cost"] += trade_gross(t)
            p["bought"] += t["qty"]
            p["spent"] += trade_gross(t)
        else:
            avg = p["cost"] / p["qty"] if p["qty"] > 0 else 0.0
            from_stock = min(t["qty"], p["qty"])
            basis, net = avg * from_stock, trade_net(t)
            profit = net - basis
            p["qty"] -= from_stock
            p["cost"] = p["cost"] - basis if p["qty"] > 0 else 0.0
            p["sold"] += t["qty"]
            p["revenue"] += net
            p["realized"] += profit
            events.append({"ts": t["ts"], "profit": profit, "basis": basis})
            trade_profit[t["id"]] = profit
    return positions, events, trade_profit


class Ledger:
    def __init__(self, path):
        self.db = sqlite3.connect(str(path))
        self.db.row_factory = sqlite3.Row
        self.db.execute("""CREATE TABLE IF NOT EXISTS trades (
            id INTEGER PRIMARY KEY AUTOINCREMENT, ts INTEGER NOT NULL,
            side TEXT NOT NULL CHECK(side IN ('buy','sell')),
            item_id INTEGER, item_name TEXT NOT NULL, icon TEXT, quality INTEGER,
            qty INTEGER NOT NULL, unit_price INTEGER NOT NULL, fee_pct REAL NOT NULL DEFAULT 0,
            character TEXT NOT NULL DEFAULT '', note TEXT NOT NULL DEFAULT '')""")
        self.db.commit()

    _COLS = "ts, side, item_id, item_name, icon, quality, qty, unit_price, fee_pct, character, note"

    def add(self, t):
        self.db.execute(f"INSERT INTO trades({self._COLS}) VALUES(:ts,:side,:item_id,:item_name,:icon,:quality,"
                        ":qty,:unit_price,:fee_pct,:character,:note)", t)
        self.db.commit()

    def update(self, trade_id, t):
        self.db.execute("UPDATE trades SET ts=:ts, side=:side, item_id=:item_id, item_name=:item_name, icon=:icon,"
                        " quality=:quality, qty=:qty, unit_price=:unit_price, fee_pct=:fee_pct,"
                        " character=:character, note=:note WHERE id=:id", dict(t, id=trade_id))
        self.db.commit()

    def delete(self, trade_id):
        self.db.execute("DELETE FROM trades WHERE id=?", (trade_id,))
        self.db.commit()

    def all(self, character=None):
        sql, args = "SELECT * FROM trades", ()
        if character:
            sql, args = sql + " WHERE character=?", (character,)
        return [dict(r) for r in self.db.execute(sql + " ORDER BY ts, id", args)]

    def characters(self):
        return [r[0] for r in self.db.execute(
            "SELECT DISTINCT character FROM trades WHERE character != '' ORDER BY character")]


# ───────────────────────────── фон, иконки ─────────────────────────────
class Bg:
    """Фоновые задачи. Результаты возвращаются в главный поток через очередь — tkinter не потокобезопасен."""

    def __init__(self, root):
        self.root, self.q = root, queue.Queue()
        self.pools = {"api": ThreadPoolExecutor(2), "icons": ThreadPoolExecutor(6)}
        root.after(60, self._poll)

    def submit(self, fn, ok=None, err=None, pool="api"):
        def run():
            try:
                result = fn()
            except Exception as exc:  # noqa: BLE001
                self.q.put((err or self._log, exc))
            else:
                self.q.put((ok, result))
        self.pools[pool].submit(run)

    @staticmethod
    def _log(exc):
        traceback.print_exception(type(exc), exc, exc.__traceback__)

    def _poll(self):
        try:
            while True:
                callback, value = self.q.get_nowait()
                if callback:
                    try:
                        callback(value)
                    except Exception:  # noqa: BLE001
                        traceback.print_exc()
        except queue.Empty:
            pass
        self.root.after(60, self._poll)

    def shutdown(self):
        for pool in self.pools.values():
            pool.shutdown(wait=False, cancel_futures=True)


def load_icon_image(icon, px, quality):
    """Скачивает иконку (или берёт с диска), рисует рамку цвета качества. Выполняется в потоке."""
    name = re.sub(r"[^A-Za-z0-9_\-]", "_", icon)
    size = "medium" if px <= 40 else "large"
    path = ICON_DIR / f"{size}_{name}.jpg"
    if path.exists() and path.stat().st_size > 0:
        data = path.read_bytes()
        img = Image.open(io.BytesIO(data))
    else:
        data = http_get(ICON_URL.format(size=size, icon=name), accept="image/jpeg,image/*", allow_gzip=False)
        img = Image.open(io.BytesIO(data))
        img.load()  # убедимся, что это действительно картинка, до записи в кэш
        tmp = path.with_suffix(".tmp")
        tmp.write_bytes(data)
        tmp.replace(path)
    img = img.convert("RGBA")
    if img.size != (px, px):
        img = img.resize((px, px), getattr(Image, "Resampling", Image).LANCZOS)
    if quality in QUALITY:
        ImageDraw.Draw(img).rectangle([0, 0, px - 1, px - 1], outline=QUALITY[quality], width=2)
    return img


class IconStore:
    def __init__(self, app):
        self.app, self.mem, self.pending, self.failed = app, {}, set(), set()
        self.waiting = defaultdict(list)
        self.error_shown = False

    def get(self, icon, px, quality=None, on_ready=None):
        """Вернёт PhotoImage, если он уже есть; иначе запустит загрузку и позже вызовет on_ready(photo)."""
        if not HAVE_PIL or not icon or icon in self.failed:
            return None
        key = (icon, px, quality)
        if key in self.mem:
            return self.mem[key]
        if on_ready:
            self.waiting[key].append(on_ready)
        if key not in self.pending:
            self.pending.add(key)
            self.app.bg.submit(lambda: load_icon_image(icon, px, quality),
                               ok=lambda img, k=key: self._ready(k, img),
                               err=lambda exc, k=key: self._failed(k, exc), pool="icons")
        return None

    def _ready(self, key, img):
        photo = ImageTk.PhotoImage(img)
        self.mem[key] = photo
        self.pending.discard(key)
        for callback in self.waiting.pop(key, []):
            callback(photo)

    def _failed(self, key, exc):
        self.pending.discard(key)
        self.waiting.pop(key, None)
        self.failed.add(key[0])
        if not self.error_shown:
            self.error_shown = True
            self.app.set_status(f"Не удалось загрузить иконку {key[0]}: {exc}", error=True)


class LazyIcons:
    """Подгружает иконки только для строк, которые сейчас видны в Treeview."""

    def __init__(self, app, tree, vsb, resolver):
        self.app, self.tree, self.vsb, self.resolver, self.job = app, tree, vsb, resolver, None
        tree.configure(yscrollcommand=self._on_scroll)

    def _on_scroll(self, first, last):
        self.vsb.set(first, last)
        self.schedule()

    def schedule(self):
        if not HAVE_PIL:
            return
        if self.job:
            self.tree.after_cancel(self.job)
        self.job = self.tree.after(100, self.load)

    def load(self):
        self.job = None
        kids = self.tree.get_children()
        if not kids:
            return
        first, last = self.tree.yview()
        a, b = max(0, int(first * len(kids)) - 4), min(len(kids), int(last * len(kids)) + 6)
        for iid in kids[a:b]:
            info = self.resolver(iid)
            if not info or not info[0]:
                continue
            icon, quality = info
            photo = self.app.icons.get(icon, ICON_PX, quality,
                                       on_ready=lambda p, i=iid, ic=icon: self._set(i, ic, p))
            if photo:
                self.tree.item(iid, image=photo)

    def _set(self, iid, icon, photo):
        if self.tree.exists(iid):
            info = self.resolver(iid)
            if info and info[0] == icon:
                self.tree.item(iid, image=photo)


# ───────────────────────────── оформление ─────────────────────────────
def apply_theme(root):
    style = ttk.Style(root)
    style.theme_use("clam")
    root.configure(bg=BG)
    for opt, val in (("Background", PANEL2), ("Foreground", FG), ("selectBackground", SEL), ("selectForeground", "#fff")):
        root.option_add(f"*TCombobox*Listbox.{opt}", val)
    style.configure(".", background=BG, foreground=FG, fieldbackground=PANEL2, bordercolor=BORDER,
                    lightcolor=PANEL2, darkcolor=PANEL2, troughcolor=PANEL, focuscolor=BG, font=FONT)
    style.configure("Muted.TLabel", foreground=MUTED)
    style.configure("Card.TFrame", background=PANEL)
    style.configure("CardTitle.TLabel", background=PANEL, foreground=MUTED, font=SMALL)
    style.configure("CardValue.TLabel", background=PANEL, foreground=GOLD_C, font=BIG)
    style.configure("Name.TLabel", font=("Segoe UI", 16, "bold"))
    style.configure("Link.TLabel", foreground=LINK, font=("Segoe UI", 9, "underline"))
    style.configure("TButton", background=PANEL2, foreground=FG, padding=(10, 5), borderwidth=1)
    style.map("TButton", background=[("active", SEL), ("pressed", SEL)])
    style.configure("Accent.TButton", background=GOLD_C, foreground="#1a1306", font=FONT_B)
    style.map("Accent.TButton", background=[("active", "#f4c765")])
    style.configure("TEntry", fieldbackground=PANEL2, foreground=FG, insertcolor=FG)
    style.configure("TCombobox", fieldbackground=PANEL2, background=PANEL2, foreground=FG, arrowcolor=FG,
                    selectbackground=PANEL2, selectforeground=FG)
    style.map("TCombobox", fieldbackground=[("readonly", PANEL2)], foreground=[("readonly", FG)])
    style.configure("TSpinbox", fieldbackground=PANEL2, background=PANEL2, foreground=FG, arrowcolor=FG, insertcolor=FG)
    for name in ("TCheckbutton", "TRadiobutton"):
        style.configure(name, background=BG, foreground=FG)
        style.map(name, background=[("active", BG)])
    style.configure("TNotebook", background=BG, borderwidth=0)
    style.configure("TNotebook.Tab", background=PANEL, foreground=MUTED, padding=(18, 8), font=FONT_B)
    style.map("TNotebook.Tab", background=[("selected", PANEL2)], foreground=[("selected", GOLD_C)])
    style.configure("Treeview", background=PANEL, fieldbackground=PANEL, foreground=FG, rowheight=ROW_H, borderwidth=0)
    style.configure("Treeview.Heading", background=PANEL2, foreground=GOLD_C, relief="flat", font=FONT_B, padding=(6, 6))
    style.map("Treeview.Heading", background=[("active", SEL)])

    def fixed(option):  # обход бага Tk 8.6.9: цвета тегов Treeview не применялись
        return [e for e in style.map("Treeview", query_opt=option) if e[:2] != ("!disabled", "!selected")]
    style.map("Treeview", foreground=fixed("foreground"), background=[("selected", SEL)] + fixed("background"))
    for orient in ("Vertical", "Horizontal"):
        style.configure(f"{orient}.TScrollbar", background=PANEL2, troughcolor=BG, arrowcolor=FG, bordercolor=BG)


def tree_with_scrollbars(parent, **kw):
    """Treeview + вертикальный и горизонтальный скроллбары в отдельном фрейме."""
    frame = ttk.Frame(parent)
    tree = ttk.Treeview(frame, **kw)
    vsb = ttk.Scrollbar(frame, orient="vertical", command=tree.yview)
    hsb = ttk.Scrollbar(frame, orient="horizontal", command=tree.xview)
    tree.configure(xscrollcommand=hsb.set)
    tree.grid(row=0, column=0, sticky="nsew")
    vsb.grid(row=0, column=1, sticky="ns")
    hsb.grid(row=1, column=0, sticky="ew")
    frame.rowconfigure(0, weight=1)
    frame.columnconfigure(0, weight=1)
    return frame, tree, vsb


def popup_menu(master):
    return tk.Menu(master, tearoff=0, bg=PANEL2, fg=FG, activebackground=SEL, activeforeground="#fff", bd=0)


class LineChart(tk.Canvas):
    """Простой линейный график на Canvas с подсказкой при наведении."""
    PAD = (86, 14, 16, 28)

    def __init__(self, master, height=260):
        super().__init__(master, bg=PANEL, highlightthickness=0, height=height)
        self.series, self.message, self.x_fmt, self.y_fmt, self.geo = [], "", "%d.%m", fmt_money, None
        self.bind("<Configure>", lambda e: self.redraw())
        self.bind("<Motion>", self._hover)
        self.bind("<Leave>", lambda e: self.delete("hover"))

    def set_series(self, series, message="", x_fmt="%d.%m"):
        self.series, self.message, self.x_fmt = series, message, x_fmt
        self.redraw()

    def redraw(self):
        self.delete("all")
        self.geo = None
        w, h = self.winfo_width(), self.winfo_height()
        if w < 60 or h < 60:
            return
        pts = [p for s in self.series for p in s["points"]]
        if len(pts) < 2:
            self.create_text(w / 2, h / 2, text=self.message or "Недостаточно данных", fill=MUTED, font=FONT)
            return
        l, t, r, b = self.PAD
        x0, x1 = min(p[0] for p in pts), max(p[0] for p in pts)
        y0, y1 = min(p[1] for p in pts), max(p[1] for p in pts)
        if y0 == y1:
            y0, y1 = y0 - abs(y0) * 0.05 - 1, y1 + abs(y1) * 0.05 + 1
        pad = (y1 - y0) * 0.06
        y0, y1 = y0 - pad, y1 + pad
        if x1 == x0:
            x1 += 1
        pw, ph = w - l - r, h - t - b
        sx = lambda x: l + (x - x0) / (x1 - x0) * pw
        sy = lambda y: t + (1 - (y - y0) / (y1 - y0)) * ph
        for i in range(5):
            y = sy(y0 + (y1 - y0) * i / 4)
            self.create_line(l, y, w - r, y, fill=GRID)
            self.create_text(l - 6, y, text=self.y_fmt(y0 + (y1 - y0) * i / 4), anchor="e", fill=MUTED, font=SMALL)
        for i in range(5):
            xv = x0 + (x1 - x0) * i / 4
            anchor = "nw" if i == 0 else "ne" if i == 4 else "n"
            self.create_text(sx(xv), h - b + 6, text=datetime.fromtimestamp(xv).strftime(self.x_fmt),
                             anchor=anchor, fill=MUTED, font=SMALL)
        if y0 < 0 < y1:
            self.create_line(l, sy(0), w - r, sy(0), fill=MUTED, dash=(4, 3))
        for idx, s in enumerate(self.series):
            data = sorted(s["points"])
            if len(data) >= 2:
                self.create_line(*[c for p in data for c in (sx(p[0]), sy(p[1]))], fill=s["color"], width=2)
            self.create_text(l + 10, t + 10 + idx * 15, text="━ " + s["name"], anchor="w", fill=s["color"], font=SMALL)
        self.geo = (sx, sy, l, t, w - r, h - b, x0, x1)

    def _hover(self, event):
        self.delete("hover")
        if not self.geo:
            return
        sx, sy, l, t, r, b, x0, x1 = self.geo
        if not l <= event.x <= r:
            return
        xv = x0 + (event.x - l) / (r - l) * (x1 - x0)
        rows, ts = [], None
        for s in self.series:
            if s["points"]:
                p = min(s["points"], key=lambda q: abs(q[0] - xv))
                ts = p[0]
                rows.append(f'{s["name"]}: {self.y_fmt(p[1])}')
                self.create_oval(sx(p[0]) - 3, sy(p[1]) - 3, sx(p[0]) + 3, sy(p[1]) + 3,
                                 fill=s["color"], outline="", tags="hover")
        if ts is None:
            return
        self.create_line(event.x, t, event.x, b, fill=MUTED, dash=(2, 3), tags="hover")
        stamp = "%d.%m.%Y %H:%M" if "%H" in self.x_fmt else "%d.%m.%Y"
        text = datetime.fromtimestamp(ts).strftime(stamp) + "\n" + "\n".join(rows)
        right_half = event.x > (l + r) / 2
        tid = self.create_text(event.x + (-12 if right_half else 12), t + 36, text=text, tags="hover",
                               anchor="ne" if right_half else "nw", fill=FG, font=SMALL, justify="left")
        x_a, y_a, x_b, y_b = self.bbox(tid)
        box = self.create_rectangle(x_a - 5, y_a - 3, x_b + 5, y_b + 3, fill=PANEL2, outline=BORDER, tags="hover")
        self.tag_lower(box, tid)


class MoneyEntry(ttk.Frame):
    """Ввод цены тремя полями: золото / серебро / медь."""

    def __init__(self, master):
        super().__init__(master)
        self.vars = [tk.StringVar(value="0") for _ in range(3)]
        for var, label, width in zip(self.vars, ("зол.", "сер.", "мед."), (9, 4, 4)):
            ttk.Entry(self, textvariable=var, width=width, justify="right").pack(side="left")
            ttk.Label(self, text=label, style="Muted.TLabel").pack(side="left", padx=(3, 10))

    def set(self, copper):
        gold, rest = divmod(int(round(copper or 0)), GOLD)
        silver, cop = divmod(rest, SILVER)
        for var, value in zip(self.vars, (gold, silver, cop)):
            var.set(str(value))

    def get(self):
        try:
            gold, silver, cop = (int(v.get().strip() or 0) for v in self.vars)
        except ValueError:
            raise ValueError("Цена должна состоять из целых чисел (золото, серебро, медь).") from None
        if min(gold, silver, cop) < 0:
            raise ValueError("Цена не может быть отрицательной.")
        return gold * GOLD + silver * SILVER + cop


# ───────────────────────────── вкладка «Рынок» ─────────────────────────────
COLS = [  # ключ, заголовок, ширина, формат
    ("minp", "Мин. цена", 88, fmt_money), ("mkt", "Market", 88, fmt_money), ("med", "Медиана", 88, fmt_money),
    ("avg30", "Ср. 30 д", 88, fmt_money), ("dev", "Откл. 30 д", 90, fmt_pct), ("chg24", "Δ 24 ч", 76, fmt_pct),
    ("sold_per_day", "Прод./день", 92, fmt_num), ("turnover", "Оборот/день", 104, fmt_money),
    ("stock_days", "Запас, дн", 86, lambda v: fmt_num(v, 0)), ("flip", "Флип", 70, fmt_pct),
    ("qty", "Кол-во", 70, fmt_int), ("n", "Лоты", 62, fmt_int), ("signal", "Сигнал", 120, str),
]
MODES = [  # название, фильтр, сортировка по умолчанию
    ("Все предметы", None, ("turnover", True)),
    ("Продавать сейчас", lambda it: it["signal"] == SIG_SELL, ("turnover", True)),
    ("Дёшево сейчас (для закупки)", lambda it: it["signal"] == SIG_BUY, ("dev", False)),
    ("Ходовые (от 3 прод./день)", lambda it: (it.get("sold_per_day") or 0) >= 3, ("turnover", True)),
    ("Растут за 24 ч (от +10%)", lambda it: (it.get("chg24") or 0) >= 10, ("chg24", True)),
    ("Падают за 24 ч (от −10%)", lambda it: (it.get("chg24") or 0) <= -10, ("chg24", False)),
    ("Флип от 15% (оценка)", lambda it: (it.get("flip") or -1e9) >= 15 and (it.get("sold_per_day") or 0) >= 1,
     ("flip", True)),
]


class MarketView(ttk.Frame):
    def __init__(self, master, app):
        super().__init__(master)
        self.app = app
        self.search, self.mode = tk.StringVar(), tk.StringVar(value=MODES[0][0])
        self.min_q, self.min_price, self.min_sold = tk.StringVar(value=QUALITY_FILTERS[0][0]), tk.StringVar(), tk.StringVar()
        self.sort_key, self.sort_desc, self._job = "turnover", True, None
        self._build()

    def _build(self):
        app = self.app
        bar1 = ttk.Frame(self, padding=(10, 10, 10, 2))
        bar1.pack(fill="x")

        def label(parent, text):
            ttk.Label(parent, text=text, style="Muted.TLabel").pack(side="left", padx=(8, 3))

        label(bar1, "Регион")
        region = ttk.Combobox(bar1, textvariable=app.region, values=["eu", "us"], width=5, state="readonly")
        region.pack(side="left")
        label(bar1, "Тип серверов")
        self.realm_box = ttk.Combobox(bar1, textvariable=app.realm, values=["A", "B", "C", "D", "E"], width=12, state="readonly")
        self.realm_box.pack(side="left")
        label(bar1, "Аукцион")
        faction = ttk.Combobox(bar1, textvariable=app.faction, values=[f[0] for f in FACTIONS], width=19, state="readonly")
        faction.pack(side="left")
        label(bar1, "Комиссия, %")
        spin = ttk.Spinbox(bar1, textvariable=app.cut, from_=0, to=50, increment=1, width=5, command=app.on_cut_change)
        spin.pack(side="left")
        spin.bind("<Return>", lambda e: app.on_cut_change())
        spin.bind("<FocusOut>", lambda e: app.on_cut_change())
        for box in (region, self.realm_box, faction):
            box.bind("<<ComboboxSelected>>", app.on_source_change)
        ttk.Button(bar1, text="Загрузить", style="Accent.TButton",
                   command=lambda: app.load_market(interactive=True)).pack(side="left", padx=(14, 4))
        ttk.Button(bar1, text="Обновить принудительно", command=app.force_reload).pack(side="left")
        ttk.Checkbutton(bar1, text="История цен (сигналы)", variable=app.use_history,
                        command=app.on_history_toggle).pack(side="left", padx=12)

        bar2 = ttk.Frame(self, padding=(10, 2, 10, 6))
        bar2.pack(fill="x")
        label(bar2, "Поиск")
        entry = ttk.Entry(bar2, textvariable=self.search, width=24)
        entry.pack(side="left")
        entry.bind("<KeyRelease>", lambda e: self.schedule_render())
        label(bar2, "Режим")
        mode = ttk.Combobox(bar2, textvariable=self.mode, values=[m[0] for m in MODES], width=28, state="readonly")
        mode.pack(side="left")
        mode.bind("<<ComboboxSelected>>", self.on_mode)
        quality = ttk.Combobox(bar2, textvariable=self.min_q, values=[q[0] for q in QUALITY_FILTERS], width=15, state="readonly")
        quality.pack(side="left", padx=(8, 0))
        quality.bind("<<ComboboxSelected>>", lambda e: self.render())
        label(bar2, "Цена от, g")
        price = ttk.Entry(bar2, textvariable=self.min_price, width=8)
        price.pack(side="left")
        label(bar2, "Прод./день от")
        sold = ttk.Entry(bar2, textvariable=self.min_sold, width=6)
        sold.pack(side="left")
        for widget in (price, sold):
            widget.bind("<KeyRelease>", lambda e: self.schedule_render())
        ttk.Label(bar2, text="2× клик — анализ · ПКМ — меню", style="Muted.TLabel").pack(side="right")

        cols = [c[0] for c in COLS]
        frame, self.tree, vsb = tree_with_scrollbars(self, columns=cols, show="tree headings", selectmode="browse")
        frame.pack(fill="both", expand=True, padx=10, pady=(0, 6))
        self.tree.heading("#0", text="Предмет", command=lambda: self.sort_by("name"))
        self.tree.column("#0", width=270, minwidth=200, stretch=False)
        for key, title, width, _ in COLS:
            self.tree.heading(key, text=title, command=lambda k=key: self.sort_by(k))
            self.tree.column(key, width=width, minwidth=50, anchor="center" if key == "signal" else "e", stretch=False)
        for q, color in QUALITY.items():
            self.tree.tag_configure(f"q{q}", foreground=color)
        self.tree.tag_configure("odd", background="#221c16")
        self.lazy = LazyIcons(app, self.tree, vsb, self._resolve_icon)

        self.menu = popup_menu(self)
        self.menu.add_command(label="Анализ предмета", command=self.open_selected)
        self.menu.add_command(label="Открыть на Umbral Market", command=self.open_site)
        self.menu.add_separator()
        self.menu.add_command(label="Записать покупку…", command=lambda: self.trade("buy"))
        self.menu.add_command(label="Записать продажу…", command=lambda: self.trade("sell"))
        self.tree.bind("<Double-1>", lambda e: self.open_selected())
        self.tree.bind("<Return>", lambda e: self.open_selected())
        self.tree.bind("<Button-3>", self.on_menu)
        self.tree.bind("<Button-2>", self.on_menu)
        self.update_headings()

    # --- фильтрация и сортировка ---
    def _resolve_icon(self, iid):
        try:
            it = self.app.items[int(iid)]
        except (ValueError, IndexError):
            return None
        return it.get("icon"), it.get("q")

    def schedule_render(self):
        if self._job:
            self.after_cancel(self._job)
        self._job = self.after(250, self.render)

    def on_mode(self, _event=None):
        _, _, (key, desc) = next(m for m in MODES if m[0] == self.mode.get())
        self.sort_key, self.sort_desc = key, desc
        self.render()

    def sort_by(self, key):
        self.sort_desc = not self.sort_desc if key == self.sort_key else key != "name"
        self.sort_key = key
        self.render()

    def update_headings(self):
        arrow = " ▼" if self.sort_desc else " ▲"
        self.tree.heading("#0", text="Предмет" + (arrow if self.sort_key == "name" else ""))
        for key, title, *_ in COLS:
            self.tree.heading(key, text=title + (arrow if key == self.sort_key else ""))

    def filtered(self):
        query = self.search.get().strip().lower()
        mode_fn = next(m[1] for m in MODES if m[0] == self.mode.get())
        min_q = dict(QUALITY_FILTERS).get(self.min_q.get(), 0)
        price = to_float(self.min_price.get())
        min_price = price * GOLD if price else 0
        min_sold = to_float(self.min_sold.get(), 0) or 0
        out = []
        for it in self.app.items:
            if query and query not in it["disp_l"] and query != str(it["id"]):
                continue
            if it["q"] < min_q or (it.get("mkt") or 0) < min_price or (it.get("sold_per_day") or 0) < min_sold:
                continue
            if mode_fn and not mode_fn(it):
                continue
            out.append(it)
        key = self.sort_key
        if key == "name":
            getter = lambda it: it["disp_l"]
        elif key == "signal":
            getter = lambda it: SIGNAL_RANK.get(it["signal"])
        else:
            getter = lambda it: it.get(key)
        valid = sorted((i for i in out if getter(i) is not None), key=getter, reverse=self.sort_desc)
        return valid + [i for i in out if getter(i) is None]

    def render(self):
        self._job = None
        items = self.filtered()
        total, items = len(items), items[:ROW_LIMIT]
        self.tree.delete(*self.tree.get_children())
        blank = self.app.blank
        for n, it in enumerate(items):
            tags = (f"q{it['q']}", "odd") if n % 2 else (f"q{it['q']}",)
            extra = {"image": blank} if blank else {}
            self.tree.insert("", "end", iid=str(it["_i"]), text=" " + it["disp"], tags=tags, **extra,
                             values=[fmt(it.get(key)) if key != "signal" else it.get("signal", "")
                                     for key, _, _, fmt in COLS])
        self.update_headings()
        self.lazy.schedule()
        self.app.show_summary(total, len(items))

    # --- действия ---
    def selected(self):
        sel = self.tree.selection()
        if sel:
            try:
                return self.app.items[int(sel[0])]
            except (ValueError, IndexError):
                pass
        return None

    def on_menu(self, event):
        iid = self.tree.identify_row(event.y)
        if iid:
            self.tree.selection_set(iid)
            self.menu.tk_popup(event.x_root, event.y_root)

    def open_selected(self):
        it = self.selected()
        if it:
            self.app.open_detail(it)

    def open_site(self):
        it = self.selected()
        if it:
            webbrowser.open(ITEM_PAGE.format(id=it["id"]))

    def trade(self, side):
        it = self.selected()
        if it:
            self.app.open_trade(side, item=it)


# ───────────────────────────── вкладка «Предмет» ─────────────────────────────
STAT_DEFS = [("minp", "Мин. цена"), ("mkt", "Market value"), ("med", "Медиана"), ("net", "Чистыми с AH (Market)"),
             ("chg24", "Δ за 24 ч"), ("avg30", "Среднее за 30 дней"), ("dev", "Откл. от среднего 30 д"),
             ("spd", "Продаж в день"), ("turnover", "Оборот в день"), ("stock", "Запас, дней"),
             ("qty", "Кол-во / лотов"), ("flip", "Флип (оценка)")]
PERIODS = [("24 ч", "24h"), ("7 дней", "7d"), ("30 дней", "30d"), ("Всё (≈90 д)", "all")]


class DetailView(ttk.Frame):
    def __init__(self, master, app):
        super().__init__(master, padding=12)
        self.app, self.item, self.token = app, None, 0
        self.hourly = self.daily = None
        self.period, self.photo = tk.StringVar(value="7d"), None
        self._build()
        self.show(None)

    def _build(self):
        head = ttk.Frame(self)
        head.pack(fill="x")
        self.icon_lbl = ttk.Label(head)
        self.icon_lbl.pack(side="left", padx=(0, 12))
        box = ttk.Frame(head)
        box.pack(side="left", fill="x", expand=True)
        self.name_lbl = ttk.Label(box, style="Name.TLabel", cursor="hand2")
        self.name_lbl.pack(anchor="w")
        self.name_lbl.bind("<Button-1>", lambda e: self.open_site())
        self.sub_lbl = ttk.Label(box, style="Muted.TLabel")
        self.sub_lbl.pack(anchor="w")
        btns = ttk.Frame(head)
        btns.pack(side="right")
        self.site_btn = ttk.Button(btns, text="Страница на Umbral Market", command=self.open_site)
        self.site_btn.pack(side="left", padx=4)
        ttk.Button(btns, text="+ Покупка", command=lambda: self.trade("buy")).pack(side="left", padx=4)
        ttk.Button(btns, text="+ Продажа", command=lambda: self.trade("sell")).pack(side="left", padx=4)

        grid = ttk.Frame(self, padding=(0, 10))
        grid.pack(fill="x")
        self.stat = {}
        for i, (key, title) in enumerate(STAT_DEFS):
            cell = ttk.Frame(grid, style="Card.TFrame", padding=(10, 6))
            cell.grid(row=i // 6, column=i % 6, sticky="nsew", padx=3, pady=3)
            grid.columnconfigure(i % 6, weight=1, uniform="stat")
            ttk.Label(cell, text=title, style="CardTitle.TLabel").pack(anchor="w")
            self.stat[key] = ttk.Label(cell, text="—", style="Card.TLabel", font=FONT_B, background=PANEL)
            self.stat[key].pack(anchor="w")

        bar = ttk.Frame(self)
        bar.pack(fill="x")
        ttk.Label(bar, text="График цены:", style="Muted.TLabel").pack(side="left", padx=(0, 8))
        for text, value in PERIODS:
            ttk.Radiobutton(bar, text=text, value=value, variable=self.period, command=self.update_chart).pack(side="left", padx=4)
        self.chart = LineChart(self)
        self.chart.pack(fill="both", expand=True, pady=6)
        self.text = tk.Text(self, height=9, bg=PANEL, fg=FG, relief="flat", wrap="word", padx=12, pady=8,
                            font=FONT, highlightthickness=0, state="disabled")
        self.text.pack(fill="x")
        self.text.tag_configure("h", foreground=GOLD_C, font=FONT_B, spacing3=4)
        self.text.tag_configure("good", foreground=GOOD, spacing3=4)
        self.text.tag_configure("warn", foreground=BAD, spacing3=4)
        self.text.tag_configure("p", spacing3=4)
        self.text.tag_configure("muted", foreground=MUTED)

    # --- отображение ---
    def show(self, item):
        self.item, self.hourly, self.daily = item, None, None
        self.token += 1
        self.render_header()
        self.render_stats()
        self.render_insights()
        if not item:
            self.chart.set_series([], "Выберите предмет в таблице рынка (двойной клик) или в кабинете")
            return
        self.chart.set_series([], "Загружаю историю…")
        if item.get("id") is not None and self.app.house:
            self.fetch_history()
        else:
            self.chart.set_series([], "Загрузите рынок, чтобы увидеть историю цен")

    def refresh(self):
        """Рынок или комиссия изменились — перечитываем предмет из свежих данных."""
        if not self.item or self.item.get("id") is None:
            return
        fresh = self.app.by_id.get(self.item["id"])
        if fresh and fresh is not self.item:
            self.item = fresh
        self.render_header()
        self.render_stats()
        self.render_insights()

    def render_header(self):
        it = self.item
        if not it:
            self.name_lbl.configure(text="Предмет не выбран", foreground=MUTED)
            self.sub_lbl.configure(text="")
            self.icon_lbl.configure(image="")
            return
        self.name_lbl.configure(text=it.get("disp") or it.get("name", "?"), foreground=QUALITY.get(it.get("q"), FG))
        bits = []
        if it.get("id") is not None:
            bits.append(f"ID {it['id']}")
        if it.get("ilvl"):
            bits.append(f"ilvl {it['ilvl']}")
        if it.get("req"):
            bits.append(f"треб. ур. {it['req']}")
        self.sub_lbl.configure(text="  ·  ".join(bits) + ("   (нажмите на название — страница на сайте)" if bits else ""))
        photo = self.app.icons.get(it.get("icon"), 56, it.get("q"), on_ready=self._set_icon) if HAVE_PIL else None
        if photo:
            self._set_icon(photo)
        else:
            self.icon_lbl.configure(image="")

    def _set_icon(self, photo):
        self.photo = photo
        self.icon_lbl.configure(image=photo)

    def render_stats(self):
        it, cut = self.item or {}, self.app.cut_pct()
        mkt = it.get("mkt")
        vals = {"minp": fmt_money(it.get("minp"), True), "mkt": fmt_money(mkt, True), "med": fmt_money(it.get("med"), True),
                "net": fmt_money(mkt * (1 - cut / 100) if mkt else None, True), "chg24": fmt_pct(it.get("chg24")),
                "avg30": fmt_money(it.get("avg30"), True), "dev": fmt_pct(it.get("dev")),
                "spd": fmt_num(it.get("sold_per_day")), "turnover": fmt_money(it.get("turnover")),
                "stock": fmt_num(it.get("stock_days"), 0), "qty": f"{fmt_int(it.get('qty'))} / {fmt_int(it.get('n'))}",
                "flip": fmt_pct(it.get("flip"))}
        for key, label in self.stat.items():
            color = FG
            if key in ("chg24", "dev", "flip") and it.get(key) is not None:
                color = GOOD if it[key] > 0 else BAD if it[key] < 0 else FG
            label.configure(text=vals[key], foreground=color)

    def render_insights(self):
        self.text.configure(state="normal")
        self.text.delete("1.0", "end")
        if self.item:
            self.text.insert("end", "Когда и что делать\n", "h")
            for tag, line in build_insights(self.item, self.hourly, self.daily, self.app.cut_pct()):
                self.text.insert("end", "• " + line + "\n", tag)
        self.text.configure(state="disabled")

    def fetch_history(self):
        token, it = self.token, self.item
        bkey = it.get("bkey", "")

        def got(kind):
            def inner(payload):
                if token != self.token:
                    return
                setattr(self, kind, norm_points(payload))
                self.update_chart()
                self.render_insights()
            return inner

        def failed(exc):
            if token == self.token:
                self.chart.set_series([], f"История недоступна: {exc}")

        self.app.get_history(it["id"], bkey, "7d", got("hourly"), failed)
        self.app.get_history(it["id"], bkey, "all", got("daily"), failed)

    def update_chart(self):
        period = self.period.get()
        src = self.hourly if period in ("24h", "7d") else self.daily
        if src is None:
            return self.chart.set_series([], "Загружаю историю…")
        if not src:
            return self.chart.set_series([], "История для этого предмета недоступна")
        if period in ("24h", "30d"):
            span = 86400 if period == "24h" else 30 * 86400
            src = [p for p in src if p["ts"] >= src[-1]["ts"] - span]
        self.chart.set_series(
            [{"name": "Market value", "color": GOLD_C, "points": [(p["ts"], p["mkt"]) for p in src if p.get("mkt")]},
             {"name": "Мин. цена", "color": "#6fa8dc", "points": [(p["ts"], p["minp"]) for p in src if p.get("minp")]}],
            "Нет точек за этот период", "%d.%m %H:%M" if period in ("24h", "7d") else "%d.%m")

    def open_site(self):
        if self.item and self.item.get("id") is not None:
            webbrowser.open(ITEM_PAGE.format(id=self.item["id"]))

    def trade(self, side):
        if self.item:
            self.app.open_trade(side, item=self.item)


# ───────────────────────────── диалог сделки ─────────────────────────────
class TradeDialog(tk.Toplevel):
    def __init__(self, app, on_save, side="buy", item=None, trade=None):
        super().__init__(app.root)
        self.app, self.on_save, self.trade = app, on_save, trade
        self.title("Сделка" if not trade else "Изменить сделку")
        self.configure(bg=BG, padx=16, pady=14)
        self.resizable(False, False)
        self.transient(app.root)
        self.meta = {"item_id": None, "icon": None, "quality": None}
        self.side, self.name, self.qty = tk.StringVar(value=side), tk.StringVar(), tk.StringVar(value="1")
        self.fee, self.char = tk.StringVar(), tk.StringVar(value=app.settings.get("character", ""))
        self.date = tk.StringVar(value=datetime.now().strftime("%Y-%m-%d %H:%M"))
        self.note, self.total = tk.StringVar(), tk.StringVar()

        row = ttk.Frame(self)
        row.grid(row=0, column=0, columnspan=2, sticky="w", pady=(0, 8))
        for text, value in (("Покупка", "buy"), ("Продажа", "sell")):
            ttk.Radiobutton(row, text=text, value=value, variable=self.side, command=self._side_changed).pack(side="left", padx=(0, 14))

        def field(r, text, widget):
            ttk.Label(self, text=text, style="Muted.TLabel").grid(row=r, column=0, sticky="w", pady=4, padx=(0, 12))
            widget.grid(row=r, column=1, sticky="w", pady=4)

        self.name_box = ttk.Combobox(self, textvariable=self.name, width=42)
        self.name_box.bind("<KeyRelease>", self._suggest)
        self.name_box.bind("<<ComboboxSelected>>", self._picked)
        field(1, "Предмет", self.name_box)
        field(2, "Количество", ttk.Entry(self, textvariable=self.qty, width=10))
        price_row = ttk.Frame(self)
        self.price = MoneyEntry(price_row)
        self.price.pack(side="left")
        ttk.Button(price_row, text="С рынка", command=self._from_market).pack(side="left")
        field(3, "Цена за 1 шт.", price_row)
        field(4, "Комиссия AH, %", ttk.Entry(self, textvariable=self.fee, width=8))
        field(5, "Персонаж", ttk.Combobox(self, textvariable=self.char, values=app.ledger_db.characters(), width=24))
        field(6, "Дата и время", ttk.Entry(self, textvariable=self.date, width=20))
        field(7, "Заметка", ttk.Entry(self, textvariable=self.note, width=44))
        ttk.Label(self, textvariable=self.total, foreground=GOLD_C).grid(row=8, column=0, columnspan=2, sticky="w", pady=(8, 2))
        buttons = ttk.Frame(self)
        buttons.grid(row=9, column=0, columnspan=2, sticky="e", pady=(10, 0))
        ttk.Button(buttons, text="Отмена", command=self.destroy).pack(side="right", padx=(8, 0))
        ttk.Button(buttons, text="Сохранить", style="Accent.TButton", command=self._save).pack(side="right")

        if trade:
            self.meta = {k: trade.get(k) for k in self.meta}
            self.name.set(trade["item_name"])
            self.qty.set(str(trade["qty"]))
            self.price.set(trade["unit_price"])
            self.fee.set(f"{trade['fee_pct']:g}")
            self.char.set(trade["character"])
            self.date.set(datetime.fromtimestamp(trade["ts"]).strftime("%Y-%m-%d %H:%M"))
            self.note.set(trade["note"])
        else:
            self.fee.set(f"{app.cut_pct():g}" if side == "sell" else "0")
            if item:
                self._take_item(item)
        for var in (self.side, self.qty, self.fee, *self.price.vars):
            var.trace_add("write", lambda *a: self._preview())
        self._preview()
        self.grab_set()
        self.name_box.focus_set()

    def _take_item(self, it):
        self.name.set(it.get("disp") or it.get("name", ""))
        self.meta = {"item_id": it.get("id"), "icon": it.get("icon"), "quality": it.get("q")}
        self._from_market()

    def _market_item(self):
        return self.app.by_name.get(self.name.get().strip().lower())

    def _from_market(self):
        it = self._market_item()
        if it:
            self.price.set(it.get("mkt") if self.side.get() == "sell" else it.get("minp"))

    def _suggest(self, _event=None):
        query = self.name.get().strip().lower()
        if len(query) >= 2:
            hits = [it for it in self.app.items if query in it["disp_l"]]
            hits.sort(key=lambda it: -(it.get("sold_per_day") or 0))
            self.name_box["values"] = list(dict.fromkeys(it["disp"] for it in hits))[:30]

    def _picked(self, _event=None):
        it = self._market_item()
        if it:
            self._take_item(it)

    def _side_changed(self):
        self.fee.set(f"{self.app.cut_pct():g}" if self.side.get() == "sell" else "0")

    def _preview(self):
        try:
            qty, price = int(self.qty.get()), self.price.get()
            fee = to_float(self.fee.get(), 0) or 0
        except ValueError:
            self.total.set("")
            return
        gross = qty * price
        text = f"Итого: {fmt_money(gross, True)}"
        if self.side.get() == "sell":
            text += f"   ·   после комиссии: {fmt_money(gross * (1 - fee / 100), True)}"
        self.total.set(text)

    def _save(self):
        try:
            name = self.name.get().strip()
            if not name:
                raise ValueError("Укажите предмет.")
            try:
                qty = int(self.qty.get())
            except ValueError:
                raise ValueError("Количество должно быть целым числом.") from None
            if qty <= 0:
                raise ValueError("Количество должно быть больше нуля.")
            price = self.price.get()
            if price <= 0:
                raise ValueError("Укажите цену за 1 шт.")
            fee = to_float(self.fee.get())
            if fee is None or not 0 <= fee <= 100:
                raise ValueError("Комиссия — число от 0 до 100.")
            try:
                ts = int(datetime.strptime(self.date.get().strip(), "%Y-%m-%d %H:%M").timestamp())
            except ValueError:
                raise ValueError("Дата должна быть в формате ГГГГ-ММ-ДД ЧЧ:ММ.") from None
        except ValueError as error:
            messagebox.showerror("Проверьте данные", str(error), parent=self)
            return
        it = self._market_item()
        if it:
            self.meta = {"item_id": it["id"], "icon": it.get("icon"), "quality": it["q"]}
        self.app.settings["character"] = self.char.get().strip()
        self.on_save({"ts": ts, "side": self.side.get(), "item_name": name, "qty": qty, "unit_price": price,
                      "fee_pct": fee if self.side.get() == "sell" else 0.0, "character": self.char.get().strip(),
                      "note": self.note.get().strip(), **self.meta})
        self.destroy()


# ───────────────────────────── вкладка «Кабинет» ─────────────────────────────
class LedgerView(ttk.Frame):
    PERIODS = [("Всё время", None), ("Сегодня", 0), ("7 дней", 7), ("30 дней", 30)]

    def __init__(self, master, app):
        super().__init__(master, padding=10)
        self.app = app
        self.period, self.char = tk.StringVar(value="Всё время"), tk.StringVar(value="Все персонажи")
        self.only_open, self.trades, self.positions = tk.BooleanVar(value=False), {}, {}
        self._build()

    def _build(self):
        app = self.app
        bar = ttk.Frame(self)
        bar.pack(fill="x")
        ttk.Button(bar, text="+ Покупка", command=lambda: app.open_trade("buy")).pack(side="left")
        ttk.Button(bar, text="+ Продажа", style="Accent.TButton", command=lambda: app.open_trade("sell")).pack(side="left", padx=6)
        ttk.Button(bar, text="Изменить", command=self.edit_selected).pack(side="left")
        ttk.Button(bar, text="Удалить", command=self.delete_selected).pack(side="left", padx=6)
        ttk.Button(bar, text="Экспорт CSV", command=self.export_csv).pack(side="left")
        self.char_box = ttk.Combobox(bar, textvariable=self.char, width=20, state="readonly", values=["Все персонажи"])
        self.char_box.pack(side="right")
        period = ttk.Combobox(bar, textvariable=self.period, width=12, state="readonly", values=[p[0] for p in self.PERIODS])
        period.pack(side="right", padx=8)
        for box in (self.char_box, period):
            box.bind("<<ComboboxSelected>>", lambda e: self.refresh())

        cards = ttk.Frame(self, padding=(0, 10))
        cards.pack(fill="x")
        self.cards = {}
        for i, (key, title) in enumerate([("spent", "Потрачено на покупки"), ("revenue", "Выручка (после комиссии)"),
                                          ("profit", "Прибыль (реализованная)"), ("roi", "ROI (по купленному)"),
                                          ("count", "Сделок"), ("stock", "Остатки по рынку (нетто)")]):
            card = ttk.Frame(cards, style="Card.TFrame", padding=(14, 8))
            card.grid(row=0, column=i, sticky="nsew", padx=3)
            cards.columnconfigure(i, weight=1, uniform="card")
            ttk.Label(card, text=title, style="CardTitle.TLabel").pack(anchor="w")
            self.cards[key] = ttk.Label(card, text="—", style="CardValue.TLabel")
            self.cards[key].pack(anchor="w")

        nb = ttk.Notebook(self)
        nb.pack(fill="both", expand=True)
        # сделки
        tab = ttk.Frame(nb)
        nb.add(tab, text="Сделки")
        cols = ("date", "side", "qty", "unit", "total", "fee", "profit", "char", "note")
        frame, self.trade_tree, vsb = tree_with_scrollbars(tab, columns=cols, show="tree headings", selectmode="browse")
        frame.pack(fill="both", expand=True)
        self._configure_tree(self.trade_tree, "Предмет", 300, [("date", "Дата", 120, "w"), ("side", "Тип", 90, "w"),
                    ("qty", "Кол-во", 70, "e"), ("unit", "Цена за шт.", 120, "e"), ("total", "Сумма", 130, "e"),
                    ("fee", "Комиссия", 90, "e"), ("profit", "Профит", 130, "e"), ("char", "Персонаж", 120, "w"),
                    ("note", "Заметка", 260, "w")])
        self.trade_tree.tag_configure("buy", foreground="#e6c07b")
        self.trade_tree.tag_configure("sell", foreground=GOOD)
        self.trade_lazy = LazyIcons(app, self.trade_tree, vsb, lambda iid: self._icon_of(self.trades.get(iid)))
        self.trade_tree.bind("<Double-1>", lambda e: self.edit_selected())
        self.trade_tree.bind("<Delete>", lambda e: self.delete_selected())
        # позиции
        tab = ttk.Frame(nb)
        nb.add(tab, text="Позиции и итоги")
        top = ttk.Frame(tab, padding=(0, 6))
        top.pack(fill="x")
        ttk.Checkbutton(top, text="Только с остатком", variable=self.only_open, command=self.refresh).pack(side="left")
        ttk.Label(top, text="Двойной клик — анализ предмета. Себестоимость — по средней цене покупок.",
                  style="Muted.TLabel").pack(side="right")
        frame, self.pos_tree, vsb = tree_with_scrollbars(tab, columns=("qty", "avg", "mkt", "unreal", "real", "signal", "advice"),
                                                         show="tree headings", selectmode="browse")
        frame.pack(fill="both", expand=True)
        self._configure_tree(self.pos_tree, "Предмет", 300, [("qty", "Остаток", 80, "e"), ("avg", "Ср. закупка", 120, "e"),
                    ("mkt", "Рынок, нетто", 120, "e"), ("unreal", "Нереализ. P/L", 130, "e"),
                    ("real", "Реализ. прибыль", 146, "e"), ("signal", "Сигнал", 120, "center"),
                    ("advice", "Рекомендация", 260, "w")])
        self.pos_tree.tag_configure("pos", foreground=GOOD)
        self.pos_tree.tag_configure("neg", foreground=BAD)
        self.pos_lazy = LazyIcons(app, self.pos_tree, vsb, lambda iid: self._icon_of(self.positions.get(iid)))
        self.pos_tree.bind("<Double-1>", lambda e: self.open_position())
        # график
        tab = ttk.Frame(nb)
        nb.add(tab, text="График прибыли")
        self.chart = LineChart(tab)
        self.chart.pack(fill="both", expand=True, padx=4, pady=4)
        self.menu = popup_menu(self)
        self.menu.add_command(label="Изменить", command=self.edit_selected)
        self.menu.add_command(label="Удалить", command=self.delete_selected)
        self.trade_tree.bind("<Button-3>", self._on_menu)

    def _configure_tree(self, tree, first_title, first_width, columns):
        tree.heading("#0", text=first_title)
        tree.column("#0", width=first_width, minwidth=180, stretch=False)
        for key, title, width, anchor in columns:
            tree.heading(key, text=title)
            tree.column(key, width=width, minwidth=50, anchor=anchor, stretch=False)

    @staticmethod
    def _icon_of(row):
        return (row.get("icon"), row.get("quality")) if row else None

    def _on_menu(self, event):
        iid = self.trade_tree.identify_row(event.y)
        if iid:
            self.trade_tree.selection_set(iid)
            self.menu.tk_popup(event.x_root, event.y_root)

    def since(self):
        days = dict(self.PERIODS)[self.period.get()]
        if days is None:
            return None
        if days == 0:
            return int(datetime.now().replace(hour=0, minute=0, second=0, microsecond=0).timestamp())
        return int((datetime.now() - timedelta(days=days)).timestamp())

    def refresh(self):
        app, cut = self.app, self.app.cut_pct()
        chars = ["Все персонажи"] + app.ledger_db.characters()
        self.char_box["values"] = chars
        if self.char.get() not in chars:
            self.char.set(chars[0])
        trades = app.ledger_db.all(None if self.char.get() == chars[0] else self.char.get())
        positions, events, trade_profit = compute_positions(trades)
        since = self.since()
        view = [t for t in trades if since is None or t["ts"] >= since]
        ev = [e for e in events if since is None or e["ts"] >= since]
        spent = sum(trade_gross(t) for t in view if t["side"] == "buy")
        revenue = sum(trade_net(t) for t in view if t["side"] == "sell")
        profit = sum(e["profit"] for e in ev)
        paid = [e for e in ev if e["basis"] > 0]
        basis = sum(e["basis"] for e in paid)
        stock = 0.0
        for p in positions.values():
            item = app.item_for(p)
            if p["qty"] > 0 and item and item.get("mkt"):
                stock += p["qty"] * item["mkt"] * (1 - cut / 100)
        self.cards["spent"].configure(text=fmt_money(spent))
        self.cards["revenue"].configure(text=fmt_money(revenue))
        self.cards["profit"].configure(text=fmt_money(profit), foreground=GOOD if profit > 0 else BAD if profit < 0 else GOLD_C)
        self.cards["roi"].configure(text=fmt_pct(sum(e["profit"] for e in paid) / basis * 100) if basis > 0 else "—")
        self.cards["count"].configure(text=str(len(view)))
        self.cards["stock"].configure(text=fmt_money(stock) if stock else "—")

        self.trades = {str(t["id"]): t for t in view}
        self.trade_tree.delete(*self.trade_tree.get_children())
        for t in reversed(view):
            gross = trade_gross(t)
            extra = {"image": app.blank} if app.blank else {}
            self.trade_tree.insert("", "end", iid=str(t["id"]), text=" " + t["item_name"], tags=(t["side"],), **extra, values=(
                datetime.fromtimestamp(t["ts"]).strftime("%d.%m.%y %H:%M"), "Покупка" if t["side"] == "buy" else "Продажа",
                fmt_int(t["qty"]), fmt_money(t["unit_price"], True), fmt_money(gross), f"{t['fee_pct']:g}%" if t["side"] == "sell" else "",
                fmt_money(trade_profit[t["id"]]) if t["side"] == "sell" else "", t["character"], t["note"]))

        self.positions = {}
        self.pos_tree.delete(*self.pos_tree.get_children())
        rows = [p for p in positions.values() if p["qty"] > 0 or (p["sold"] and not self.only_open.get())]
        rows.sort(key=lambda p: (p["qty"] <= 0, -p["realized"]))
        for n, p in enumerate(rows):
            iid = f"p{n}"
            self.positions[iid] = p
            item = app.item_for(p)
            avg = p["cost"] / p["qty"] if p["qty"] > 0 else None
            net = item["mkt"] * (1 - cut / 100) if item and item.get("mkt") else None
            unreal = p["qty"] * (net - avg) if p["qty"] > 0 and net is not None else None
            tag = ("pos",) if (unreal or p["realized"]) > 0 else ("neg",) if (unreal or p["realized"]) < 0 else ()
            extra = {"image": app.blank} if app.blank else {}
            self.pos_tree.insert("", "end", iid=iid, text=" " + p["name"], tags=tag, **extra, values=(
                fmt_int(p["qty"]), fmt_money(avg, True) if avg is not None else "—", fmt_money(net, True) if net else "—",
                fmt_money(unreal) if unreal is not None else "—", fmt_money(p["realized"]) if p["sold"] else "—",
                (item or {}).get("signal", ""), advise(p, item, cut)))

        points, running = [], 0.0
        for e in sorted(ev, key=lambda e: e["ts"]):
            if not points:
                points.append((e["ts"] - 3600, 0.0))
            running += e["profit"]
            points.append((e["ts"], running))
        self.chart.set_series([{"name": "Прибыль нарастающим итогом", "color": GOLD_C, "points": points}],
                              "Пока нет проданных предметов — запишите продажу, и здесь появится график", "%d.%m.%y")
        self.trade_lazy.schedule()
        self.pos_lazy.schedule()

    def _selected_trade(self):
        sel = self.trade_tree.selection()
        return self.trades.get(sel[0]) if sel else None

    def edit_selected(self):
        trade = self._selected_trade()
        if trade:
            self.app.open_trade(trade["side"], trade=trade)
        else:
            messagebox.showinfo("Изменить сделку", "Выберите сделку на вкладке «Сделки».")

    def delete_selected(self):
        trade = self._selected_trade()
        if trade and messagebox.askyesno("Удалить сделку", f"Удалить запись «{trade['item_name']}»?", parent=self):
            self.app.ledger_db.delete(trade["id"])
            self.refresh()

    def open_position(self):
        sel = self.pos_tree.selection()
        if sel:
            self.app.open_detail(self.app.item_for(self.positions[sel[0]], stub=True))

    def export_csv(self):
        path = filedialog.asksaveasfilename(parent=self, defaultextension=".csv", initialfile="сделки_wow_forever.csv",
                                            filetypes=[("CSV", "*.csv")])
        if not path:
            return
        trades = self.app.ledger_db.all()
        _, _, trade_profit = compute_positions(trades)
        with open(path, "w", newline="", encoding="utf-8-sig") as fh:
            writer = csv.writer(fh, delimiter=";")
            writer.writerow(["Дата", "Тип", "Предмет", "ID", "Кол-во", "Цена за шт. (медь)", "Цена за шт. (gold)",
                             "Комиссия %", "Сумма (медь)", "После комиссии (медь)", "Профит (медь)", "Персонаж", "Заметка"])
            for t in trades:
                sell = t["side"] == "sell"
                writer.writerow([datetime.fromtimestamp(t["ts"]).strftime("%Y-%m-%d %H:%M"), "продажа" if sell else "покупка",
                                 t["item_name"], t["item_id"] or "", t["qty"], t["unit_price"],
                                 f"{t['unit_price'] / GOLD:.4f}".replace(".", ","), t["fee_pct"] if sell else "",
                                 trade_gross(t), round(trade_net(t)), round(trade_profit[t["id"]]) if sell else "",
                                 t["character"], t["note"]])
        self.app.set_status(f"Экспортировано сделок: {len(trades)} → {path}")


# ───────────────────────────── приложение ─────────────────────────────
class App:
    def __init__(self, root):
        self.root = root
        root.title(f"{APP_NAME} {APP_VERSION}")
        root.geometry("1440x820")
        root.minsize(1060, 620)
        apply_theme(root)
        self.settings = read_json(SETTINGS_PATH, {}) or {}
        self.bg, self.icons = Bg(root), IconStore(self)
        self.ledger_db = Ledger(DB_PATH)
        self.blank = tk.PhotoImage(width=ICON_PX, height=ICON_PX) if HAVE_PIL else None
        self.items, self.by_id, self.by_name, self.avg30 = [], {}, {}, {}
        self.house = self.scan_ts = self.fetched = self.meta = None
        self.hist_cache, self.sets_info = {}, {}
        self.token, self.interactive = 0, False

        self.region = tk.StringVar(value=self.settings.get("region", "eu"))
        self.realm = tk.StringVar(value=self.settings.get("set", "B"))
        saved = self.settings.get("faction", "alliance")
        self.faction = tk.StringVar(value=next((n for n, k in FACTIONS if k == saved), FACTIONS[0][0]))
        self.cut = tk.DoubleVar(value=FACTION_CUT[self.faction_key()])
        self.use_history = tk.BooleanVar(value=self.settings.get("history", True))
        self.status = tk.StringVar(value="Готов к загрузке")

        self.nb = ttk.Notebook(root)
        self.nb.pack(fill="both", expand=True, padx=6, pady=(6, 0))
        self.market, self.detail, self.ledger = MarketView(self.nb, self), DetailView(self.nb, self), LedgerView(self.nb, self)
        self.nb.add(self.market, text="Рынок")
        self.nb.add(self.detail, text="Анализ предмета")
        self.nb.add(self.ledger, text="Кабинет (мои сделки)")

        foot = ttk.Frame(root, padding=(10, 4))
        foot.pack(fill="x")
        self.status_lbl = ttk.Label(foot, textvariable=self.status, style="Muted.TLabel")
        self.status_lbl.pack(side="left")
        credit = ttk.Label(foot, text="Data by Umbral Market", style="Link.TLabel", cursor="hand2")
        credit.pack(side="right")
        credit.bind("<Button-1>", lambda e: webbrowser.open(SITE_HOME))
        ttk.Label(foot, text="Иконки © Blizzard Entertainment   ·   ", style="Muted.TLabel").pack(side="right")

        if not HAVE_PIL:
            self.set_status("Иконки отключены: установите Pillow (pip install pillow). Остальное работает.")
        root.protocol("WM_DELETE_WINDOW", self.on_close)
        self.ledger.refresh()
        self.load_houses()
        self.load_market()

    # --- вспомогательное ---
    def faction_key(self):
        return dict(FACTIONS).get(self.faction.get(), "alliance")

    def realm_key(self):
        return (self.realm.get().split() or ["B"])[0]

    def cut_pct(self):
        try:
            return max(0.0, min(100.0, float(self.cut.get())))
        except (tk.TclError, ValueError):
            return FACTION_CUT[self.faction_key()]

    def set_status(self, text, error=False):
        self.status.set(text)
        self.status_lbl.configure(foreground=BAD if error else MUTED)

    def show_summary(self, total, shown):
        if not self.items:
            return
        region, rset, faction = self.meta
        label = self.sets_info.get(rset, {}).get("label", rset)
        scan = datetime.fromtimestamp(self.scan_ts).strftime("%d.%m %H:%M") if self.scan_ts else "?"
        age = f", из кэша ({int((time.time() - self.fetched) / 60)} мин назад)" if self.fetched and time.time() - self.fetched > 90 else ""
        more = f" (первые {shown})" if shown < total else ""
        hist = "" if self.avg30 or not self.use_history.get() else " · история загружается…"
        self.set_status(f"{region.upper()} · {label} · {self.faction.get()} · показано {total}{more} из {len(self.items)} · "
                        f"данные Blizzard от {scan}{age}{hist}")

    def item_for(self, position, stub=False):
        """Рыночные данные позиции кабинета (или заглушка, чтобы открыть анализ без рынка)."""
        item = self.by_id.get(position["item_id"]) if position.get("item_id") is not None else None
        item = item or self.by_name.get(position["name"].strip().lower())
        if item or not stub:
            return item
        return {"id": position.get("item_id"), "name": position["name"], "disp": position["name"], "icon": position.get("icon"),
                "q": position["quality"] if position.get("quality") is not None else 1, "bkey": ""}

    # --- загрузка данных ---
    def load_houses(self):
        region = self.region.get()

        def ok(payload):
            sets = {s["set"]: s for s in payload.get("sets", []) if "set" in s}
            if region != self.region.get() or not sets:
                return
            self.sets_info = sets
            values = [f"{k} · {s.get('label', '')}" + (" (пусто)" if s.get("empty") else "") for k, s in sorted(sets.items())]
            self.market.realm_box["values"] = values
            current = self.realm_key()
            self.realm.set(next((v for v in values if v.split()[0] == current), values[0]))
        self.bg.submit(lambda: api_get("houses", region=region), ok=ok, err=lambda e: None)

    def on_source_change(self, _event=None):
        """Сменили регион / тип серверов / аукцион: комиссия по умолчанию и перезагрузка (из кэша, если он свежий)."""
        region_changed = self.meta is not None and self.region.get() != self.meta[0]
        self.cut.set(FACTION_CUT[self.faction_key()])
        if region_changed:
            self.load_houses()
        self.load_market(interactive=True)

    def on_cut_change(self):
        self.recompute()
        self.market.render()
        self.ledger.refresh()
        self.detail.refresh()

    def on_history_toggle(self):
        if self.use_history.get() and self.items and not self.avg30:
            self.load_history(self.token)
        elif not self.use_history.get():
            self.avg30 = {}
            self.on_cut_change()

    def force_reload(self):
        path = self.cache_file()
        data = read_json(path)
        age = time.time() - data.get("_fetched", 0) if isinstance(data, dict) else None
        if age is not None and age < 600 and not messagebox.askyesno(
                "Обновить принудительно?", f"Данные загружены {int(age / 60)} мин назад. Blizzard публикует каждый аукцион "
                "примерно раз в час, а Umbral Market просит не опрашивать чаще. Всё равно обновить?"):
            return
        self.load_market(force=True, interactive=True)

    def cache_file(self):
        return CACHE_DIR / f"items_{self.region.get()}_{self.realm_key()}_{self.faction_key()}.json"

    def load_market(self, force=False, interactive=False):
        region, rset, faction = self.region.get(), self.realm_key(), self.faction_key()
        self.token += 1
        token, path = self.token, self.cache_file()
        self.interactive = interactive
        if not force:
            cached = read_cache(path, MARKET_TTL)
            if cached:
                return self._apply_market(cached, token)
        self.set_status("Загружаю данные рынка…")

        def work():
            payload = api_get("items", region=region, set=rset, faction=faction)
            parse_items(payload)  # проверяем структуру до записи в кэш
            payload["_fetched"] = time.time()
            write_json(path, payload)
            return payload
        self.bg.submit(work, ok=lambda p: self._apply_market(p, token), err=lambda e: self._market_error(e, token))

    def _market_error(self, error, token):
        if token != self.token:
            return
        self.set_status(f"Ошибка загрузки: {error}", error=True)
        if self.interactive:
            messagebox.showerror("Ошибка API", str(error))

    def _apply_market(self, payload, token):
        if token != self.token:
            return
        try:
            items = parse_items(payload)
        except ValueError as error:
            return self._market_error(error, token)
        for i, it in enumerate(items):
            it["_i"] = i
        self.items, self.house = items, payload.get("house")
        self.scan_ts, self.fetched = payload.get("ts"), payload.get("_fetched")
        self.meta = (payload.get("region") or self.region.get(), payload.get("set") or self.realm_key(),
                     payload.get("faction") or self.faction_key())
        self.by_id = {it["id"]: it for it in items if not it["bkey"]}
        self.by_name = {it["disp_l"]: it for it in items}
        self.avg30 = {}
        self.recompute()
        self.market.render()
        self.ledger.refresh()
        self.detail.refresh()
        if self.use_history.get():
            self.load_history(token)

    def load_history(self, token):
        region, house = self.meta[0], self.house
        path = CACHE_DIR / f"hist_{region}_{house}.json"
        cached = read_cache(path, HISTORY_TTL)
        if cached:
            return self._apply_history(cached, token)

        def work():
            summary = summarize_history(api_get("history", region=region, house=house))
            summary["_fetched"] = time.time()
            write_json(path, summary)
            return summary
        self.bg.submit(work, ok=lambda s: self._apply_history(s, token),
                       err=lambda e: token == self.token and self.set_status(f"История цен недоступна: {e}", error=True))

    def _apply_history(self, summary, token):
        if token != self.token or summary.get("house") != self.house:
            return
        self.avg30 = {int(k): v for k, v in summary["avg30"].items()}
        self.on_cut_change()

    def recompute(self):
        cut = self.cut_pct()
        for it in self.items:
            enrich(it, cut, None if it["bkey"] else self.avg30.get(it["id"]))

    def get_history(self, item_id, bkey, period, ok, err):
        key = (self.meta[0], self.house, item_id, bkey, period)
        hit = self.hist_cache.get(key)
        if hit and time.time() - hit[0] < DETAIL_TTL:
            return ok(hit[1])
        region, house = self.meta[0], self.house

        def done(payload):
            self.hist_cache[key] = (time.time(), payload)
            ok(payload)
        self.bg.submit(lambda: api_get(f"history/{item_id}", region=region, house=house, period=period, bkey=bkey or None),
                       ok=done, err=err)

    # --- навигация ---
    def open_detail(self, item):
        self.nb.select(self.detail)
        self.detail.show(item)

    def open_trade(self, side="buy", item=None, trade=None):
        def saved(data):
            if trade:
                self.ledger_db.update(trade["id"], data)
            else:
                self.ledger_db.add(data)
            self.ledger.refresh()
            self.set_status("Сделка сохранена в кабинете")
        TradeDialog(self, saved, side=side, item=item, trade=trade)

    def on_close(self):
        self.settings.update(region=self.region.get(), set=self.realm_key(), faction=self.faction_key(),
                            history=self.use_history.get())
        try:
            write_json(SETTINGS_PATH, self.settings)
        except OSError:
            pass
        self.bg.shutdown()
        self.root.destroy()


def main():
    root = tk.Tk()
    App(root)
    root.mainloop()


if __name__ == "__main__":
    main()