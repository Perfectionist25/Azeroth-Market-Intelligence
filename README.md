# Azeroth Market Intelligence (AMI)

Starter Python desktop app for WoW Forever market data using Umbral Market's public API.

API docs: https://umbralmarket.com/forever/developers
Base URL: https://umbralmarket.com
No API key required for public GET calls. Prices are copper per unit (10,000 copper = 1 gold).

Provider terms require a visible `Data by Umbral Market` link wherever prices are displayed, item names linked to provider item pages, gentle polling (one request per house per hour is enough), and no republishing the data as your own price feed.

## Run on Windows
```powershell
py -m venv .venv
.venv\Scripts\activate
pip install -r requirements.txt
python main.py
```

The app loads current listings and saves snapshots to SQLite. Time-of-day recommendations require collecting snapshots over multiple days. Listings are not confirmed completed sales.
