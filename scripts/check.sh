#!/usr/bin/env bash
set -euo pipefail

ROOT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$ROOT_DIR"

export PATH="$HOME/.elan/bin:$PATH"

echo "[1/4] Building canonical Andrica library..."
lake build Andrica

echo "[2/4] Running kernel axiom & statement-hash audit (research/Audit.lean)..."
lake lean research/Audit.lean | tee research/last_audit.txt

echo "[3/4] Checking statements.lock and WHITEBOARD.md parity..."
python3 scripts/audit_board.py research/last_audit.txt "$@"

echo "[4/4] Verifying lsernau/grh-lean formal interface..."
python3 scripts/verify_grh_interface.py
