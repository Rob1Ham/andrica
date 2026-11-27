#!/usr/bin/env bash
set -euo pipefail

ROOT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$ROOT_DIR"
export PATH="$HOME/.elan/bin:$PATH"

echo "[1/3] Checking toolchain & Mathlib pin alignment with leanprover-community/riemann-hypothesis (507a75d91d)..."
TOOLCHAIN="$(tr -d '[:space:]' < lean-toolchain)"
if [[ "$TOOLCHAIN" != "leanprover/lean4:v4.36.0" ]]; then
  echo "ERROR: Expected lean-toolchain leanprover/lean4:v4.36.0, got $TOOLCHAIN" >&2
  exit 1
fi
if ! grep -q 'fc4f59e577feb1a4956671bc04ac18aaaf8cd842' lakefile.toml; then
  echo "ERROR: lakefile.toml mathlib rev does not match riemann-hypothesis 507a75d91d (fc4f59e5)" >&2
  exit 1
fi
echo "  PASS: toolchain=$TOOLCHAIN, mathlib=fc4f59e577feb1a4956671bc04ac18aaaf8cd842"

echo "[2/3] Verifying canonical Andrica/GRHLean.lean interface..."
python3 scripts/verify_grh_interface.py

RH_DIR="${1:-}"
if [[ -z "$RH_DIR" ]]; then
  echo "[3/3] No local RH_DIR supplied — skipping 93 GB riemann-hypothesis cache build."
  echo "      To run the full unconditional kernel check once cached locally:"
  echo "        bash scripts/check_unconditional_v436.sh /path/to/riemann-hypothesis"
  exit 0
fi

if [[ ! -d "$RH_DIR" ]]; then
  echo "ERROR: Supplied RH_DIR does not exist: $RH_DIR" >&2
  exit 1
fi

echo "[3/3] Running isolated unconditional Lean check against $RH_DIR..."
TMP_DIR="$(mktemp -d)"
trap 'rm -rf "$TMP_DIR"' EXIT
cp unconditional/AndricaUnconditional.lean "$TMP_DIR/"
cat > "$TMP_DIR/lakefile.toml" <<EOF
name = "andrica_unconditional"
version = "0.1.0"
defaultTargets = ["AndricaUnconditional"]

[[require]]
name = "andrica"
path = "$ROOT_DIR"

[[require]]
name = "tree"
path = "$RH_DIR"

[[lean_lib]]
name = "AndricaUnconditional"
roots = ["AndricaUnconditional"]
EOF
cp lean-toolchain "$TMP_DIR/lean-toolchain"
(cd "$TMP_DIR" && lake env lean AndricaUnconditional.lean)
