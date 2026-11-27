#!/usr/bin/env bash
set -euo pipefail

VK_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
ROOT_DIR="$(cd "$VK_DIR/.." && pwd)"
cd "$ROOT_DIR"

export PATH="$HOME/.elan/bin:$PATH"
BUILD_DIR="$VK_DIR/.build"
mkdir -p "$BUILD_DIR/VonKoch"

if [[ "${1:-}" == "--rebuild" ]]; then
  rm -rf "$BUILD_DIR/VonKoch"
  mkdir -p "$BUILD_DIR/VonKoch"
fi

BASE_LEAN_PATH="$(lake env printenv LEAN_PATH)"
export LEAN_PATH="$BUILD_DIR:$BASE_LEAN_PATH"

compile_mod() {
  local step="$1"
  local mod="$2"
  shift 2
  local src="$VK_DIR/${mod}.lean"
  local out="$BUILD_DIR/VonKoch/${mod}.olean"
  local need=0
  if [[ ! -f "$out" || "$src" -nt "$out" ]]; then
    need=1
  else
    for dep in "$@"; do
      if [[ "$BUILD_DIR/VonKoch/${dep}.olean" -nt "$out" ]]; then
        need=1
        break
      fi
    done
  fi
  if [[ "$need" -eq 1 ]]; then
    echo "$step Compiling VonKoch/${mod}.lean..."
    lean -R "$ROOT_DIR" -o "$out" "$src"
  else
    echo "$step Cached VonKoch/${mod}.olean (up to date)"
  fi
}

compile_mod "[1/5]" "BorelCaratheodoryLog"
compile_mod "[2/5]" "CesaroPerron"
compile_mod "[3/5]" "ZetaZeroDecomposition" "BorelCaratheodoryLog" "CesaroPerron"
compile_mod "[4/5]" "PrimeError" "ZetaZeroDecomposition"

echo "[5/5] Auditing kernel axioms (VonKoch/VerifyAxioms.lean)..."
lean -R "$ROOT_DIR" "$VK_DIR/VerifyAxioms.lean"
