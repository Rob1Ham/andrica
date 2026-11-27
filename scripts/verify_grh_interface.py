#!/usr/bin/env python3
"""
Verifies that `Andrica/GRHLean.lean` faithfully mirrors all 4 proposition definitions
in `external/grh-lean/grh-compact/src/Statements.lean` and exposes all 5 headline theorem
names from `external/grh-lean/grh-compact/src/Main.lean`.
"""

from __future__ import annotations

import pathlib
import re
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
UPSTREAM_STMTS = ROOT / "external" / "grh-lean" / "grh-compact" / "src" / "Statements.lean"
LOCAL_GRH = ROOT / "Andrica" / "GRHLean.lean"

REQUIRED_DEFS = [
    "RiemannZetaZerosOnLine",
    "DirichletLNonvanishingRightOfHalf",
    "DirichletLZerosOnLine",
    "PrimitiveDirichletLZerosOnLine",
]

REQUIRED_THMS = [
    "riemannHypothesis",
    "riemannZeta_eq_zero_re",
    "LFunction_ne_zero_of_half_lt_re",
    "LFunction_eq_zero_re",
    "LFunction_eq_zero_re_of_isPrimitive",
]


def normalize_ws(s: str) -> str:
    return re.sub(r"\s+", " ", s).strip()


def extract_defs(text: str) -> dict[str, str]:
    blocks: dict[str, str] = {}
    current_name: str | None = None
    buf: list[str] = []
    for line in text.splitlines():
        stripped = line.strip()
        if not stripped or stripped.startswith("--") or stripped.startswith("/-") or stripped.startswith("import "):
            if current_name and not stripped:
                blocks[current_name] = normalize_ws(" ".join(buf))
                current_name = None
                buf = []
            continue
        m = re.match(r"^def\s+([A-Za-z0-9_']+)\s*:\s*Prop\s*:=", stripped)
        if m:
            if current_name:
                blocks[current_name] = normalize_ws(" ".join(buf))
            current_name = m.group(1)
            buf = [stripped]
        elif current_name:
            buf.append(stripped)
    if current_name:
        blocks[current_name] = normalize_ws(" ".join(buf))
    return blocks


def main() -> None:
    if not LOCAL_GRH.exists():
        sys.exit(f"Missing {LOCAL_GRH}")
    local_text = LOCAL_GRH.read_text(encoding="utf-8")
    local_defs = extract_defs(local_text)

    errors: list[str] = []
    for d in REQUIRED_DEFS:
        if d not in local_defs:
            errors.append(f"Missing definition `{d}` in Andrica/GRHLean.lean")

    if UPSTREAM_STMTS.exists():
        up_defs = extract_defs(UPSTREAM_STMTS.read_text(encoding="utf-8"))
        for d in REQUIRED_DEFS:
            if d in local_defs and d in up_defs and local_defs[d] != up_defs[d]:
                errors.append(
                    f"Definition mismatch for `{d}`:\n  upstream: {up_defs[d]}\n  local   : {local_defs[d]}"
                )

    for thm in REQUIRED_THMS:
        if not re.search(rf"\btheorem\s+{thm}\b", local_text):
            errors.append(f"Missing headline theorem `{thm}` in Andrica/GRHLean.lean")

    if errors:
        print("GRH-LEAN INTERFACE CHECK FAILED:")
        for e in errors:
            print(f"  [!] {e}")
        sys.exit(1)

    src_note = "verified against external/grh-lean" if UPSTREAM_STMTS.exists() else "standalone check"
    print(f"[verify_grh_interface] PASS — 4/4 defs & 5/5 headline theorems intact ({src_note}).")


if __name__ == "__main__":
    main()
