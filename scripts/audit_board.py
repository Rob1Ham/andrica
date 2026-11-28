#!/usr/bin/env python3
"""
Parses `lake lean research/Audit.lean` output and enforces project governance:
  1. Zero `AUDIT violation` entries.
  2. Every hash in `research/statements.lock` matches live `<type-hash>` (prevents weakening theorems).
     Supports `--pin-unpinned` to populate `PIN_ON_FIRST_AUDIT` entries from verified declarations.
  3. Every `AUDIT stub <decl>` is tracked in the Open Stubs section of `research/WHITEBOARD.md`.
  4. Prints a structured Carbon Progress Scorecard.
"""

from __future__ import annotations

import argparse
import pathlib
import re
import sys

WORKSPACE_ROOT = pathlib.Path(__file__).resolve().parent.parent
LOCK_FILE = WORKSPACE_ROOT / "research" / "statements.lock"
BOARD_FILE = WORKSPACE_ROOT / "research" / "WHITEBOARD.md"

AUDIT_LINE_RE = re.compile(r"^AUDIT\s+(proved|stub|lowtrust)\s+(\S+)\s+(\S+)\s+(\S+)\s*$")
VIOLATION_RE = re.compile(r"^AUDIT\s+violation\s+(.+)$")
SUMMARY_RE = re.compile(
    r"^AUDIT\s+SUMMARY\s+proved=(\d+)\s+stub=(\d+)\s+lowtrust=(\d+)\s+violations=(\d+)"
)


def parse_audit(text: str) -> tuple[dict[str, tuple[str, str, str]], list[str]]:
    decls: dict[str, tuple[str, str, str]] = {}
    violations: list[str] = []
    for raw in text.replace("\r", "\n").splitlines():
        line = raw.strip()
        m = AUDIT_LINE_RE.match(line)
        if m:
            status, decl, thash, mod = m.groups()
            decls[decl] = (status, thash, mod)
            continue
        mv = VIOLATION_RE.match(line)
        if mv:
            violations.append(mv.group(1))
    return decls, violations


def parse_open_stubs_from_board(board_text: str) -> set[str]:
    open_stubs: set[str] = set()
    in_open_section = False
    for line in board_text.splitlines():
        if line.startswith("## Open Stubs"):
            in_open_section = True
            continue
        if in_open_section and line.startswith("## "):
            break
        if in_open_section and line.strip().startswith("|"):
            cols = [c.strip().strip("`") for c in line.strip().strip("|").split("|")]
            if len(cols) >= 5 and cols[1].startswith("Andrica."):
                status = cols[4].lower()
                if status in {"open", "in_progress", "blocked"}:
                    open_stubs.add(cols[1])
    return open_stubs


def check_and_update_locks(
    decls: dict[str, tuple[str, str, str]], pin_unpinned: bool
) -> tuple[list[str], int]:
    if not LOCK_FILE.is_file():
        return ["Missing research/statements.lock"], 0

    lines = LOCK_FILE.read_text(encoding="utf-8").splitlines()
    new_lines: list[str] = []
    errors: list[str] = []
    verified_count = 0
    changed = False

    for line in lines:
        stripped = line.strip()
        if not stripped or stripped.startswith("#"):
            new_lines.append(line)
            continue
        parts = stripped.split()
        if len(parts) < 2:
            errors.append(f"Malformed line in statements.lock: {line!r}")
            new_lines.append(line)
            continue
        decl, expected_hash = parts[0], parts[1]
        if decl not in decls:
            errors.append(f"Locked declaration missing from Andrica build: {decl}")
            new_lines.append(line)
            continue
        actual_hash = decls[decl][1]
        if expected_hash == "PIN_ON_FIRST_AUDIT":
            if pin_unpinned:
                new_lines.append(f"{decl} {actual_hash}")
                verified_count += 1
                changed = True
            else:
                errors.append(
                    f"{decl} has unpinned hash PIN_ON_FIRST_AUDIT (run with --pin-unpinned to lock {actual_hash})"
                )
                new_lines.append(line)
        elif expected_hash != actual_hash:
            errors.append(
                f"STATEMENT HASH MISMATCH for {decl}: expected {expected_hash}, got {actual_hash} "
                f"(theorem statement was altered or weakened!)"
            )
            new_lines.append(line)
        else:
            verified_count += 1
            new_lines.append(line)

    if verified_count == 0 and not errors:
        errors.append("No milestone declarations in research/statements.lock")
    if changed and not errors:
        LOCK_FILE.write_text("\n".join(new_lines) + "\n", encoding="utf-8")
        print(f"[statements.lock] Pinned initial type hashes in {LOCK_FILE.relative_to(WORKSPACE_ROOT)}.")

    return errors, verified_count


def main() -> None:
    parser = argparse.ArgumentParser(description="Validate Audit.lean output against WHITEBOARD.md and statements.lock.")
    parser.add_argument("audit_file", help="Path to saved output of `lake lean research/Audit.lean`.")
    parser.add_argument(
        "--pin-unpinned",
        action="store_true",
        help="Replace PIN_ON_FIRST_AUDIT placeholders in statements.lock with live hashes.",
    )
    args = parser.parse_args()

    audit_path = pathlib.Path(args.audit_file)
    if not audit_path.exists():
        sys.exit(f"Audit output file not found: {audit_path}")

    audit_text = audit_path.read_text(encoding="utf-8")
    decls, violations = parse_audit(audit_text)
    if not BOARD_FILE.is_file():
        sys.exit("Missing research/WHITEBOARD.md")
    board_text = BOARD_FILE.read_text(encoding="utf-8")
    if not any(line.startswith("## Open Stubs") for line in board_text.splitlines()):
        sys.exit("Missing Open Stubs section in research/WHITEBOARD.md")
    board_stubs = parse_open_stubs_from_board(board_text)

    proved = [d for d, (s, _, _) in decls.items() if s == "proved"]
    stubs = [d for d, (s, _, _) in decls.items() if s == "stub"]
    lowtrust = [d for d, (s, _, _) in decls.items() if s == "lowtrust"]

    errors: list[str] = []
    summaries = [
        match.groups()
        for line in audit_text.splitlines()
        if (match := SUMMARY_RE.fullmatch(line.strip()))
    ]
    counts = (len(proved), len(stubs), len(lowtrust), len(violations))
    if summaries != [tuple(str(n) for n in counts)]:
        errors.append("Expected one AUDIT SUMMARY matching the declaration and violation counts.")
    for v in violations:
        errors.append(f"Axiom/trust violation: {v}")

    untracked_stubs = sorted(set(stubs) - board_stubs)
    for us in untracked_stubs:
        errors.append(f"Untracked `sorry` stub (missing from WHITEBOARD.md Open Stubs): {us}")

    lock_errors, locked_ok = check_and_update_locks(decls, args.pin_unpinned and not errors)
    errors.extend(lock_errors)
    stale_board_stubs = sorted(board_stubs & set(proved))

    print("=== CARBON AUDIT & PROGRESS SCORECARD ===")
    print(f"  Proved theorems/lemmas : {len(proved)}")
    print(f"  Open stubs (`sorry`)   : {len(stubs)}")
    print(f"  Low-trust declarations : {len(lowtrust)}")
    print(f"  Locked hashes verified : {locked_ok}")
    if stale_board_stubs:
        print(
            f"  Note — Now PROVED (ready to graduate on WHITEBOARD.md): {', '.join(stale_board_stubs)}"
        )

    if errors:
        print("\nAUDIT GOVERNANCE FAILED:")
        for e in errors:
            print(f"  [!] {e}")
        sys.exit(1)

    print("  Governance status      : PASS (0 violations, locks intact, board synced)")


if __name__ == "__main__":
    main()
