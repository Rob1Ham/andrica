#!/usr/bin/env python3
"""
Fast local Mathlib declaration & docstring search for Carbon and Neon agents.
Runs entirely against `.lake/packages/mathlib/Mathlib` inside the workspace
(100% sandbox-safe, zero network or external toolchain access required).

Usage examples:
  python3 scripts/kb_search.py "nth_add_one_le_iff"
  python3 scripts/kb_search.py "eventually_exists_prime" --module NumberTheory
  python3 scripts/kb_search.py "sqrt.*lt" --module Analysis.Real.Sqrt --limit 15
"""

from __future__ import annotations

import argparse
import pathlib
import re
import sys

WORKSPACE_ROOT = pathlib.Path(__file__).resolve().parent.parent
MATHLIB_DIR = WORKSPACE_ROOT / ".lake" / "packages" / "mathlib" / "Mathlib"

DECL_RE = re.compile(
    r"^(?:@\[[^\]]*\]\s*)*(?:public\s+|protected\s+|noncomputable\s+)*"
    r"(theorem|lemma|def|abbrev|structure|alias)\s+([A-Za-z0-9_'.]+)"
)
DEPRECATED_RE = re.compile(r"@\[deprecated\b|deprecated_module\b")


def file_to_module(path: pathlib.Path) -> str:
    rel = path.relative_to(MATHLIB_DIR.parent).with_suffix("")
    return ".".join(rel.parts)


def extract_docstring(lines: list[str], decl_idx: int) -> str:
    idx = decl_idx - 1
    while idx >= 0 and (
        lines[idx].strip().startswith("@[") or lines[idx].strip() == ""
    ):
        idx -= 1
    if idx >= 0 and lines[idx].rstrip().endswith("-/"):
        end = idx
        start = idx
        while start >= 0 and "/--" not in lines[start]:
            start -= 1
        if start >= 0:
            return "\n".join(lines[start : end + 1]).strip()
    return ""


def extract_signature(lines: list[str], decl_idx: int) -> str:
    sig_lines: list[str] = []
    for i in range(decl_idx, min(len(lines), decl_idx + 12)):
        line = lines[i].rstrip()
        if ":=" in line:
            before = line.split(":=", 1)[0].rstrip()
            sig_lines.append(before)
            break
        if " where" in line and i > decl_idx:
            sig_lines.append(line)
            break
        sig_lines.append(line)
    return "\n".join(sig_lines)


def search_mathlib(
    pattern: str,
    module_prefix: str | None,
    kind_filter: set[str] | None,
    include_doc: bool,
    limit: int,
) -> list[dict[str, str | int]]:
    if not MATHLIB_DIR.exists():
        sys.exit(f"Error: Mathlib directory not found at {MATHLIB_DIR}")

    regex = re.compile(pattern, re.IGNORECASE)
    results: list[dict[str, str | int]] = []

    search_root = MATHLIB_DIR
    if module_prefix:
        sub = module_prefix.removeprefix("Mathlib.").replace(".", "/")
        candidate = MATHLIB_DIR / sub
        if candidate.is_dir():
            search_root = candidate
        elif candidate.with_suffix(".lean").is_file():
            files = [candidate.with_suffix(".lean")]
        else:
            files = sorted(MATHLIB_DIR.rglob("*.lean"))
    if "files" not in locals():
        files = sorted(search_root.rglob("*.lean"))

    for fpath in files:
        mod = file_to_module(fpath)
        if module_prefix:
            norm_prefix = (
                module_prefix
                if module_prefix.startswith("Mathlib")
                else f"Mathlib.{module_prefix}"
            )
            if not mod.startswith(norm_prefix):
                continue

        try:
            text = fpath.read_text(encoding="utf-8")
        except OSError:
            continue

        if "deprecated_module" in text[:400]:
            continue

        lines = text.splitlines()
        namespace_stack: list[str] = []

        for idx, line in enumerate(lines):
            stripped = line.strip()
            if stripped.startswith("namespace "):
                ns = stripped.split()[1]
                namespace_stack.append(ns)
                continue
            if stripped.startswith("end "):
                parts = stripped.split()
                if len(parts) > 1 and namespace_stack and parts[1] == namespace_stack[-1]:
                    namespace_stack.pop()
                continue

            m = DECL_RE.match(stripped)
            if not m:
                continue
            kind, name = m.group(1), m.group(2)
            if kind_filter and kind not in kind_filter:
                continue

            # Skip deprecated declarations
            prev_window = "\n".join(lines[max(0, idx - 3) : idx + 1])
            if DEPRECATED_RE.search(prev_window):
                continue

            sig = extract_signature(lines, idx)
            doc = extract_docstring(lines, idx)
            haystack = f"{name}\n{sig}\n{doc}" if include_doc else f"{name}\n{sig}"
            if regex.search(haystack):
                ns_prefix = ".".join(namespace_stack)
                qual_name = f"{ns_prefix}.{name}" if ns_prefix and not name.startswith("_root_.") else name
                results.append(
                    {
                        "module": mod,
                        "path": str(fpath.relative_to(WORKSPACE_ROOT)),
                        "line": idx + 1,
                        "kind": kind,
                        "name": name,
                        "qual_name": qual_name,
                        "signature": sig,
                        "doc": doc,
                    }
                )
                if len(results) >= limit:
                    return results
    return results


def main() -> None:
    parser = argparse.ArgumentParser(description="Search local Mathlib v4.36 declarations.")
    parser.add_argument("query", help="Case-insensitive regex matched against declaration name/signature/docstring.")
    parser.add_argument("--module", "-m", help="Module prefix filter, e.g. NumberTheory or Analysis.Real.Sqrt")
    parser.add_argument("--kind", "-k", help="Comma-separated kinds: theorem,lemma,def,abbrev,alias")
    parser.add_argument("--name-only", action="store_true", help="Match only declaration name & signature, not docstrings.")
    parser.add_argument("--limit", "-n", type=int, default=20, help="Max matches to display (default: 20).")
    args = parser.parse_args()

    kinds = {k.strip() for k in args.kind.split(",")} if args.kind else None
    hits = search_mathlib(
        pattern=args.query,
        module_prefix=args.module,
        kind_filter=kinds,
        include_doc=not args.name_only,
        limit=args.limit,
    )

    if not hits:
        print(f"No non-deprecated Mathlib declarations matched {args.query!r}.")
        return

    print(f"Found {len(hits)} match(es) for {args.query!r}:\n")
    for h in hits:
        print(f"=== {h['qual_name']} ({h['kind']}) ===")
        print(f"  import {h['module']}   [{h['path']}:{h['line']}]")
        if h["doc"]:
            doc_lines = str(h["doc"]).splitlines()
            preview = "\n  ".join(doc_lines[:4])
            if len(doc_lines) > 4:
                preview += "\n  ..."
            print(f"  {preview}")
        sig_indented = "\n  ".join(str(h["signature"]).splitlines())
        print(f"  {sig_indented}\n")


if __name__ == "__main__":
    main()
