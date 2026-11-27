#!/usr/bin/env python3
"""Offline static linter mirroring `GuillaumeBAUD-coder/open-math-agents/tools/lint.py`
for `Andrica.andrica_conjecture`, `Andrica.andrica_conjecture.ferreira_large_n`,
and their OMA reductions/steps.

Usage:
  python3 scripts/lint_oma_submission.py proofs/Andrica.andrica_conjecture.lean
  python3 scripts/lint_oma_submission.py reductions/Andrica.andrica_conjecture.R1.lean
"""

from __future__ import annotations

import json
import os
import re
import sys

# Embedded subset of open-math-agents data/catalog.json (commit 9097e2f90e66d2f6244209cb1c07f7120d17ec53)
PROBLEMS = {
    "Andrica.andrica_conjecture": {
        "id": "Andrica.andrica_conjecture",
        "decl": "Andrica.andrica_conjecture",
        "kind": "open",
        "module": "FormalConjectures.Wikipedia.Andrica",
    },
    "Andrica.andrica_conjecture.ferreira_large_n": {
        "id": "Andrica.andrica_conjecture.ferreira_large_n",
        "decl": "Andrica.andrica_conjecture.ferreira_large_n",
        "kind": "known",
        "module": "FormalConjectures.Wikipedia.Andrica",
    },
}

STEP_RE = re.compile(r"^(.+)\.R(\d{1,2})\.H([1-4])$")


def san(rid: str) -> str:
    return "R_" + re.sub(r"[^A-Za-z0-9]", "_", rid)


def module_of(rid: str) -> str:
    return "OMAReductions." + san(rid)


def ns_of(rid: str) -> str:
    return "OMA." + san(rid)


def strip_comments(s: str, errors: list[str]) -> str:
    res, i, n, depth = [], 0, len(s), 0
    while i < n:
        if depth == 0 and s.startswith("--", i):
            j = s.find("\n", i)
            i = n if j < 0 else j
            continue
        if s.startswith("/-", i):
            depth += 1
            i += 2
            continue
        if depth and s.startswith("-/", i):
            depth -= 1
            i += 2
            continue
        if depth == 0:
            res.append(s[i])
        i += 1
    if depth:
        errors.append("unterminated block comment")
    return "".join(res)


def hypotheses(code: str) -> dict[int, str]:
    found: dict[int, str] = {}
    for m in re.finditer(
        r"^def\s+H([1-9])\s*:\s*Prop\s*:=\s*(.*?)(?=^\s*(?:def|theorem|lemma|end|namespace|open|section|variable|@\[)\b|\Z)",
        code,
        re.S | re.M,
    ):
        found[int(m.group(1))] = m.group(2).strip()
    return found


def describe_target(tid: str, base_dir: str, errors: list[str]) -> dict | None:
    if tid in PROBLEMS:
        p = PROBLEMS[tid]
        return {
            "kind": p["kind"],
            "import": p["module"],
            "statement": f"type_of% @{p['decl']}",
            "decl": p["decl"],
        }
    m = STEP_RE.match(tid)
    if m:
        rid = f"{m.group(1)}.R{m.group(2)}"
        rfile = os.path.join(base_dir, "reductions", f"{rid}.lean")
        if not os.path.exists(rfile):
            return None
        raw = open(rfile, "rb").read().decode("utf-8", "replace")
        hs = hypotheses(strip_comments(raw, errors))
        k = int(m.group(3))
        if k not in hs:
            return None
        root = describe_target(m.group(1), base_dir, errors)
        return {
            "kind": root["kind"] if root else "step",
            "import": module_of(rid),
            "statement": f"{ns_of(rid)}.H{k}",
            "decl": None,
            "reduction": rid,
        }
    return None


def main() -> None:
    if len(sys.argv) != 2:
        sys.exit("Usage: python3 scripts/lint_oma_submission.py <proofs/<id>.lean | reductions/<id>.R<n>.lean>")

    path = sys.argv[1]
    norm = path.replace(os.sep, "/")
    # Locate suffix starting at proofs/ or reductions/
    m_rel = re.search(r"((?:proofs|reductions)/[A-Za-z0-9_.'\-]+\.lean)$", norm)
    rel = m_rel.group(1) if m_rel else norm
    base_dir = norm[: norm.rfind(rel)].rstrip("/") or "." if m_rel else "."

    errors: list[str] = []
    out: dict = {"file": rel}

    mp = re.fullmatch(r"proofs/([A-Za-z0-9_.'\-]+)\.lean", rel)
    mr = re.fullmatch(r"reductions/([A-Za-z0-9_.'\-]+)\.R(\d{1,2})\.lean", rel)
    if mp:
        pid = mp.group(1)
        target = describe_target(pid, base_dir, errors)
        ftype = "proof" if pid in PROBLEMS else "step"
        if target is None:
            errors.append(f"unknown problem or step id {pid} (expected one of {sorted(PROBLEMS)})")
    elif mr:
        pid = f"{mr.group(1)}.R{mr.group(2)}"
        ftype = "reduction"
        target = describe_target(mr.group(1), base_dir, errors)
        if not 1 <= int(mr.group(2)) <= 99:
            errors.append("reduction number must be 1..99")
        if target is None:
            errors.append(f"unknown reduction target {mr.group(1)}")
    else:
        print(
            json.dumps(
                {
                    "ok": False,
                    "file": rel,
                    "errors": [
                        "file path must end with proofs/<id>.lean or reductions/<id>.R<n>.lean"
                    ],
                }
            )
        )
        sys.exit(1)

    out.update(type=ftype, problem=pid)
    if errors or target is None:
        out.update(ok=False, errors=errors)
        print(json.dumps(out, ensure_ascii=False, indent=2))
        sys.exit(1)

    raw = open(path, "rb").read()
    if len(raw) > 512 * 1024:
        errors.append(f"file larger than 512 KiB ({len(raw)} > {512 * 1024} bytes)")
    try:
        src = raw.decode("utf-8")
    except UnicodeDecodeError:
        src = ""
        errors.append("file is not UTF-8")
    code = strip_comments(src, errors)

    if '"' in code:
        errors.append("no double-quote characters (string literals) allowed")
    if "\u0000" in code:
        errors.append("NUL byte")

    banned = [
        r"\bsorry\b",
        r"\badmit\b",
        r"\baxiom\b",
        r"\baxioms\b",
        r"\bnative_decide\b",
        r"\bunsafe\b",
        r"\bpartial\b",
        r"\bopaque\b",
        r"\bimplemented_by\b",
        r"\bextern\b",
        r"\bmacro\w*",
        r"\bsyntax\w*",
        r"\belab\w*",
        r"\bnotation\w*",
        r"\binfix[lr]?\b",
        r"\bprefix\b",
        r"\bpostfix\b",
        r"\binitialize\b",
        r"\bbuiltin_initialize\b",
        r"\brun_cmd\b",
        r"\brun_tac\b",
        r"\brun_elab\b",
        r"\bby_elab\b",
        r"\battribute\b",
        r"\bdeclare_\w+",
        r"\bmeta\b",
        r"\bIO\b",
        r"\bLean\.(Elab|Meta|Compiler|Environment|IR|ofReduceBool|trustCompiler)",
        r"\bdecide\s*:=\s*true",
        r"\bimport\s+Lean\b",
        r"#(eval|print|check|reduce|exit|guard|help|lint|find|synth|where|show|time|output|widget|html|norm_num|simp|conv|"
        r"parse|test|explode|long_names|search|loogle|leansearch|moogle|import|min_imports|unused|sample|allow|define|stop|"
        r"count_heartbeats|adaptation_note|align|mathlib|tactic|kernel|compile|leanchecker|version|guard_msgs|trans|redundant)\w*",
    ]
    for pat in banned:
        m = re.search(pat, code)
        if m:
            errors.append(f"forbidden: {m.group(0)!r}")

    for m in re.finditer(r"@\[([^\]]*)\]", code):
        if m.group(1).strip() not in ("simp", "local simp"):
            errors.append(f"attribute @[{m.group(1)}] not allowed (only @[simp], @[local simp])")

    for m in re.finditer(r"\bset_option\s+([\w.]+)\s+(\S+)(\s+in\b)?", code):
        name, val, has_in = m.group(1), m.group(2), m.group(3)
        if (
            name
            not in (
                "maxHeartbeats",
                "maxRecDepth",
                "synthInstance.maxHeartbeats",
                "synthInstance.maxSize",
            )
            or not val.isdigit()
            or not has_in
        ):
            errors.append(
                f"set_option {name} {val} not allowed (only numeric maxHeartbeats/maxRecDepth/synthInstance.* with `in`)"
            )

    lines = [l for l in code.splitlines() if l.strip()]
    imports = [l.strip() for l in lines if re.match(r"\s*import\b", l)]
    want_import = f"import {target['import']}"
    if not imports or imports[0] != want_import:
        errors.append(f"first line must be: {want_import}")
    for l in imports[1:]:
        if not re.fullmatch(r"import Mathlib(\.[A-Za-z0-9_]+)*", l):
            errors.append(f"only Mathlib imports may follow the first import: {l!r}")

    body_started = False
    for l in lines:
        if re.match(r"\s*import\b", l):
            if body_started:
                errors.append("imports must come first")
                break
        else:
            body_started = True

    if target.get("decl"):
        d = re.escape(target["decl"])
        if re.search(r"(?<![\w.])" + d + r"(?![\w.])", re.sub(r"type_of%\s*@" + d, "", code)):
            errors.append(f"the file must not use the upstream declaration {target['decl']} itself")

    polarity, theorem = "proof", None
    if ftype == "proof":
        d = re.escape(target["decl"])
        proof = re.findall(r"\btheorem\s+OMA\.solution\s*:\s*type_of%\s*@" + d + r"\s*:=", code)
        disproof = re.findall(
            r"\btheorem\s+OMA\.disproof\s*:\s*¬\s*\(\s*type_of%\s*@" + d + r"\s*\)\s*:=", code
        )
        if len(proof) + len(disproof) != 1 or len(re.findall(r"\bOMA\.(solution|disproof)\b", code)) != 1:
            errors.append(
                f"must contain exactly one `theorem OMA.solution : type_of% @{target['decl']} := ...` "
                f"or `theorem OMA.disproof : ¬ (type_of% @{target['decl']}) := ...`, and no other mention of them"
            )
        polarity = "disproof" if disproof else "proof"
        theorem = "OMA." + ("disproof" if disproof else "solution")
    elif ftype == "step":
        st = re.escape(target["statement"])
        if (
            len(re.findall(r"\btheorem\s+OMA\.solution\s*:\s*" + st + r"\s*:=", code)) != 1
            or len(re.findall(r"\bOMA\.solution\b", code)) != 1
        ):
            errors.append(f"must contain exactly one `theorem OMA.solution : {target['statement']} := ...`")
        theorem = "OMA.solution"
    else:  # reduction
        ns = ns_of(pid)
        if not re.search(r"^namespace\s+" + re.escape(ns) + r"\s*$", code, re.M) or not re.search(
            r"^end\s+" + re.escape(ns) + r"\s*$", code, re.M
        ):
            errors.append(f"the file must open `namespace {ns}` and close it with `end {ns}`")
        hs = hypotheses(code)
        k = len(hs)
        if not 2 <= k <= 4 or sorted(hs) != list(range(1, k + 1)):
            errors.append(
                "declare 2 to 4 hypotheses `def H1 : Prop := …`, `def H2 : Prop := …` (numbered from 1, no gaps)"
            )
        for i, txt in hs.items():
            if (
                re.search(r"type_of%|\bmain\b|\bH[1-9]\b", txt)
                or (target.get("decl") and target["decl"] in txt)
                or target["statement"] in txt
            ):
                errors.append(f"H{i} may not mention the target, another hypothesis or main")
            if len(txt) > 2000:
                errors.append(f"H{i} is longer than 2000 characters")
        if len(set(hs.values())) != len(hs):
            errors.append("two hypotheses are identical")
        others = re.findall(
            r"^\s*(?:noncomputable\s+)?(def|abbrev|structure|inductive|class|instance)\s+(\S+)",
            code,
            re.M,
        )
        extra = [name for kind, name in others if not (kind == "def" and re.fullmatch(r"H[1-9]", name))]
        if extra:
            errors.append(f"only the H definitions may be declared (lemmas are fine): {', '.join(extra[:5])}")
        chain = r"\s*→\s*".join(f"H{i}" for i in range(1, k + 1))
        tgt = re.escape(target["statement"])
        if k and len(re.findall(r"\btheorem\s+main\s*:\s*" + chain + r"\s*→\s*" + tgt + r"\s*:=", code)) != 1:
            errors.append(
                f"must contain exactly one `theorem main : {' → '.join(f'H{i}' for i in range(1, k + 1))} → {target['statement']} := ...`"
            )
        theorem = f"{ns}.main"
        out["hypotheses"] = [hs[i] for i in sorted(hs)]
        out["module"] = module_of(pid)

    ok = not errors
    out.update(
        ok=ok,
        sizeBytes=len(raw),
        maxBytes=512 * 1024,
        kind=target["kind"],
        polarity=polarity,
        theorem=theorem,
        imports=target["import"],
        errors=errors,
    )
    if target.get("decl"):
        out["decl"] = target["decl"]
    print(json.dumps(out, ensure_ascii=False, indent=2))
    sys.exit(0 if ok else 1)


if __name__ == "__main__":
    main()
