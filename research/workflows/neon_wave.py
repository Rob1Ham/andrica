"""
Dynamic workflow to fan out a wave of isolated proof tasks across parallel Neon (`flash`)
subagents, mechanically verify compilation + axioms via `lake env lean`, and return
structured results to the Carbon coordinator.

Invoke from Carbon via `run_workflow` (after registering `neon-prover` via `define_subagent`):
  run_workflow(
    ScriptPath="/Users/roberthamilton/Desktop/anchorwatch/andrica/research/workflows/neon_wave.py",
    Args={
      "tasks": [
        {
          "id": "A1_01",
          "file": "Andrica/Tasks/A1_01_DirichletPolyMVT.lean",
          "kb_files": ["research/mathlib_kb/19_wave18_large_sieve_digamma_cramer.md"],
          "theorems": ["Andrica.integral_dirichletPoly_sq_le_montgomeryVaughan"],
          "goal": "Prove Montgomery-Vaughan MVT for Dirichlet polynomials without sorry."
        }
      ]
    },
    Description="Execute parallel Neon proof wave"
  )
"""

import os
import pathlib
import re
import subprocess
import tempfile

RESULT_SCHEMA = {
    "type": "object",
    "properties": {
        "task_id": {"type": "string"},
        "status": {"type": "string", "enum": ["PROVED", "DECOMPOSED", "BLOCKED"]},
        "file": {"type": "string"},
        "lean_verified": {"type": "boolean"},
        "mathlib_lemmas_used": {"type": "array", "items": {"type": "string"}},
        "kb_additions": {"type": "array", "items": {"type": "string"}},
        "notes_or_residual_goals": {"type": "string"},
    },
    "required": [
        "task_id",
        "status",
        "file",
        "lean_verified",
        "mathlib_lemmas_used",
        "notes_or_residual_goals",
    ],
}

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def verify_lean_file(file_path: str, theorems: list[str]) -> tuple[bool, str]:
    """Mechanically run `lake env lean` and `#print axioms` on target theorems."""
    env = os.environ.copy()
    elan_bin = str(pathlib.Path.home() / ".elan" / "bin")
    if elan_bin not in env.get("PATH", ""):
        env["PATH"] = f"{elan_bin}:{env.get('PATH', '')}"

    src_path = pathlib.Path(file_path)
    if not src_path.is_file():
        return False, f"File missing: {file_path}"

    proc = subprocess.run(
        ["lake", "env", "lean", str(src_path)],
        capture_output=True,
        text=True,
        env=env,
        timeout=300,
    )
    output = (proc.stdout + "\n" + proc.stderr).strip()
    if proc.returncode != 0:
        return False, f"lake env lean failed (rc={proc.returncode}): {output[-800:]}"
    if "declaration uses 'sorry'" in output or "sorryAx" in output:
        return False, f"Lean reported sorry warning: {output[-800:]}"

    if not theorems:
        return True, "lake env lean PASS (no explicit theorem list for axiom check)"

    src_text = src_path.read_text(encoding="utf-8")
    checks = "\n".join(f"#print axioms {t}" for t in theorems)
    with tempfile.NamedTemporaryFile(
        mode="w", suffix=".lean", dir=str(src_path.parent), delete=True, encoding="utf-8"
    ) as tmp:
        tmp.write(src_text + "\n\n-- mechanical axiom check\n" + checks + "\n")
        tmp.flush()
        aproc = subprocess.run(
            ["lake", "env", "lean", tmp.name],
            capture_output=True,
            text=True,
            env=env,
            timeout=300,
        )
    aout = (aproc.stdout + "\n" + aproc.stderr).strip()
    if aproc.returncode != 0:
        return False, f"Axiom check failed (rc={aproc.returncode}): {aout[-800:]}"

    for line in aout.splitlines():
        m = re.search(r"depends on axioms:\s*\[([^\]]*)\]", line)
        if m:
            axioms = {a.strip() for a in m.group(1).split(",") if a.strip()}
            bad = axioms - ALLOWED_AXIOMS
            if bad:
                return False, f"Forbidden axioms detected: {sorted(bad)} in {line}"
    return True, f"lake env lean + #print axioms PASS ({len(theorems)} theorem(s))"


tasks = args.get("tasks", [])
if not tasks:
    raise ValueError("Pass a non-empty 'tasks' list in Args.")

phase(f"Neon Proof Wave ({len(tasks)} parallel tasks)")


def run_single_task(t):
    kb_list = ", ".join(t.get("kb_files", ["research/mathlib_kb/INDEX.md"]))
    prompt = (
        f"Solve proof task {t['id']} in `{t['file']}`.\n\n"
        f"Goal: {t['goal']}\n"
        "Use AGENTS.md, research/CURRENT.md and research/STRATEGY.md for current priorities, "
        "model tests and promotion criteria.\n"
        f"Read `Andrica/Defs.lean`, `research/mathlib_kb/INDEX.md`, and: {kb_list}.\n"
        f"Use `python3 scripts/kb_search.py` to locate exact Mathlib v4.36 lemmas.\n"
        f"Edit ONLY `{t['file']}` (keep the main theorem signature unchanged) and verify with "
        f"`lake env lean {t['file']}` before calling `finish`. "
        "Report PROVED and set lean_verified=true only when the exact requested statements "
        "compile, there are no placeholder warnings, and #print axioms for the target theorems "
        "shows only permitted axioms (propext, Classical.choice, Quot.sound, or a subset). "
        "Include the check results and remaining hypotheses in the notes. "
        "Report DECOMPOSED for partial proofs or BLOCKED for a counterexample or unmet input."
    )
    return agent(
        prompt=prompt,
        schema=RESULT_SCHEMA,
        role=f"Neon Prover {t['id']}",
        type_name="neon-prover",
        workspace="inherit",
        model="flash",
    )


results = await parallel(tasks, run_single_task)

phase("Mechanical Coordinator Verification")
for t, r in zip(tasks, results):
    if r["status"] == "PROVED":
        if not r["lean_verified"]:
            r["status"] = "BLOCKED"
            r["notes_or_residual_goals"] = (
                "Worker reported PROVED without lean_verified=true. " + r["notes_or_residual_goals"]
            )
        else:
            ok, msg = verify_lean_file(t["file"], t.get("theorems", []))
            r["lean_verified"] = ok
            if not ok:
                r["status"] = "BLOCKED"
                r["notes_or_residual_goals"] = f"Mechanical verification failed: {msg} | " + r["notes_or_residual_goals"]
            else:
                r["notes_or_residual_goals"] = f"[MECH PASS: {msg}] " + r["notes_or_residual_goals"]
    log(f"[{r['task_id']}] {r['status']} (verified={r['lean_verified']}) — {r['file']}")
    if r.get("kb_additions"):
        log(f"  KB discoveries: {', '.join(r['kb_additions'])}")
    log(f"  Notes: {r['notes_or_residual_goals']}")

print(results)
