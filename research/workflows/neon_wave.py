"""
Dynamic workflow to fan out a wave of isolated proof tasks across parallel Neon (`flash`)
subagents and return structured results to the Carbon coordinator.

Invoke from Carbon via `run_workflow`:
  run_workflow(
    ScriptPath="/Users/roberthamilton/Desktop/anchorwatch/andrica/research/workflows/neon_wave.py",
    Args={
      "tasks": [
        {
          "id": "T01",
          "file": "Andrica/Tasks/T01_GapSqEquiv.lean",
          "kb_files": ["research/mathlib_kb/03_sqrt_primality_sieves.md"],
          "goal": "Prove andricaAt_iff_gap_sq without sorry."
        }
      ]
    },
    Description="Execute parallel Neon proof wave"
  )
"""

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

tasks = args.get("tasks", [])
if not tasks:
    raise ValueError("Pass a non-empty 'tasks' list in Args.")

phase(f"Neon Proof Wave ({len(tasks)} parallel tasks)")


def run_single_task(t):
    kb_list = ", ".join(t.get("kb_files", ["research/mathlib_kb/INDEX.md"]))
    prompt = (
        f"Solve proof task {t['id']} in `{t['file']}`.\n\n"
        f"Goal: {t['goal']}\n"
        f"First read `Andrica/Defs.lean`, `research/mathlib_kb/INDEX.md`, and: {kb_list}.\n"
        f"Use `python3 scripts/kb_search.py` to locate exact Mathlib v4.36 lemmas.\n"
        f"Edit ONLY `{t['file']}` (keep the main theorem signature unchanged) and verify with "
        f"`lake env lean {t['file']}` before calling `finish`."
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

for r in results:
    log(f"[{r['task_id']}] {r['status']} (verified={r['lean_verified']}) — {r['file']}")
    if r.get("kb_additions"):
        log(f"  KB discoveries: {', '.join(r['kb_additions'])}")
    log(f"  Notes: {r['notes_or_residual_goals']}")

print(results)
