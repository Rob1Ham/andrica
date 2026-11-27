---
name: neon-proof-task
description: >-
  Step-by-step runbook for solving an isolated Lean 4.36 proof task in
  `Andrica/Tasks/<TaskID>.lean` using the local Mathlib knowledge base.
---

# Neon Individual Proof Task Runbook

1. **Read Context**:
   - Read your assigned `Andrica/Tasks/<TaskID>.lean` and `Andrica/Defs.lean`.
   - Read `research/mathlib_kb/INDEX.md` and the specific `research/mathlib_kb/0*.md` catalog(s) relevant to your task.
2. **Query Mathlib Before Proving Helpers**:
   - Run `python3 scripts/kb_search.py "<keyword>" --module <Module>` in the sandbox to find exact Lean v4.36 signatures.
3. **Iterate & Verify**:
   - Edit **only** `Andrica/Tasks/<TaskID>.lean`. Keep the target theorem signature byte-for-byte identical to the spec.
   - Check compilation with `lake env lean Andrica/Tasks/<TaskID>.lean`.
4. **Handoff Summary**:
   - Report `STATUS` (`PROVED` / `DECOMPOSED` / `BLOCKED`), Mathlib lemmas used, and any newly uncovered Mathlib theorems worth adding to `research/mathlib_kb/`.
