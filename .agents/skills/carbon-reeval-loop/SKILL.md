---
name: carbon-reeval-loop
description: >-
  Use this skill in the Carbon coordinator session to orchestrate the multi-wave research
  and verification loop on Andrica's conjecture: register the 4-role specialist subagent
  roster, enforce Gate −1 / Gate 0 and the Anti-Churn Rule, reuse external Lean proofs
  (`cramer-rh`, `erdos-233`) via license-clean bridges, focus active formalization and
  research on the worst gap (Track A2 `P₄→P₃→P₂`, Track B1–B2 scratch-first worst-gap
  search, shared MVT/harmonic tools), mechanically verify every proof, audit via
  `scripts/check.sh`, and maintain `research/CURRENT.md`, `WHITEBOARD.md`, and `PROGRESS_LOG.md`.
---

# Carbon Coordinator Research & Verification Loop

`AndricaConjecture` (`∀ n : ℕ, AndricaAt n`) is **open**. `research/STRATEGY.md` is the single source of truth for priorities, external-proof reuse, model tests, and promotion criteria. Never describe an open sufficient condition as closing the conjecture.

## Phase 0 — Session Bootstrap
1. Register the 4 specialist subagent types via `define_subagent` if not yet defined in this session: `neon-prover` (`flash`), `neon-mathlib-scout` (`flash`), `gate-auditor` (`inherit`), and `lit-architect` (`inherit`).
2. Read `research/CURRENT.md` (live state) and `research/STRATEGY.md`. Grep `research/WHITEBOARD.md` (`Open Stubs`, `OSC Ledger`, `Pruned`) instead of reading it in full.

## Phase 1 — State Review, Gates & Task Selection
1. **Anti-Churn Rule**: Never stage or promote a new OSC / "Endgame Gateway" Lean file unless its unresolved worst-gap estimate has first survived both Gate −1 and Gate 0 in `research/scratch/` AND has a concrete, non-circular proof mechanism.
2. **External-Proof Reuse Policy**: Do not re-formalize explicit RH `22/25` (`senamakel/cramer-rh`, GPL-3.0) or RH-discharged Erdős #233 `log⁴` (`senamakel/erdos-233`, GPL-3.0) from scratch; expose only thin, license-clean adapters in `Andrica` (never vendor GPL code into canonical `Andrica/`).
3. **Worst-Gap Track Portfolio**:
   - **A2 (Unconditional worst-window `P₄ → P₃ → P₂` in every Andrica window)**: linear lower-bound sieve (`f(s) > 0`, `s > 2`) → `P₄` at trivial level `H / log^C x` → Richert weighted sieve (`P₃`) → Chen `P₂` using existing `T180` (`θ < 17/30`) bilinear Weyl sawtooth.
   - **B1–B2 (Direct worst-gap search — scratch-first)**: resolve `T191` (`wave43_t191_twist_audit.py`), then probe structured narrow-band `[0.4667, 0.50]` Type-II / `T165.2` 4th-moment / Harman+RH / Kloosterman-spectral / discrete-support worst-gap bounds in `research/scratch/`. Zero Lean dispatch until Gates −1 and 0 pass with a real proof plan.
   - **E / A1_01 (Bridges & shared harmonic tools)**: thin external-proof adapters (`E_01`) + Montgomery–Vaughan Dirichlet-polynomial MVT (`A1_01`) from Apache-2.0 `Andrica.Vendor.HilbertReal`/`HilbertCsc`.
4. **Gate −1 & Gate 0**: Dispatch `gate-auditor` on every proposed worst-gap estimate; record tested predicates, ranges, filters, case counts, failures, and tolerances verbatim.
5. **Mathlib Recon**: Dispatch `neon-mathlib-scout` (or run `python3 scripts/kb_search.py "<regex>"`) before staging tasks so every staged task uses verified Lean v4.36 signatures.
6. **Stage Isolated Task Files**: Assign globally unique track-prefixed IDs (`A2_01`, `A1_01`, `B1_01`, `E_01`, ...). Never reuse `T<num>` IDs. Place specs in `Andrica/Tasks/<ID>_<Name>.lean`.

## Phase 2 — Parallel Subagent Wave Dispatch
Launch 3–5 independent subagents concurrently in one turn (`neon-prover` with `Model: "flash"`, `Workspace: "inherit"`, plus parallel `neon-mathlib-scout` / `gate-auditor` / `lit-architect` calls) or invoke `run_workflow` with `research/workflows/neon_wave.py`.

## Phase 3 — Mechanical Verification, Promotion & Kernel Audit
1. **Mechanically verify**: Coordinator runs `lake env lean <task_file>` and `#print axioms` on every `PROVED` target theorem.
2. Promote verified modules into canonical `Andrica/*.lean` + `Andrica.lean`, append every new canonical theorem to `research/statements.lock`, run `scripts/check.sh --pin-unpinned`, and verify `0` violations, `0` untracked stubs, and `verify_grh_interface.py` PASS. Quote counts **only** from freshly regenerated `research/last_audit.txt`.
3. **Commit** the wave (no untracked canonical modules).

## Phase 4 — Evaluation & Logging
Append a wave entry to `research/PROGRESS_LOG.md`, update `research/WHITEBOARD.md`, and refresh `research/CURRENT.md` (≤ 10 KB) with exact verified theorems, worst-gap Gate −1/0 outcomes, and honesty checks.
