---
name: carbon-reeval-loop
description: >-
  Use this skill in the Carbon coordinator session to run the continual multi-wave
  discovery and verification loop toward full `AndricaConjecture`: stress-test candidate
  lemmas computationally in `research/scratch/`, mine Mathlib & `external/grh-lean` into
  `research/mathlib_kb/`, dispatch parallel Neon (`flash`) proof subagents on isolated
  tasks, audit proofs via `scripts/check.sh`, and advance from verified stepping stones
  to the unconditional endgame proof.
---

# Carbon Coordinator Discovery & Verification Loop

Full `AndricaConjecture` (`∀ n : ℕ, AndricaAt n`) is known to admit a complete proof; this loop drives clean-room discovery and kernel verification from stepping stones to the final theorem without proof churn.

## Phase 1 — Parallel Endgame Search, Falsification & Task Selection (24h Push Mode)
1. Review `research/WHITEBOARD.md`, `research/STRATEGY.md`, and `research/PROGRESS_LOG.md`. First check `Andrica/Tasks/` for any already-proved task files not yet promoted to canonical `Andrica/*.lean` — if present, promote and audit them immediately before staging new tasks.
2. **Parallel Stage II Endgame Discovery (`research/scratch/`)**: Do **not** wait for all Stage I bridges before attacking Stage II. In every wave from Wave 9 onward, dedicate Python experiments in `research/scratch/` to discovering a **compact (`< 10k` LOC)** mechanism closing `AndricaConjecture` across primes up to `10^7` (especially maximal-gap primes `7, 23, 113, 1327, 31397, 370261, 492113, 1357201, 2010733`), prioritizing:
   - **Priority A (Zero-Toolchain-Port Path)**: GRH-free Prong 3 smooth-interval divisibility / primorial-LCM / Gelfond–Schnirelman valuation contradiction (`→ T31` in `Andrica/Counterexample.lean`), which yields unconditional `AndricaConjecture` directly in `v4.36.0` without touching `grh-lean`.
   - **Priority B (Compact Spectral Path)**: Short Guinand–Weil / Beurling–Selberg sign-definite explicit-formula minorant on real GRH zeros (`→ T20h` in `Andrica/ZeroCancellation.lean`), closing `AndricaConjecture` under `[Fact DirichletLNonvanishingRightOfHalf]` first and back-porting `Andrica` (`~6k` LOC) to `grh-compact` (`v4.35.0`) rather than forward-porting `76k` LOC of `grh-lean`.
3. **Mathlib & `grh-lean` Recon**: Search Mathlib via `python3 scripts/kb_search.py "<query>"` or spawn `invoke_subagent(TypeName="neon-mathlib-scout", Model="flash", ...)` to check existing APIs in `.lake/packages/mathlib` and `external/grh-lean`.
4. Add milestone stubs (or stage standalone task files `Andrica/Tasks/<TaskID>.lean`), register any canonical stubs in `research/WHITEBOARD.md`, and pin `<type-hash>` entries in `research/statements.lock`.

## Phase 2 — Parallel Neon Proof Dispatch
Launch 2–5 independent tasks concurrently using either:
- Multiple parallel `invoke_subagent(TypeName="neon-prover", Model="flash", Workspace="inherit", ...)` calls in a single turn, **or**
- `run_workflow(ScriptPath="/Users/roberthamilton/Desktop/anchorwatch/andrica/research/workflows/neon_wave.py", Args={"tasks": [...]}, Description="Run Neon proof wave")`.

Each Neon task prompt MUST specify:
- Exact task file `Andrica/Tasks/<TaskID>.lean` (the ONLY file it may edit).
- Relevant `research/mathlib_kb/*.md` files to read first.

## Phase 3 — Integration & Kernel Audit
When the Neon wave completes:
1. Inspect each `PROVED` task file in `Andrica/Tasks/`.
2. **Mathlib Cross-Check**: Check whether any verbose helper lemma proved by Neon can be replaced by an existing Mathlib lemma (`python3 scripts/kb_search.py`). Record reusable lemmas/idioms in `research/mathlib_kb/04_discovered_patterns.md`.
3. Move verified proofs into canonical `Andrica/*.lean` modules (replacing `sorry`), update `research/WHITEBOARD.md` (graduate from `Open Stubs` to `Proved Declarations`), and run `lake build Andrica`, `lake lean research/Audit.lean`, `python3 scripts/audit_board.py research/last_audit.txt`, and `python3 scripts/verify_grh_interface.py`.

## Phase 4 — Stepping-Stone Closure & Endgame Pivot Evaluation
Append a Wave entry to `research/PROGRESS_LOG.md` answering:
1. **Stepping-Stone & Bridge Closure**: Which unproved bridge predicates (`PerronPsiLogSqBound`, `ShortIntervalPsiBridge`, `SelbergSecondMomentBridge`, `[Fact DirichletLNonvanishingRightOfHalf]`) or structural stepping stones moved closer to zero-assumption closure?
2. **Stalled Tasks**: Did any task fail twice? Either (a) dispatch `neon-mathlib-scout` for missing API, (b) decompose into 2–3 crisp intermediate lemmas with proved glue, or (c) stress-test small/large cases in `research/scratch/` and record refuted helpers in `Pruned / Blocked Approaches`.
3. **Endgame Convergence**: Ensure every wave either discharges a concrete stepping stone on the shortlist or sharpens one of the three endgame prongs (`Prong 1` sign-definite explicit formulas on real GRH zeros → `T20h`; `Prong 2` parity-breaking GRH bilinear sieves → `T10`; `Prong 3` smooth-interval / primorial divisibility contradiction → `¬∃ n, ¬AndricaAt n`).
