---
name: carbon-reeval-loop
description: >-
  Use this skill in the Carbon coordinator session to run the multi-wave research and
  verification loop on Andrica's conjecture (an open problem): apply the Gate −1
  adversarial filter and Gate 0 numerics in `research/scratch/`, prioritize Tier A
  formalization targets (almost-all Andrica, Chen-type P₂, CMS 22/25, upstreaming,
  ladder), dispatch parallel Neon (`flash`) proof subagents on isolated tasks, audit via
  `scripts/check.sh`, and maintain `research/CURRENT.md` and the OSC Ledger.
---

# Carbon Coordinator Research & Verification Loop

`AndricaConjecture` (`∀ n : ℕ, AndricaAt n`) is **open**. This loop produces durable, kernel-verified progress (Tier A) while searching for a genuinely new mechanism (Tier B) under strict adversarial filtering. Never describe an open sufficient condition as closing the conjecture.

## Phase 1 — State Review & Task Selection
1. Read `research/CURRENT.md` (live state), then `research/STRATEGY.md`. Grep `research/WHITEBOARD.md` (`Pruned`, `OSC Ledger`) instead of reading it in full.
2. Promote any already-proved `Andrica/Tasks/` files not yet in canonical modules; audit them first.
3. Choose tasks with the budget **≥ 70 % Tier A / upstreaming, ≤ 30 % Tier B scratch**:
   - **Tier A**: next staircase step of A1 (zero density → almost-all short-interval primes → Andrica failure count), A2 (linear sieve → `P₄` → `P₃` → `P₂`), A3 (CMS `22/25`), A4 (Mathlib upstreaming), A5 (ladder).
   - **Tier B**: B1 (Gaussian-annulus Type II), B2 (conditional landscape + B6 witness), B3 (archimedean coupling) — scratch/paper only until they pass Gates −1 and 0.
4. **Gate −1 (adversarial filter)** for every new OSC / endgame inequality: show it is **false** on at least one relevant model — `μ_fake = 1 + λ` (sieve/congruence/linear weights), B6 GUE-preserving zero perturbation (spectral), `J_CRT` (local/divisibility). If it holds on the model, prune the **class** in WHITEBOARD `Pruned` and do not dispatch. Record the verdict in the scratch script header.
5. **Gate 0 (numerics)**: stress-test in `research/scratch/` to `10^7` and on maximal-gap primes `7, 23, 113, 1327, 31397, 370261, 492113, 1357201, 2010733`.
6. **Mathlib recon**: `python3 scripts/kb_search.py "<query>"` or `invoke_subagent(TypeName="neon-mathlib-scout", Model="flash", ...)`.
7. Stage task files `Andrica/Tasks/<TaskID>.lean`, register any canonical stubs in WHITEBOARD `Open Stubs`, pin hashes in `research/statements.lock`.

## Phase 2 — Parallel Neon Proof Dispatch
Launch 2–5 independent tasks concurrently using either:
- multiple parallel `invoke_subagent(TypeName="neon-prover", Model="flash", Workspace="inherit", ...)` calls in one turn, **or**
- `run_workflow(ScriptPath="/Users/roberthamilton/Desktop/anchorwatch/andrica/research/workflows/neon_wave.py", Args={"tasks": [...]}, Description="Run Neon proof wave")`.

Each Neon prompt MUST specify the exact task file (the ONLY file it may edit) and the relevant `research/mathlib_kb/*.md` files, and must ask for `BLOCKED` + counterexample if the statement looks false or vacuous.

## Phase 3 — Integration & Kernel Audit
1. Inspect each `PROVED` task file.
2. Golf against Mathlib (`scripts/kb_search.py`); record idioms in `research/mathlib_kb/04_discovered_patterns.md`; tag upstreamable units (A4).
3. Promote into canonical `Andrica/*.lean`, then run `scripts/check.sh` (build, `research/Audit.lean`, `audit_board.py`, `verify_grh_interface.py`). Quote counts **only** from the freshly regenerated `research/last_audit.txt`.
4. **Commit** the wave (no untracked canonical modules).

## Phase 4 — Evaluation & Logging
Append a wave entry to `research/PROGRESS_LOG.md` and refresh `research/CURRENT.md` (≤ 10 KB) answering:
1. **Tier A velocity**: which staircase step closed (A1–A5)? If none for two waves, decompose the step or switch target.
2. **OSC Ledger delta**: any new OSC — its residual hypothesis, the Gate −1 model that kills it (or why none does). Any new class pruned.
3. **Stalled tasks**: scout missing API, decompose into 2–3 lemmas with proved glue, or refute numerically and log in `Pruned`.
4. **Language check**: no "solved", "closes Andrica", "100%-GRH-free endgame", or "breaking parity" unless literally kernel-verified; GRH results labelled conditional.
