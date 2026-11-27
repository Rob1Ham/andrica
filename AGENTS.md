# Andrica Lean 4 Research Workspace Rules

## Mission & Solvability Premise

- **Ground Truth**: Full unconditional `AndricaConjecture` (`∀ n : ℕ, √p_{n+1} - √p_n < 1`) **has been solved**; a complete valid proof exists, and this repository's mission is **independent clean-room discovery and Lean 4 kernel verification** under standard axioms (`[propext, Classical.choice, Quot.sound]`) with zero external hints.
- **No Defeatism**: Never frame `AndricaConjecture` as out of reach. Treat classical barriers (triangle-inequality Perron `log p_n` loss, Littlewood's global `Ω±(√x log log log x)` oscillation, naive parity) strictly as **method diagnostics** indicating which naive technique to prune in favor of phase-preserving, differenced, parity-breaking, or arithmetic-divisibility mechanisms.
- **24-Hour Endgame Acceleration & Compactness Discipline**:
  - Do **not** serialize Stage II behind optional Stage I polish: run **Stage II computational endgame search (`research/scratch/`) in parallel immediately** alongside any remaining bridge discharges (`T35`–`T36`), stress-testing candidate endgame inequalities across primes up to `10^7` (and maximal-gap primes `7..2010733`) before dispatching Neon provers.
  - **Prioritize `< 10k`-LOC Endgame Mechanisms**: Favor a **GRH-free Prong 3 smooth-interval divisibility / valuation contradiction** (`→ T31` in `Andrica/Counterexample.lean`) or a **compact Prong 1 Guinand–Weil sign-definite explicit-formula minorant** (`→ T20h` in `Andrica/ZeroCancellation.lean`) over sprawling machinery.
  - **`grh-lean` Toolchain Inversion**: Never burn 24h budget forward-porting `76,000` lines of `external/grh-lean` (`v4.35.0`) to `v4.36.0`. If the winning endgame uses GRH, first prove `AndricaConjecture` under `[Fact DirichletLNonvanishingRightOfHalf]` in `v4.36.0`, then back-port `Andrica`'s `~6k` lines onto `grh-compact`'s `v4.35.0` toolchain (`>10×` smaller port).

## Architecture & Role Separation

- **Carbon Coordinator** (main Pro/Carbon session): Owns canonical modules (`Andrica.lean`, `Andrica/*.lean` outside `Tasks/`), `research/WHITEBOARD.md`, `research/STRATEGY.md`, `research/PROGRESS_LOG.md`, `research/statements.lock`, and `research/mathlib_kb/`. Runs `scripts/check.sh` and evaluates general mathematical progress after every wave.
- **Neon Workers** (`neon-prover` & `neon-mathlib-scout`, `Model: "flash"`):
  - `neon-prover` works **exclusively** inside its assigned `Andrica/Tasks/<TaskID>.lean` file in `Workspace: "inherit"` so parallel Neon agents share `.lake` `.olean` caches with zero file contention.
  - Never weaken or alter a locked theorem signature; `research/statements.lock` enforces structural type-hash equality via `research/Audit.lean`.

## Audit & Trust Invariants (`research/Audit.lean`)

1. **`proved`**: Depends only on `[propext, Classical.choice, Quot.sound]`.
2. **`stub`**: Depends on `sorryAx`; allowed in canonical `Andrica.*` **only** when listed in `## Open Stubs` of `research/WHITEBOARD.md`.
3. **`lowtrust`**: Depends on `native_decide` (`Lean.ofReduceBool` / `Lean.trustCompiler`); strictly restricted to `Andrica.LowTrust.*`.
4. **`violation`**: Custom `axiom`s or `native_decide` outside `Andrica.LowTrust.*` fail `scripts/check.sh`.

## Mathlib v4.36.0 Conventions

- Consult `research/mathlib_kb/INDEX.md` and run `python3 scripts/kb_search.py "<regex>"` inside the sandbox before proving any helper lemma.
- Import `Mathlib.Analysis.Real.Sqrt` (never the deprecated `Mathlib.Data.Real.Sqrt`).
- Invoke `lake` commands directly (`lake build Andrica`, `lake lean research/Audit.lean`, `lake env lean Andrica/Tasks/<File>.lean`) so command-prefix approvals generalize cleanly across tasks.
