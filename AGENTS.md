# Andrica Lean 4 Research Workspace Rules

> **Start here:** `research/CURRENT.md` (≤ 10 KB live state) → `research/STRATEGY.md` (plan & gates) → `research/WHITEBOARD.md` (full ledger, archive of diagnostics).

## Mission & Calibration

- **Status (calibrated, 2026-11-27)**: `AndricaConjecture` (`∀ n : ℕ, √p_{n+1} - √p_n < 1`) is an **open problem**. No accepted proof is known. It implies Legendre's conjecture (Landau's 4th problem), and even RH only yields `p_{n+1} - p_n ≪ √p_n log p_n` (best constant `22/25`, Carneiro–Milinovich–Soundararajan). Do **not** assert or assume that a proof exists; do not write "solved", "known to admit a proof", or "endgame closes" for anything that is not kernel-verified.
- **Ambition without miscalibration**: We still aim at the full theorem and treat classical barriers as **method diagnostics**, not reasons to stop. But diagnostics must be acted on: when an adversarial model certifies that a *whole method class* cannot distinguish primes from a fake, we prune the class, not just the instance (see Gate −1).
- **Three-part mission** (in priority order of guaranteed value):
  1. **Tier A — Formalize the strongest known results on the path** (unconditional almost-all Andrica with power saving, Chen-type `P₂` in every Andrica window, CMS `22/25` under RH, ladder extensions) and **upstream** reusable infrastructure to Mathlib.
  2. **Tier B — Search for genuinely new mechanisms** that could close the gap, under the Gate −1 adversarial filter, starting in `research/scratch/` and on paper before any Lean dispatch.
  3. **Trust** — keep the library kernel-clean, honestly labelled, and reproducible.
- **No Artificial Size or Import Restrictions**: optimize for mathematical truth and kernel verification under `[propext, Classical.choice, Quot.sound]`; no `≤ 512 KiB`, single-file, or Mathlib-only constraint (OMA exports stay isolated in `Andrica/OMABridge*.lean` / `unconditional/`).

## The Two Walls (what any closing argument must overcome)

1. **Exponent wall (unconditional)**: best known is a prime in `[x, x + x^{0.525}]` (Baker–Harman–Pintz). Andrica needs `x^{1/2}` with constant `2`. Lindelöf / Density Hypothesis give only `x^{1/2+ε}`.
2. **Log wall (under RH/GRH)**: RH gives `√x log x`; removing the `log` needs information beyond RH + pair correlation (Heath-Brown: RH + PCC ⇒ only `o(√p log p)`). GRH for Dirichlet L-functions does **not** push the gap exponent below `1/2`.

## Gate −1: Adversarial-Model Filter (mandatory before Gate 0)

Every proposed endgame inequality / open sufficient condition (OSC) must be shown **false on at least one adversarial model that its proof method cannot distinguish from the primes**:

| Model | Applies to | Reference |
| :--- | :--- | :--- |
| **Liouville parity model** `μ_fake(m) = 1 + λ(m)` | any sieve / Buchstab / Selberg / congruence / linear-divisor-weight argument | WHITEBOARD Pruned #24, #32, #33, #35 |
| **GUE-preserving zero perturbation** (B6: `γ̃_k = γ_k - (c/(log p log y)) sin(γ_k log y)`) and positive-cosine sublists | any explicit-formula / spectral / zero-statistics argument | Pruned #13, #21, #30 |
| **CRT pseudo-interval** `J_CRT` (`x_CRT = 1,173,441,490,596,317`, length 85, all `minFac ≤ 43`) | any local / congruence / divisibility / carry argument not using `p_n < (s+1)²` | Pruned #14, #16, #19 |

If the OSC's hypothesis **also holds on the model**, no method blind to that model can prove it: log the *class* as pruned in WHITEBOARD and do not dispatch Neon provers. Record the Gate −1 verdict in the scratch script header and in the OSC Ledger.

## Honest Labelling & Metrics

- **Terminology for new work**: call sufficient conditions **"Open Sufficient Conditions (OSC)"**, not "Endgame Gateways"; call exact reformulations **"Equivalences"**. Name new GRH-dependent declarations `..._of_grh` (not `..._of_solvedGRH`). Existing locked names stay unchanged (renaming breaks `statements.lock`).
- **Prohibited inflation**: "100%-GRH-free endgame", "breaking parity", "closes Andrica", "solved GRH" in docs/logs unless literally kernel-verified. GRH enters this library only as the hypothesis `[Fact DirichletLNonvanishingRightOfHalf]`; every such result is **conditional**.
- **Metrics**: do not headline proved-declaration counts. Each wave reports (a) Tier A milestones closed, (b) changes to the **OSC Ledger** (new OSC, its residual hypothesis, the killing model or why none kills it), (c) Mathlib-upstreamable units produced.

## Architecture & Role Separation

- **Carbon Coordinator** (main session): owns canonical modules (`Andrica.lean`, `Andrica/*.lean` outside `Tasks/`), `research/CURRENT.md`, `research/WHITEBOARD.md`, `research/STRATEGY.md`, `research/PROGRESS_LOG.md`, `research/statements.lock`, and `research/mathlib_kb/`. Runs `scripts/check.sh`, applies Gate −1 / Gate 0, and evaluates progress after every wave.
- **Neon Workers** (`neon-prover` & `neon-mathlib-scout`, `Model: "flash"`):
  - `neon-prover` works **exclusively** inside its assigned `Andrica/Tasks/<TaskID>.lean` in `Workspace: "inherit"` (shared `.lake` caches, zero file contention).
  - Never weaken or alter a locked theorem signature; `research/statements.lock` enforces structural type-hash equality via `research/Audit.lean`.
  - If a target statement looks false or vacuous, report `BLOCKED` with the counterexample rather than proving a weakened variant.

## Audit & Trust Invariants (`research/Audit.lean`)

1. **`proved`**: depends only on `[propext, Classical.choice, Quot.sound]`.
2. **`stub`**: depends on `sorryAx`; allowed in canonical `Andrica.*` **only** when listed in `## Open Stubs` of `research/WHITEBOARD.md`.
3. **`lowtrust`**: depends on `native_decide` (`Lean.ofReduceBool` / `Lean.trustCompiler`); strictly restricted to `Andrica.LowTrust.*`.
4. **`violation`**: custom `axiom`s or `native_decide` outside `Andrica.LowTrust.*` fail `scripts/check.sh`.

## External GRH Artifacts (provenance)

- `external/grh-lean` (Lean `v4.35.0`, Mathlib `56a00585`): per its README, "passed machine checks only; no mathematician has read it through, and no paper comes with it."
- `unconditional/` targets `leanprover-community/riemann-hypothesis@507a75d91d` (Lean `v4.36.0`, no open-source licence → never vendored).
- `Andrica/GRHLean.lean` mirrors the `Statements.lean` interface verbatim (`scripts/verify_grh_interface.py`). Treat all `[Fact DirichletLNonvanishingRightOfHalf]` results as conditional in docs until an unconditional build is actually run and recorded in `PROGRESS_LOG.md`.

## Repository Hygiene

- Commit after every promoted wave (no untracked canonical modules).
- Regenerate `research/last_audit.txt` via `scripts/check.sh` **before** updating any counts in docs.
- Keep `research/CURRENT.md` ≤ 10 KB; WHITEBOARD's long diagnostic list is an archive, consulted by grep, not read in full each wave.

## Mathlib v4.36.0 Conventions

- Consult `research/mathlib_kb/INDEX.md` and run `python3 scripts/kb_search.py "<regex>"` inside the sandbox before proving any helper lemma.
- Import `Mathlib.Analysis.Real.Sqrt` (never the deprecated `Mathlib.Data.Real.Sqrt`).
- Invoke `lake` commands directly (`lake build Andrica`, `lake lean research/Audit.lean`, `lake env lean Andrica/Tasks/<File>.lean`) so command-prefix approvals generalize cleanly across tasks.
