# Andrica Lean 4 Research Workspace Rules

> **Start here:** `research/CURRENT.md` (≤ 10 KB live state) → `research/STRATEGY.md` (plan & gates) → `research/WHITEBOARD.md` (full ledger, archive of diagnostics).

## Research Objective

The objective is a kernel-checked proof of the open proposition `AndricaConjecture` (`∀ n : ℕ, √p_{n+1} - √p_n < 1`). It requires a prime in every Andrica window, including an isolated worst case. State `RiemannHypothesis` and GRH (`[Fact DirichletLNonvanishingRightOfHalf]`) explicitly wherever they enter. A verified finite prefix can be joined to a tail theorem once their ranges meet.

We run **parallel unconditional/RH milestone formalization (Tracks A1–A3)** alongside a **disciplined, scratch-first direct proof search (Tracks B1–B2)**. `research/STRATEGY.md` is the single source of truth for track priorities, model tests, and promotion criteria across all coordinator and worker runbooks. The main library allows any file size and import structure consistent with the canonical trust policy; apply OMA packaging rules only to isolated OMA exports (`Andrica/OMABridge*.lean`, `unconditional/`).

## Gate −1 (Adversarial Filter) & Anti-Churn Rule

1. **Gate −1 — Test the proposed implication**: Write the exact hypotheses `H` and desired estimate `E`. To rule out `H → E`, exhibit a model satisfying every hypothesis in `H` and violating `E`. A class-wide obstruction also requires a justification that every method in the class uses only `H`. Record which conditions each model satisfies, violates, or leaves unverified.
   - **Liouville parity (`1 + λ`)**: tests parity-blind sieve inputs (`T188` certifies the exact identity on `S_ann`).
   - **Zero perturbations (`B6`) & sublists (`L_pos`)**: test spectral estimates using only zero statistics or incomplete zero sets. Where a theorem pins genuine zeros via Weierstrass factorization (e.g. `T191`), test the twist/moment obstruction directly via Parseval, Landau–Gonek, and remainder thresholds.
   - **Length-85 CRT interval (`J_CRT`)**: tests local divisibility arguments that ignore the quadratic height ceiling `p_n < (s + 1)^2`.
   - **Zero-free-region models**: test whether an explicit-formula exception bound (`A1`) requires a super-logarithmic zero-free region (Vinogradov–Korobov) beyond de la Vallée Poussin.
2. **Gate 0 — Stress-test the unresolved estimate itself**: Never validate a premise merely by checking an implication ending in `AndricaAt` on a range where Andrica already holds. Report exact predicate, range, filters, evaluated cases, failures, and tolerances, including maximal-gap primes `7, 23, 113, 1327, 31397, 370261, 492113, 1357201, 2010733`.
3. **Anti-Churn Rule (Zero New OSC Inflation)**: Do **not** stage or promote any new Open Sufficient Condition (OSC / "Endgame Gateway") Lean file unless its unresolved analytic estimate has first survived both Gate −1 and Gate 0 in `research/scratch/` **and** carries a concrete, non-circular proof mechanism.

## Honest Labelling & Metrics

- **Terminology**: Call sufficient conditions **"Open Sufficient Conditions (OSC)"**, not "Endgame Gateways"; call exact reformulations **"Equivalences"**. Name new GRH-dependent declarations `..._of_grh` (never `..._of_solvedGRH`). Existing locked names stay unchanged (`statements.lock`).
- **Prohibited inflation**: Never write "100%-GRH-free endgame", "breaking parity", "closes Andrica", or "solved GRH" in docs/logs unless literally kernel-verified. Every `[Fact DirichletLNonvanishingRightOfHalf]` result is **conditional**.
- **Progress reports** state the exact theorem proved (and its assumptions), any remaining pointwise estimate, and exact numerical scopes.

## Architecture, Subagent Roster & Task IDs

- **Carbon Coordinator** (main session): owns canonical modules (`Andrica.lean`, `Andrica/*.lean` outside `Tasks/`), `research/CURRENT.md`, `research/WHITEBOARD.md`, `research/STRATEGY.md`, `research/PROGRESS_LOG.md`, `research/statements.lock`, and `research/mathlib_kb/`. Mechanically verifies every `PROVED` task (`lake env lean` + `#print axioms`), promotes, runs `scripts/check.sh`, and commits after every wave.
- **Specialist Subagent Roster** (registered via `define_subagent` at coordinator startup):
  - `neon-prover` (`Model: "flash"`, `EnableWriteTools: true`): edits **exclusively** its assigned `Andrica/Tasks/<UniqueID>.lean` in `Workspace: "inherit"`. Never weakens or alters a target signature; reports `BLOCKED` + counterexample if false/vacuous.
  - `neon-mathlib-scout` (`Model: "flash"`, `EnableWriteTools: true` read-only by prompt): runs `scripts/kb_search.py` and inspects `.lake/packages/mathlib` + `Andrica/Vendor/` to return exact v4.36 signatures and blueprints.
  - `gate-auditor` (`Model: "inherit"`, `EnableWriteTools: true`): builds and runs Gate −1 / Gate 0 Python falsification labs strictly inside `research/scratch/`.
  - `lit-architect` (`Model: "inherit"`, `EnableWriteTools: false`): maps published proofs into exact, gap-free dependency DAGs over existing `Andrica.*` and Mathlib declarations.
- **Globally Unique Task IDs**: All new tasks use track-prefixed monotonic IDs (`A1_01`, `A2_01`, `A3_01`, `B1_01`, `B2_01`, ...). Never reuse `T<num>` IDs.

## Audit & Trust Invariants (`research/Audit.lean`)

1. **`proved`**: depends only on `[propext, Classical.choice, Quot.sound]`.
2. **`stub`**: depends on `sorryAx`; allowed in canonical `Andrica.*` **only** when listed in `## Open Stubs` of `research/WHITEBOARD.md`.
3. **`lowtrust`**: depends on `native_decide` (`Lean.ofReduceBool` / `Lean.trustCompiler`); strictly restricted to `Andrica.LowTrust.*`.
4. **`violation`**: custom `axiom`s or `native_decide` outside `Andrica.LowTrust.*` fail `scripts/check.sh`.

## External GRH Artifacts (Provenance)

- `external/grh-lean` (Lean `v4.35.0`, Mathlib `56a00585`): per its README, "passed machine checks only; no mathematician has read it through, and no paper comes with it."
- `unconditional/` targets `leanprover-community/riemann-hypothesis@507a75d91d` (Lean `v4.36.0`, no open-source licence → never vendored).
- `Andrica/GRHLean.lean` mirrors `Statements.lean` verbatim (`scripts/verify_grh_interface.py`). All declarations with `[Fact DirichletLNonvanishingRightOfHalf]` are conditional.

## Repository Hygiene & Mathlib v4.36.0 Conventions

- Commit after every promoted wave (no untracked canonical modules); lock every newly promoted canonical theorem in `research/statements.lock`.
- Regenerate `research/last_audit.txt` via `scripts/check.sh` **before** updating counts in docs.
- Keep `research/CURRENT.md` ≤ 10 KB; consult `research/WHITEBOARD.md` by grep rather than full reads.
- Consult `research/mathlib_kb/INDEX.md` and `python3 scripts/kb_search.py "<regex>"` before proving helpers; import `Mathlib.Analysis.Real.Sqrt` (never `Mathlib.Data.Real.Sqrt`); invoke `lake` directly (`lake build Andrica`, `lake lean research/Audit.lean`, `lake env lean Andrica/Tasks/<File>.lean`).
