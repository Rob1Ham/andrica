# CURRENT — Live Research State (keep ≤ 10 KB)

*Updated 2026-11-27 (Strategic Recalibration). Read this first; then `STRATEGY.md`; grep `WHITEBOARD.md` as an archive.*

## 1. Status in one paragraph
`AndricaConjecture` is **open** (implies Legendre). The library holds a large, kernel-clean body of formalized analytic number theory (`[propext, Classical.choice, Quot.sound]` only; zero `native_decide`; GRH only as `[Fact DirichletLNonvanishingRightOfHalf]`). Verified: Andrica for all `p_n < 10^7`; density-1; under RH/GRH: `andricaDiff n ≤ max 1 (C log p_n)`, `g_n ≤ (19/10)√p log p`, `O(log³ p_N)` exception counts. **Last audit (2026-11-27 18:48, `scripts/check.sh`): `proved=1012, stub=0, lowtrust=0, violations=0`, `780` locked hashes, GRH interface PASS, `183` top-level imports in `Andrica.lean`.** No result yet narrows the gap above the ladder: all "Endgame Gateways" are equivalences or open sufficient conditions (OSC Ledger in WHITEBOARD).

## 2. The gap
- **Exponent wall** (unconditional): best known prime-in-short-interval exponent `0.525`; need `1/2` with constant `2`.
- **Log wall** (under RH): `√x log x → 2√x`; not implied by RH + zero statistics; GRH does not lower the exponent below `1/2`.

## 3. Active work queue (priority order)

| # | Target | Next concrete step |
| :--- | :--- | :--- |
| A1 | Unconditional almost-all Andrica, `#{¬AndricaAt, p_n ≤ x} ≪ x^δ`, `δ < 1/2` | Formalize Montgomery–Vaughan mean value theorem for Dirichlet polynomials from Vendor `HilbertCsc`; spec an Ingham-type zero-density statement and stress-test constants in scratch |
| A2 | Chen-type `P₂` in every Andrica window | Spec linear lower-bound sieve (`f(s) > 0`, `s > 2`) and the `P₄` corollary at trivial level `H^{1-ε}` |
| A3 | CMS `22/25` under RH | Diff T77 (`SharpCramerCore`) against CMS extremal-function inputs; list missing lemmas |
| A4 | Mathlib upstreaming | Package `VonKoch/` and `PrattTree` first |
| A5 | Ladder to `10^9` | Benchmark per-rung kernel cost in `Verified10M`; estimate total |
| B1 | Gaussian-annulus Type II failing on `μ_fake` | Gate −1 lab only (scratch), no Lean |
| B2 | Conditional landscape + B6 insufficiency witness | Write precise statements in scratch |
| B3 | Archimedean coupling vs `J_CRT` | Gate −1 lab only |

**Frozen (no new OSCs):** Prong 1 spectral gateways (B6-invariant), Prong 3 sieve/cofactor gateways (`μ_fake`-conserved), local arithmetic gateways (`J_CRT`-blind), Wave 41 `7/15` semiprime upper-bound line as an endgame (Pruned #38).

## 4. Gates (summary)
`−1` adversarial filter (`μ_fake`, B6, `J_CRT`) → `0` numerics to `10^7` + maximal-gap primes → `1` `scripts/check.sh` → `2` golf/upstream → `3` velocity (Tier A step closed or Ledger changed) → `4` class-level anti-churn.

## 5. Housekeeping debt
- [x] Commit untracked promoted modules (Waves 33–38B+) after a fresh `scripts/check.sh` (done 2026-11-27; 15 Wave-38B locks pinned).
- [x] Reconcile counts: authoritative count is `1012` (audit 2026-11-27 18:48); WHITEBOARD per-module table predates Waves 39+ promotions.
- [ ] `Andrica/Defs.lean` docstring still says "Known to admit a complete proof" — fix together with the next Lean change to `Defs.lean` (editing it now forces a full library rebuild).
- [ ] Record GRH artifact provenance decision (`external/grh-lean` v4.35 vs `leanprover-community/riemann-hypothesis@507a75d91d` v4.36) and whether an unconditional build was ever run.
- [ ] Archive WHITEBOARD `Proved Declarations` table into a generated index (it is ~70 % of the file).
