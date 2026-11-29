# Research strategy for Andrica’s conjecture

Updated November 27, 2026 (Carbon Coordinator — worst-gap & external-proof-reuse pivot). This file is the single source of truth for track priorities, Gate −1 / Gate 0 tests, and promotion criteria across `AGENTS.md`, `CURRENT.md`, and `.agents/skills/carbon-reeval-loop/SKILL.md`.

## 1. Target, verified starting point & external Lean proofs to reuse

For consecutive primes write `p = nthPrime n` and `g = primeGap n`. The open target `AndricaConjecture` asks for `g < 2√p + 1` for **every** `n : ℕ`—including an isolated worst gap.

| Result | Status & Provenance |
| --- | --- |
| Finite prefix (Lean-certified) | `Andrica.andricaAt_of_nthPrime_lt_10000733` (`Verified10M.lean`) covers all `664,579` primes `< 10⁷` (zero `native_decide`). |
| Finite prefix (published computation, not Lean-certified) | Sorenson–Webster (*Res. Number Theory*, 2025, `10.1007/s40993-024-00589-4`) verified Oppermann/Legendre up to `n = 7.05 × 10¹³`, implying Andrica for starting primes below `≈ 4.97 × 10²⁷`. Extending our finite ladder (`A5`) is therefore low-leverage until an explicit tail threshold exists. |
| Explicit RH `22/25` gap bound (external Lean, **reuse**) | `senamakel/cramer-rh` (Lean `v4.36.0`, Mathlib `fc4f59e5`, **GPL-3.0**) proves `Cramer.primeInShortInterval_cms_of_RH` (`22/25 √x log x` for `x ≥ 5` under RH, plus `Unconditional/` via `riemann-hypothesis`). **Do not re-formalize `19/10` or `22/25` from scratch**; provide only a thin interface bridge (isolated for license hygiene). |
| RH / `riemann-hypothesis`-discharged Erdős #233 `log⁴` & Selberg almost-all (external Lean, **reuse**) | `senamakel/erdos-233` (Lean `v4.36.0`, Mathlib `fc4f59e5`, **GPL-3.0**) proves `erdos_233_upper_bound_of_RH` (`O(N log⁴ N)`) and `selberg_almost_all_of_RH` (`h/log² x → ∞`), discharged in `Unconditional/` via `riemann-hypothesis`. Meanwhile canonical `Andrica` already proves `O((log 2p_N)³)` exception sparsity under RH (`T53`/`T54`) and RH-free `card_not_andricaAt_le_of_second_moment` (`RH.lean`). **Do not treat Erdős #233 as a first-formalization target.** |
| Reusable unconditional analytic stack in `Andrica` | `tendsto_density_andricaAt_one`, sharp Brun–Titchmarsh (`T94`), `Andrica.Vendor.*` (Apache-2.0 Montgomery–Vaughan large sieve, `HilbertCsc`, `HilbertReal`, `Digamma`, `Montgomery`), `T92` (Jackson–Fejér), `T102` (smooth Type-I to `2/3`), `T111` (Weyl `(1/6, 2/3)`), `T116` (Vaughan dispersed Type-II), `T126` (Selberg weights), `T138` (`U < d³ ⇒ Ω ≤ 2`), `T168` (`O(p^{23/48})` Jacobi asymptotic), `T180`/`T192` (`θ < 17/30` Weyl sawtooth), `T188` (kernel-verified Liouville boundary certificates), standalone `VonKoch/`. |

**The single missing step**: Neither almost-all theorems (`erdos-233`, `T53`) nor `O(√p log p)` RH gap bounds (`cramer-rh`, `T78`) nor finite computation (`4.97 × 10²⁷`) rule out an isolated square-root-scale worst gap above the verified range. All primary research and formalization effort now focuses on **uniform worst-gap estimates**.

## 2. Primary formalization & research tracks (Worst-Gap Focus)

### Track A2 — Unconditional worst-window `P₄ → P₃ → P₂` in every Andrica window (Primary Lean Track)
Unlike almost-all results, Track A2 proves a **uniform worst-case existence theorem in every sufficiently large Andrica window** `(p_n, p_n + 2√p_n + 1]` with zero exceptional set and zero RH/GRH assumptions, directly building and testing the exact short-interval sieve + exponential-sum machinery (`T180` `θ < 17/30`) that attacks the worst gap:
1. **`A2_01`**: Elementary linear lower-bound sieve (`f(s) > 0` for `s > 2`, Buchstab + Fundamental Lemma + `T126` Selberg upper bound, or Rosser–Iwaniec combinatorial lower sieve).
2. **`A2_02`**: Unconditional **`P₄`** (`Ω(m) ≤ 4`) in **every** sufficiently large Andrica window at trivial level `D = H / (log p_n)^C = p_n^{1/2 - ε}`.
3. **`A2_03`**: Richert weighted sieve upgrade to **`P₃`** in every Andrica window at trivial level `p_n^{1/2 - ε}`.
4. **`A2_04`**: Chen-type **`P₂`** (prime or semiprime) in every Andrica window by wiring well-factorable bilinear remainder bounds from our proved `θ < 17/30` Weyl sawtooth engine (`T180`) past level `D = p_n^{1/2 + δ}`.

5. **`A2_05` (proved).** For every fixed $0<c<e^{-\gamma}/4000$, the eligible positive Richert support has cardinality greater than $cH/\log X$ in every sufficiently large square-root window, including each prime-start window. In a hypothetical prime-free window, every counted integer would have to be a semiprime $qr$ with $q\le r$ and $q>X^{8307/54800}$. With $y=X^{117/274}$, this last cutoff follows on paper from $r>\sqrt X>y$ and the positive-weight condition $q>y^{1-645/1000}$. [Lean statements](../Andrica/UnconditionalP2AndricaWindow.lean)

**B1_29 decision.** Signed changes can preserve the divisor balances and the B1_28 bounds on rough pairs. For squarefree indices through $p^{0.4}$, the corresponding two-divisor transfer can move less than $0.971H$ once the receiving rows also obey their pooled upper sieve. This controls a model on ordinary prime starts. Its extension to genuine prime-deficient starts remains open. Switch to the unconditional exception-count milestone. A1_02 proves the discrete length reduction underlying Järviniemi's Proposition 2.2 in Lean. A1_03 verifies both integral comparisons and the resulting bounded-coefficient length recurrence. A1_04 verifies (15) using the true divisor multiplicities and a sparse mean-value bound. A1_05 completes the sparse mean square used in Järviniemi’s Proposition 2.2, with arbitrary coefficient scale. The phase-alignment example rules out deriving Proposition 2.1's saving from sizes and positivity alone. A1_06 tests the paired kernel and keeps the endpoint transfer separate from the arithmetic estimate. The direct cofactor and CRT routes still require a same-start correlation or a height-controlled construction. [Proof](scratch/a1_05_two_lengths.md) · [Next input and test](scratch/a1_06_interval_transfer.md) · [Integral bounds and next dependency](scratch/a1_03_product_energy.md) [Counting lemma and first gate](scratch/a1_02_sparse_pairs.md) Reopen the cofactor model for a construction involving larger receiving indices or additional divisor classes. The counterexample track needs an eligible small CRT representative or certified composite survivors. [Signed transfer and obstruction](scratch/b1_29_signed_model.md) · [Height test](scratch/b3_01_cover_height.md) · [Standing goal](ANDRICA_RESEARCH_GOAL.md)

### Track B — Direct worst-gap proof search toward `AndricaConjecture` (Primary Research Track, Scratch-First)
Strict **Anti-Churn Rule**: **zero new OSC / "Endgame Gateway" Lean files** unless the unresolved worst-gap analytic estimate first survives both Gate −1 and Gate 0 in `research/scratch/` and carries a concrete, non-circular proof mechanism.
1. **`B2_01` (Immediate)**: Quantitative Gate −1 / Gate 0 audit (`research/scratch/wave43_t191_twist_audit.py`) resolving `T191`'s `c_d ≤ 0` twist family against Parseval, Landau–Gonek, and the `B₁ p^{3/4} log p` threshold. Close `T191` cleanly if confirmed non-viable.
2. **`B1` (Unconditional & Conditional Worst-Gap Type-II / 4-Point / Harman Frontier)**:
   - Our KKT Harman LP (`Pruned #28`) showed that evaluating Type-II on even a tiny sub-band `[14/30, 15/30]` alongside existing `T180` (`17/30`) + `T102` (`2/3`) breaks `1 + λ` and yields `+0.2776 H / log p` primes in *every* window.
   - Explore concrete worst-gap analytic mechanisms in `research/scratch/` that unpack the multiplicative/prime structure of both variables `(u, v)`: `T165.2` `(4/3, 4)` fourth-moment correlations, Kloosterman / `GL(2)` spectral dispersion, Baker–Harman–Pintz / Guth–Maynard / Runbo Li short-interval bounds (`0.525 / 0.52 → 0.50`), and whether RH/GRH combines with Harman's sieve to beat `√p log p`!
3. **`B2` (Worst-Gap Spectral / Discrete-Support Beyond `22/25 √p log p`) & `B3` (Height-Coupled Local)**:
   - Test only worst-gap mechanisms that escape `B6` (e.g., unrestricted-sign mollified explicit-formula bounds or discrete integer-quantization constraints on `Λ`) or `J_CRT` (explicitly using `p_n < (s+1)²`).

### Track E (External Reuse Bridges — Lightweight, License-Clean)
- Provide clean, minimal adapter theorems in `Andrica` (e.g., bridging any `∀ x ≥ 5, ∃ p, p.Prime ∧ x < p ∧ p ≤ x + (22/25) √x log x` into `Andrica.CramerGapBridge (22/25) 2` and `∀ n, andricaDiff n ≤ max 1 ((11/25) log p_n)`) without vendoring GPL-3.0 code into canonical `Andrica/`.
- Keep `A1` foundational infrastructure (`A1_01` Montgomery–Vaughan Dirichlet-polynomial MVT from Apache-2.0 `Andrica.Vendor.HilbertReal`/`HilbertCsc`) only where it directly serves worst-gap harmonic analysis (`B1` / Harman / large values) or genuine RH-free unconditional bounds.

## 3. Evidence, verification and promotion gates

1. **Gate −1**: State exact implication `H → E`; test against `1 + λ`, `B6`/`L_pos`, `J_CRT`, Parseval/Gonek, and zero-free-region models.
2. **Gate 0**: Test the unresolved worst-gap estimate itself across `[10³, 10⁷]` and maximal-gap primes `7, 23, 113, 1327, 31397, 370261, 492113, 1357201, 2010733`. Report exact predicate, range, filters, case count, failures, and tolerances.
3. **Gate 1 (Mechanical Verification)**: Coordinator independently runs `lake env lean <task_file>` and `#print axioms` on every target theorem, verifies locked signatures, promotes to canonical `Andrica/`, locks hashes in `research/statements.lock`, runs `scripts/check.sh`, and commits.
