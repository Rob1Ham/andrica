import Andrica.Equivalences
import Andrica.Verified
import Andrica.GRHLean
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.NumberTheory.LSeries.WeakPNT
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Data.Nat.Log
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Track F — Post-`grh-lean` (`RiemannHypothesis` & `DirichletGRH`) Consequences for Andrica

Incorporates the mathematical consequences of `RiemannHypothesis` and `DirichletGRH`
(`Mathlib.NumberTheory.LSeries.RiemannZeta` / `DirichletContinuation`, formalized in
`lsernau/grh-lean`, Nov 25, 2026):
1. `DirichletGRH`, `DirichletGRHHalfPlane`, `dirichletGRHHalfPlane_of_dirichletGRH`,
   `riemannZeta_ne_zero_of_half_lt_re`, and `riemannHypothesis_of_dirichletGRH` (`T14`):
   Connects the exact `lsernau/grh-lean` Dirichlet $L$-function critical-strip and half-plane
   zero-free formulations to Mathlib's `RiemannHypothesis` via `LFunction_ne_zero_of_one_le_re`,
   `LFunction_modOne_eq`, and the functional equation `riemannZeta_one_sub`.
2. `andricaDiff_lt_of_rh_cramer_gap` & `andricaDiff_lt_log_of_riemannHypothesis` (`T13a`–`T13b`):
   Cancels `√p_n` against `andricaDiff_lt_primeGap_div_two_sqrt`, collapsing the upper bound on
   `√p_{n+1} - √p_n` from polynomial `O(p_n^{0.025})` down to logarithmic `(c / 2) * log p_n`.
3. `SchoenfeldThetaBridge`, `andricaDiff_le_quarter_log_sq_of_schoenfeld_ge_100k`, and
   `andricaDiff_le_max_one_quarter_log_sq_of_rh` (`T15`):
   Hybridizes Schoenfeld's (1976) explicit RH bound `|θ x - x| ≤ (1 / (8π)) √x (log x)^2` (`x ≥ 599`)
   with `Chebyshev.exists_prime_of_theta_lt` and our kernel-verified `100,000` sparse prime ladder
   to establish an explicit **all-`n` (`∀ n : ℕ`, zero unverified cutoff)** logarithmic bound on
   `andricaDiff n`.
4. `four_mul_le_primeGap_sq_of_not_andricaAt`, `card_not_andricaAt_le_of_second_moment`,
   `card_not_andricaAt_le_quarter_mul_log_cube` (`T13c`–`T13d`), together with
   `card_not_andricaAt_range_eq_zero_of_le_100000` and `card_not_andricaAt_range_le_log_pow_four`
   (`T16`):
   Combines our `100,000` sparse prime ladder with dyadic shell summation of Selberg's 1943 RH
   second-moment bound to upgrade Track C's global exception count (`≤ √p_N` on `Finset.range N`)
   all the way down to **polylogarithmic `(C / (4 * log 2)) * (log (2 * p_N))^4` for every `N : ℕ`**
   (and literally `0` below `100,000`).
-/

namespace Andrica

/-- Analytic bridge predicate: `RiemannHypothesis` implies Cramér/CMS prime-gap bound with constant `c`
above `N₀` (`c = 22 / 25` by Carneiro–Milinovich–Soundararajan 2019). -/
def CramerGapBridge (c : ℝ) (N₀ : ℕ) : Prop :=
  RiemannHypothesis → ∀ n : ℕ, N₀ ≤ n →
    (primeGap n : ℝ) ≤ c * Real.sqrt (nthPrime n : ℝ) * Real.log (nthPrime n : ℝ)

/-- **T13a (Track F — RH Logarithmic Root-Gap Collapse)**: Whenever `primeGap n ≤ c * √p_n * log p_n`,
the `√p_n` factor cancels against `andricaDiff_lt_primeGap_div_two_sqrt`, yielding
`√p_{n+1} - √p_n < (c / 2) * log p_n`. -/
theorem andricaDiff_lt_of_rh_cramer_gap {c : ℝ} {n : ℕ}
    (hgap : (primeGap n : ℝ) ≤ c * Real.sqrt (nthPrime n : ℝ) * Real.log (nthPrime n : ℝ)) :
    andricaDiff n < (c / 2) * Real.log (nthPrime n : ℝ) := by
  have hp : (0 : ℝ) < (nthPrime n : ℝ) := by
    exact_mod_cast lt_of_lt_of_le Nat.zero_lt_two (two_le_nthPrime n)
  have hsqrt_pos : 0 < Real.sqrt (nthPrime n : ℝ) := Real.sqrt_pos.mpr hp
  have hden_nonneg : 0 ≤ 2 * Real.sqrt (nthPrime n : ℝ) := by positivity
  have hdiv : (primeGap n : ℝ) / (2 * Real.sqrt (nthPrime n : ℝ)) ≤
      (c * Real.sqrt (nthPrime n : ℝ) * Real.log (nthPrime n : ℝ)) /
        (2 * Real.sqrt (nthPrime n : ℝ)) :=
    div_le_div_of_nonneg_right hgap hden_nonneg
  have hsimp :
      (c * Real.sqrt (nthPrime n : ℝ) * Real.log (nthPrime n : ℝ)) /
          (2 * Real.sqrt (nthPrime n : ℝ)) =
        (c / 2) * Real.log (nthPrime n : ℝ) := by
    have hne : Real.sqrt (nthPrime n : ℝ) ≠ 0 := hsqrt_pos.ne'
    field_simp [hne]
  rw [hsimp] at hdiv
  exact lt_of_lt_of_le (andricaDiff_lt_primeGap_div_two_sqrt n) hdiv

/-- **T13b (Track F)**: Composing `RiemannHypothesis` (proved in `lsernau/grh-lean`) with
`CramerGapBridge` yields logarithmic growth `andricaDiff n < (c / 2) * log p_n` for all `n ≥ N₀`. -/
theorem andricaDiff_lt_log_of_riemannHypothesis {c : ℝ} {N₀ : ℕ}
    (hRH : RiemannHypothesis) (hbridge : CramerGapBridge c N₀) {n : ℕ} (hn : N₀ ≤ n) :
    andricaDiff n < (c / 2) * Real.log (nthPrime n : ℝ) :=
  andricaDiff_lt_of_rh_cramer_gap (hbridge hRH n hn)

/-- Lower bound on `primeGap k ^ 2` at any hypothetical Andrica counterexample:
if `¬ AndricaAt k` and `X ≤ nthPrime k` (`0 ≤ X`), then `4 * X ≤ (primeGap k : ℝ) ^ 2`. -/
theorem four_mul_le_primeGap_sq_of_not_andricaAt {k : ℕ} {X : ℝ}
    (hX0 : 0 ≤ X) (hXk : X ≤ (nthPrime k : ℝ)) (hnot : ¬ AndricaAt k) :
    4 * X ≤ (primeGap k : ℝ) ^ 2 := by
  have hge : 1 ≤ andricaDiff k := by
    unfold AndricaAt at hnot
    exact not_lt.mp hnot
  have hlt : 1 < (primeGap k : ℝ) / (2 * Real.sqrt (nthPrime k : ℝ)) :=
    lt_of_le_of_lt hge (andricaDiff_lt_primeGap_div_two_sqrt k)
  have hp : (0 : ℝ) < (nthPrime k : ℝ) := by
    exact_mod_cast lt_of_lt_of_le Nat.zero_lt_two (two_le_nthPrime k)
  have hden_pos : 0 < 2 * Real.sqrt (nthPrime k : ℝ) := by positivity
  have h2sqrt : 2 * Real.sqrt (nthPrime k : ℝ) < (primeGap k : ℝ) := by
    simpa using (lt_div_iff₀ hden_pos).mp hlt
  have hXsqrt : 2 * Real.sqrt X ≤ (primeGap k : ℝ) := by
    have hle : Real.sqrt X ≤ Real.sqrt (nthPrime k : ℝ) := Real.sqrt_le_sqrt hXk
    linarith
  have hsqrtX_nonneg : 0 ≤ Real.sqrt X := Real.sqrt_nonneg X
  nlinarith [Real.sq_sqrt hX0]

open Classical in
/-- **T13c (Track F — Second-Moment Counterexample Sparsity)**: On any finite index set `s` with
`∀ k ∈ s, X ≤ nthPrime k` (`0 < X`) and second-moment bound `∑ k ∈ s, (primeGap k : ℝ)^2 ≤ M`,
at most `M / (4 * X)` indices in `s` can violate `AndricaAt`. -/
theorem card_not_andricaAt_le_of_second_moment (s : Finset ℕ) {X M : ℝ}
    (hX : 0 < X) (hsX : ∀ k ∈ s, X ≤ (nthPrime k : ℝ))
    (hmom : (∑ k ∈ s, (primeGap k : ℝ) ^ 2) ≤ M) :
    ((Finset.filter (fun k ↦ ¬ AndricaAt k) s).card : ℝ) ≤ M / (4 * X) := by
  set t := Finset.filter (fun k ↦ ¬ AndricaAt k) s
  have h1 : (t.card : ℝ) * (4 * X) ≤ ∑ k ∈ t, (primeGap k : ℝ) ^ 2 := by
    simpa [nsmul_eq_mul] using
      Finset.card_nsmul_le_sum t (fun k ↦ (primeGap k : ℝ) ^ 2) (4 * X)
        (fun k hk ↦
          four_mul_le_primeGap_sq_of_not_andricaAt hX.le
            (hsX k (Finset.mem_filter.mp hk).1)
            (Finset.mem_filter.mp hk).2)
  have h2 : ∑ k ∈ t, (primeGap k : ℝ) ^ 2 ≤ ∑ k ∈ s, (primeGap k : ℝ) ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ ↦ sq_nonneg _)
  exact (le_div_iff₀ (by positivity)).mpr (h1.trans (h2.trans hmom))

open Classical in
/-- **T13d (Track F — Selberg Polylogarithmic Dyadic Exception Bound)**: Under Selberg's 1943 RH
second-moment bound `∑_{k ∈ s} g_k^2 ≤ C * X * (log (2X))^3` on `X ≤ nthPrime k`, `X` cancels
completely to yield `# {k ∈ s | ¬ AndricaAt k} ≤ (C / 4) * (log (2X))^3`. -/
theorem card_not_andricaAt_le_quarter_mul_log_cube (s : Finset ℕ) {X C : ℝ}
    (hX : 0 < X) (hsX : ∀ k ∈ s, X ≤ (nthPrime k : ℝ))
    (hmom : (∑ k ∈ s, (primeGap k : ℝ) ^ 2) ≤ C * X * (Real.log (2 * X)) ^ 3) :
    ((Finset.filter (fun k ↦ ¬ AndricaAt k) s).card : ℝ) ≤
      (C / 4) * (Real.log (2 * X)) ^ 3 := by
  refine (card_not_andricaAt_le_of_second_moment s hX hsX hmom).trans_eq ?_
  have hXne : X ≠ 0 := hX.ne'
  field_simp [hXne]

/-! ### Wave 4 (`T14`–`T16`) — `lsernau/grh-lean` Dirichlet GRH, Schoenfeld All-`n` & Global `O(log⁴ p_N)` -/

/-- **Generalized Riemann Hypothesis for Dirichlet L-functions** (critical-strip form, matching
`LFunction_eq_zero_re` in `lsernau/grh-lean`, Nov 2026). -/
def DirichletGRH : Prop :=
  ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
    0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2

/-- **Generalized Riemann Hypothesis for Dirichlet L-functions** (half-plane non-vanishing form,
matching `LFunction_ne_zero_of_half_lt_re` in `lsernau/grh-lean`, Nov 2026). -/
def DirichletGRHHalfPlane : Prop :=
  ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
    1 / 2 < s.re → (χ ≠ 1 ∨ s ≠ 1) → DirichletCharacter.LFunction χ s ≠ 0

/-- **T14a (Track F)**: Critical-strip `DirichletGRH` combined with Hadamard–de la Vallée Poussin
non-vanishing on `Re s ≥ 1` implies half-plane non-vanishing `DirichletGRHHalfPlane`. -/
theorem dirichletGRHHalfPlane_of_dirichletGRH (hGRH : DirichletGRH) :
    DirichletGRHHalfPlane := by
  intro N _ χ s hs hχs
  by_cases h1 : 1 ≤ s.re
  · exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ hχs h1
  · intro hz
    have hlt : s.re < 1 := lt_of_not_ge h1
    have hpos : 0 < s.re := by linarith
    have heq := hGRH N χ s hpos hlt hz
    linarith

/-- **T14b (Track F)**: Under `RiemannHypothesis`, `riemannZeta s ≠ 0` on `1 / 2 < s.re` (`s ≠ 1`). -/
theorem riemannZeta_ne_zero_of_half_lt_re (hRH : RiemannHypothesis) {s : ℂ}
    (hs : 1 / 2 < s.re) (hs1 : s ≠ 1) : riemannZeta s ≠ 0 := by
  intro hz
  have htriv : ¬∃ n : ℕ, s = -2 * (n + 1) := by
    rintro ⟨n, rfl⟩
    have hre : (-2 * ((n : ℂ) + 1)).re = -2 * ((n : ℝ) + 1) := by simp
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have heq := hRH s hz htriv hs1
  linarith

/-- **T14c (Track F)**: `DirichletGRH` implies Mathlib's `RiemannHypothesis`. -/
theorem riemannHypothesis_of_dirichletGRH (hGRH : DirichletGRH) :
    RiemannHypothesis := by
  intro s hz htriv hs1
  by_cases h1 : 1 ≤ s.re
  · exact absurd hz (_root_.riemannZeta_ne_zero_of_one_le_re h1)
  · have hlt : s.re < 1 := lt_of_not_ge h1
    by_cases hpos : 0 < s.re
    · exact hGRH 1 (1 : DirichletCharacter ℂ 1) s hpos hlt (by simpa using hz)
    · exfalso
      have hsle : s.re ≤ 0 := le_of_not_gt hpos
      have hs0 : s ≠ 0 := by
        rintro rfl
        rw [riemannZeta_zero] at hz
        norm_num at hz
      let t : ℂ := 1 - s
      have htre : 1 ≤ t.re := by
        simp only [t, Complex.sub_re, Complex.one_re]
        linarith
      have htpos : 0 < t.re := by linarith
      have ht_nat : ∀ n : ℕ, t ≠ -n := by
        intro n hn
        have hre := congr_arg Complex.re hn
        simp only [t, Complex.sub_re, Complex.one_re, Complex.neg_re, Complex.natCast_re] at hre
        have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        linarith
      have ht1 : t ≠ 1 := by
        intro h
        apply hs0
        have : s = 1 - t := by simp [t]
        rw [h, sub_self] at this
        exact this
      have hfe := riemannZeta_one_sub ht_nat ht1
      have h1t : 1 - t = s := by simp [t]
      rw [h1t, hz] at hfe
      have h2pi : (2 * (Real.pi : ℂ)) ^ (-t) ≠ 0 := by
        intro h
        have hbase : (2 * (Real.pi : ℂ)) = 0 := ((Complex.cpow_eq_zero_iff _ _).mp h).1
        have hpi0 : (Real.pi : ℂ) = 0 := by
          have : (2 : ℂ) ≠ 0 := by norm_num
          exact (mul_eq_zero.mp hbase).resolve_left this
        exact Real.pi_ne_zero (Complex.ofReal_eq_zero.mp hpi0)
      have hgamma : Complex.Gamma t ≠ 0 := Complex.Gamma_ne_zero_of_re_pos htpos
      have hzeta : riemannZeta t ≠ 0 := _root_.riemannZeta_ne_zero_of_one_le_re htre
      have hcos : Complex.cos ((Real.pi : ℂ) * t / 2) = 0 := by
        have hprod := hfe.symm
        simp only [mul_eq_zero] at hprod
        rcases hprod with (((h | h) | h) | h) | h
        · exfalso; norm_num at h
        · exact absurd h h2pi
        · exact absurd h hgamma
        · exact h
        · exact absurd h hzeta
      obtain ⟨k, hk⟩ := Complex.cos_eq_zero_iff.mp hcos
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      have ht_eq : t = 2 * (k : ℂ) + 1 := by
        have hk2 : (Real.pi : ℂ) * t = (2 * (k : ℂ) + 1) * (Real.pi : ℂ) := by
          linear_combination 2 * hk
        rw [mul_comm (2 * (k : ℂ) + 1) (Real.pi : ℂ)] at hk2
        exact mul_left_cancel₀ hpi hk2
      have hs_k : s = -2 * (k : ℂ) := by
        have h1s : s = 1 - t := by simp [t]
        rw [h1s, ht_eq]
        ring
      have hk_pos : 1 ≤ k := by
        have hre : s.re = -2 * (k : ℝ) := by
          rw [hs_k]
          simp
        have hk_nonneg : (0 : ℝ) ≤ (k : ℝ) := by linarith
        have hk_ne : k ≠ 0 := by
          rintro rfl
          apply hs0
          simpa using hs_k
        have hk_gt0 : 0 < k := lt_of_le_of_ne (by exact_mod_cast hk_nonneg) (Ne.symm hk_ne)
        omega
      have hn_cast : ((k - 1).toNat : ℂ) + 1 = (k : ℂ) := by
        have hk_int : ((k - 1).toNat : ℤ) + 1 = k := by omega
        exact_mod_cast hk_int
      refine htriv ⟨(k - 1).toNat, ?_⟩
      rw [hn_cast]
      exact hs_k

/-- **Schoenfeld's (1976) Explicit RH Chebyshev Bound**: Under `RiemannHypothesis`,
for all `x ≥ 599`, `|θ(x) - x| ≤ (1 / (8 * π)) * √x * (log x)^2`. -/
def SchoenfeldThetaBridge : Prop :=
  RiemannHypothesis → ∀ x : ℝ, 599 ≤ x →
    |Chebyshev.theta x - x| ≤ (1 / (8 * Real.pi)) * Real.sqrt x * (Real.log x) ^ 2

/-- **T15a (Track F)**: Above `nthPrime n ≥ 100,000`, Schoenfeld's explicit RH Chebyshev `θ` bound
implies `andricaDiff n ≤ (1 / 4) * (log p_n)^2`. -/
theorem andricaDiff_le_quarter_log_sq_of_schoenfeld_ge_100k
    (herr : ∀ x : ℝ, 599 ≤ x →
      |Chebyshev.theta x - x| ≤ (1 / (8 * Real.pi)) * Real.sqrt x * (Real.log x) ^ 2)
    {n : ℕ} (hn : 100000 ≤ nthPrime n) :
    andricaDiff n ≤ (1 / 4) * (Real.log (nthPrime n : ℝ)) ^ 2 := by
  set p : ℝ := (nthPrime n : ℝ)
  have hp_ge : (100000 : ℝ) ≤ p := by dsimp [p]; exact_mod_cast hn
  have hp_pos : 0 < p := by linarith
  have hp_599 : 599 ≤ p := by linarith
  set L : ℝ := (1 / 4) * (Real.log p) ^ 2
  set y : ℝ := (Real.sqrt p + L) ^ 2
  set q4 : ℝ := Real.sqrt (Real.sqrt p)
  have hq4_pos : 0 < q4 := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hp_pos)
  have hq4_sq : q4 ^ 2 = Real.sqrt p := Real.sq_sqrt (Real.sqrt_nonneg p)
  have hq4_pow4 : q4 ^ 4 = p := by
    calc
      q4 ^ 4 = (q4 ^ 2) ^ 2 := by ring
      _ = (Real.sqrt p) ^ 2 := by rw [hq4_sq]
      _ = p := Real.sq_sqrt hp_pos.le
  have hlog_p_eq : Real.log p = 4 * Real.log q4 := by
    rw [← hq4_pow4, Real.log_pow]
    norm_num
  have hlog_q4_lt : Real.log q4 < q4 :=
    (Real.log_le_sub_one_of_pos hq4_pos).trans_lt (by linarith)
  have hlog_p_pos : 0 < Real.log p := Real.log_pos (by linarith)
  have hlog_p_lt : Real.log p < 4 * q4 := by linarith
  have hlog_p_sq_lt : (Real.log p) ^ 2 < 16 * Real.sqrt p := by
    calc
      (Real.log p) ^ 2 < (4 * q4) ^ 2 := by nlinarith
      _ = 16 * q4 ^ 2 := by ring
      _ = 16 * Real.sqrt p := by rw [hq4_sq]
  have hL_pos : 0 < L := mul_pos (by norm_num) (sq_pos_of_pos hlog_p_pos)
  have hL_lt : L < 4 * Real.sqrt p := by
    dsimp [L]
    linarith
  have hsqrt_p_gt : 316 < Real.sqrt p :=
    (Real.lt_sqrt (by norm_num)).mpr (by linarith)
  have hsqrt_y : Real.sqrt y = Real.sqrt p + L :=
    Real.sqrt_sq (by linarith [Real.sqrt_nonneg p, hL_pos])
  have hsqrt_y_lt_p : Real.sqrt y < p := by
    have h1 : Real.sqrt y < 5 * Real.sqrt p := by linarith
    have h2 : 5 * Real.sqrt p < Real.sqrt p * Real.sqrt p := by nlinarith
    rw [Real.mul_self_sqrt hp_pos.le] at h2
    linarith
  have hy_lt_psq : y < p ^ 2 := by
    have hsq : (Real.sqrt y) ^ 2 = y := Real.sq_sqrt (by positivity)
    nlinarith [Real.sqrt_nonneg y]
  have hp_lt_y : p < y := by
    have hsq : (Real.sqrt p) ^ 2 = p := Real.sq_sqrt hp_pos.le
    nlinarith [Real.sqrt_pos.mpr hp_pos]
  have hy_599 : 599 ≤ y := by linarith
  have hlog_y_pos : 0 < Real.log y := Real.log_pos (by linarith)
  have hlog_y_lt : Real.log y < 2 * Real.log p := by
    calc
      Real.log y < Real.log (p ^ 2) := Real.log_lt_log (by linarith) hy_lt_psq
      _ = 2 * Real.log p := by rw [Real.log_pow]; norm_num
  have hlog_y_sq_lt : (Real.log y) ^ 2 < 4 * (Real.log p) ^ 2 := by
    nlinarith
  have hpi : 1 / (8 * Real.pi) < 1 / 24 :=
    one_div_lt_one_div_of_lt (by norm_num) (by linarith [Real.pi_gt_three])
  have herr_p : Chebyshev.theta p - p ≤ (1 / (8 * Real.pi)) * Real.sqrt p * (Real.log p) ^ 2 :=
    (abs_le.mp (herr p hp_599)).2
  have herr_y : -((1 / (8 * Real.pi)) * Real.sqrt y * (Real.log y) ^ 2) ≤ Chebyshev.theta y - y :=
    (abs_le.mp (herr y hy_599)).1
  have hEp : (1 / (8 * Real.pi)) * Real.sqrt p * (Real.log p) ^ 2 <
      (1 / 24) * Real.sqrt p * (Real.log p) ^ 2 := by
    have hpos : 0 < Real.sqrt p * (Real.log p) ^ 2 :=
      mul_pos (Real.sqrt_pos.mpr hp_pos) (sq_pos_of_pos hlog_p_pos)
    nlinarith
  have hEy : (1 / (8 * Real.pi)) * Real.sqrt y * (Real.log y) ^ 2 <
      (4 / 24) * Real.sqrt p * (Real.log p) ^ 2 + (1 / 24) * (Real.log p) ^ 4 := by
    have h1 : (1 / (8 * Real.pi)) * Real.sqrt y * (Real.log y) ^ 2 <
        (1 / 24) * Real.sqrt y * (Real.log y) ^ 2 := by
      have hpos : 0 < Real.sqrt y * (Real.log y) ^ 2 :=
        mul_pos (by linarith [Real.sqrt_pos.mpr hp_pos, hL_pos]) (sq_pos_of_pos hlog_y_pos)
      nlinarith
    have h2 : (1 / 24) * Real.sqrt y * (Real.log y) ^ 2 <
        (1 / 24) * Real.sqrt y * (4 * (Real.log p) ^ 2) := by
      have hpos : 0 < Real.sqrt y := by linarith [Real.sqrt_pos.mpr hp_pos, hL_pos]
      nlinarith
    have h3 : (1 / 24) * Real.sqrt y * (4 * (Real.log p) ^ 2) =
        (4 / 24) * Real.sqrt p * (Real.log p) ^ 2 + (1 / 24) * (Real.log p) ^ 4 := by
      rw [hsqrt_y]
      dsimp [L]
      ring
    linarith
  have hy_sub_p : y - p = (1 / 2) * Real.sqrt p * (Real.log p) ^ 2 + (1 / 16) * (Real.log p) ^ 4 := by
    dsimp [y, L]
    have hsq : (Real.sqrt p) ^ 2 = p := Real.sq_sqrt hp_pos.le
    calc
      (Real.sqrt p + (1 / 4) * (Real.log p) ^ 2) ^ 2 - p
        = (Real.sqrt p) ^ 2 + (1 / 2) * Real.sqrt p * (Real.log p) ^ 2 +
            (1 / 16) * (Real.log p) ^ 4 - p := by ring
      _ = (1 / 2) * Real.sqrt p * (Real.log p) ^ 2 + (1 / 16) * (Real.log p) ^ 4 := by
            rw [hsq]; ring
  have htheta : Chebyshev.theta p < Chebyshev.theta y := by
    have hpos1 : 0 < Real.sqrt p * (Real.log p) ^ 2 :=
      mul_pos (Real.sqrt_pos.mpr hp_pos) (sq_pos_of_pos hlog_p_pos)
    have hpos2 : 0 < (Real.log p) ^ 4 := pow_pos hlog_p_pos 4
    linarith
  obtain ⟨q, hq_prime, hq_mem⟩ := Chebyshev.exists_prime_of_theta_lt htheta
  have hq_gt : nthPrime n < q := Nat.cast_lt.mp hq_mem.1
  have hsucc_le : nthPrime (n + 1) ≤ q :=
    (Nat.nth_add_one_le_iff Nat.infinite_setOfPred_prime hq_prime).mpr hq_gt
  have hsucc_le_y : (nthPrime (n + 1) : ℝ) ≤ y :=
    (Nat.cast_le.mpr hsucc_le).trans hq_mem.2
  have hsqrt_le : Real.sqrt (nthPrime (n + 1) : ℝ) ≤ Real.sqrt p + L := by
    simpa [hsqrt_y] using Real.sqrt_le_sqrt hsucc_le_y
  unfold andricaDiff
  linarith

/-- **T15b (Track F)**: Combining `RiemannHypothesis` + `SchoenfeldThetaBridge` with our
kernel-verified `100,000` sparse prime ladder yields an explicit all-`n` (`∀ n : ℕ`, zero cutoff)
upper bound `andricaDiff n ≤ max 1 ((1 / 4) * (log p_n)^2)`. -/
theorem andricaDiff_le_max_one_quarter_log_sq_of_rh
    (hRH : RiemannHypothesis) (hSch : SchoenfeldThetaBridge) (n : ℕ) :
    andricaDiff n ≤ max 1 ((1 / 4) * (Real.log (nthPrime n : ℝ)) ^ 2) := by
  rcases lt_or_ge (nthPrime n) 100000 with hlt | hge
  · exact (andricaAt_of_nthPrime_lt_100000 hlt).le.trans (le_max_left _ _)
  · exact (andricaDiff_le_quarter_log_sq_of_schoenfeld_ge_100k (hSch hRH) hge).trans
      (le_max_right _ _)

/-- **Selberg's (1943) RH Dyadic Second-Moment Bound**: Under `RiemannHypothesis`, on every
dyadic prime shell `[X, 2X)` (`X ≥ 100,000`), `∑ g_k^2 ≤ C * X * (log (2X))^3`. -/
def SelbergSecondMomentBridge (C : ℝ) : Prop :=
  RiemannHypothesis → ∀ (N : ℕ) (X : ℝ), 100000 ≤ X →
    (∑ k ∈ Finset.filter (fun k ↦ X ≤ (nthPrime k : ℝ) ∧ (nthPrime k : ℝ) < 2 * X)
        (Finset.range N),
      (primeGap k : ℝ) ^ 2) ≤ C * X * (Real.log (2 * X)) ^ 3

open Classical in
/-- **T16a (Track F)**: Below `nthPrime N ≤ 100,000`, zero indices in `Finset.range N` violate
`AndricaAt`. -/
theorem card_not_andricaAt_range_eq_zero_of_le_100000 {N : ℕ}
    (hN : nthPrime N ≤ 100000) :
    (Finset.filter (fun k ↦ ¬ AndricaAt k) (Finset.range N)).card = 0 := by
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro k hk hnot
  have hkN : k < N := Finset.mem_range.mp hk
  have hlt : nthPrime k < nthPrime N :=
    (Nat.nth_lt_nth Nat.infinite_setOfPred_prime).mpr hkN
  exact hnot (andricaAt_of_nthPrime_lt_100000 (lt_of_lt_of_le hlt hN))

open Classical in
/-- **T16b (Track F)**: Global all-`N` (`Finset.range N`) polylogarithmic exception bound
`# {k < N | ¬ AndricaAt k} ≤ (C / (4 * log 2)) * (log (2 * p_N))^4`. -/
theorem card_not_andricaAt_range_le_log_pow_four
    (hRH : RiemannHypothesis) {C : ℝ} (hC : 0 ≤ C)
    (hSel : SelbergSecondMomentBridge C) (N : ℕ) :
    ((Finset.filter (fun k ↦ ¬ AndricaAt k) (Finset.range N)).card : ℝ) ≤
      (C / (4 * Real.log 2)) * (Real.log (2 * (nthPrime N : ℝ))) ^ 4 := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2N_pos : 0 < Real.log (2 * (nthPrime N : ℝ)) := by
    refine Real.log_pos ?_
    have h2 : (2 : ℝ) ≤ (nthPrime N : ℝ) := by exact_mod_cast two_le_nthPrime N
    linarith
  rcases le_or_gt (nthPrime N) 100000 with hle | hgt
  · rw [card_not_andricaAt_range_eq_zero_of_le_100000 hle, Nat.cast_zero]
    positivity
  · set L : ℕ := Nat.log 2 (nthPrime N / 100000)
    let shell : ℕ → Finset ℕ := fun j ↦
      Finset.filter
        (fun k ↦
          ((100000 * 2 ^ j : ℕ) : ℝ) ≤ (nthPrime k : ℝ) ∧
            (nthPrime k : ℝ) < 2 * ((100000 * 2 ^ j : ℕ) : ℝ))
        (Finset.range N)
    have hqN_ne : nthPrime N / 100000 ≠ 0 := (Nat.div_pos hgt.le (by norm_num)).ne'
    have hsub :
        Finset.filter (fun k ↦ ¬ AndricaAt k) (Finset.range N) ⊆
          (Finset.range (L + 1)).biUnion
            (fun j ↦ Finset.filter (fun k ↦ ¬ AndricaAt k) (shell j)) := by
      intro k hk
      rw [Finset.mem_filter, Finset.mem_range] at hk
      rcases hk with ⟨hkN, hnot⟩
      have hk_ge : 100000 ≤ nthPrime k := by
        by_contra hlt
        exact hnot (andricaAt_of_nthPrime_lt_100000 (not_le.mp hlt))
      have hk_lt_N : nthPrime k < nthPrime N :=
        (Nat.nth_lt_nth Nat.infinite_setOfPred_prime).mpr hkN
      set qk : ℕ := nthPrime k / 100000
      have hqk_ne : qk ≠ 0 := (Nat.div_pos hk_ge (by norm_num)).ne'
      set j : ℕ := Nat.log 2 qk
      have hj_le_L : j ≤ L :=
        Nat.le_log_of_pow_le (by norm_num)
          ((Nat.pow_log_le_self 2 hqk_ne).trans (Nat.div_le_div_right hk_lt_N.le))
      have hpow_le_qk : 2 ^ j ≤ qk := Nat.pow_log_le_self 2 hqk_ne
      have hqk_lt_pow : qk < 2 ^ (j + 1) :=
        (Nat.log_lt_iff_lt_pow (by norm_num) hqk_ne).mp (Nat.lt_succ_self j)
      have hlow_nat : 100000 * 2 ^ j ≤ nthPrime k :=
        (Nat.mul_le_mul_left 100000 hpow_le_qk).trans (Nat.mul_div_le (nthPrime k) 100000)
      have hhigh_nat : nthPrime k < 2 * (100000 * 2 ^ j) := by
        have hrem : nthPrime k < 100000 * (qk + 1) := by
          have hdiv := Nat.div_add_mod (nthPrime k) 100000
          have hmod := Nat.mod_lt (nthPrime k) (by norm_num : 0 < 100000)
          change 100000 * qk + nthPrime k % 100000 = nthPrime k at hdiv
          linarith
        have hmul : 100000 * (qk + 1) ≤ 100000 * (2 ^ (j + 1)) :=
          Nat.mul_le_mul_left 100000 hqk_lt_pow
        have hpow : 100000 * (2 ^ (j + 1)) = 2 * (100000 * 2 ^ j) := by
          rw [pow_succ']
          ring
        linarith
      refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr (Nat.lt_succ_of_le hj_le_L), ?_⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hkN, ?_⟩, hnot⟩
      exact ⟨by exact_mod_cast hlow_nat, by exact_mod_cast hhigh_nat⟩
    have hcard_le :
        ((Finset.filter (fun k ↦ ¬ AndricaAt k) (Finset.range N)).card : ℝ) ≤
          ∑ j ∈ Finset.range (L + 1),
            ((Finset.filter (fun k ↦ ¬ AndricaAt k) (shell j)).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    have hshell_bound :
        ∀ j ∈ Finset.range (L + 1),
          ((Finset.filter (fun k ↦ ¬ AndricaAt k) (shell j)).card : ℝ) ≤
            (C / 4) * (Real.log (2 * (nthPrime N : ℝ))) ^ 3 := by
      intro j hj
      have hjL : j ≤ L := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      set X : ℝ := ((100000 * 2 ^ j : ℕ) : ℝ)
      have hX_ge_100000 : (100000 : ℝ) ≤ X := by
        have hpow_ge : 1 ≤ 2 ^ j := Nat.one_le_pow j 2 (by norm_num)
        have hnat : 100000 ≤ 100000 * 2 ^ j := Nat.le_mul_of_pos_right 100000 hpow_ge
        simpa [X] using (Nat.cast_le (α := ℝ)).mpr hnat
      have hX_pos : 0 < X := by linarith
      have hsX : ∀ k ∈ shell j, X ≤ (nthPrime k : ℝ) :=
        fun k hk ↦ (Finset.mem_filter.mp hk).2.1
      have hmom := hSel hRH N X hX_ge_100000
      have hquarter := card_not_andricaAt_le_quarter_mul_log_cube (shell j) hX_pos hsX hmom
      have hX_le_N : X ≤ (nthPrime N : ℝ) := by
        have hpow_le : 2 ^ j ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) hjL
        have hL_le : 2 ^ L ≤ nthPrime N / 100000 := Nat.pow_log_le_self 2 hqN_ne
        have hnat : 100000 * 2 ^ j ≤ nthPrime N :=
          (Nat.mul_le_mul_left 100000 (hpow_le.trans hL_le)).trans (Nat.mul_div_le (nthPrime N) 100000)
        simpa [X] using (Nat.cast_le (α := ℝ)).mpr hnat
      have hlog_nonneg : 0 ≤ Real.log (2 * X) := Real.log_nonneg (by linarith)
      have hlog_le : Real.log (2 * X) ≤ Real.log (2 * (nthPrime N : ℝ)) :=
        Real.log_le_log (by positivity) (by linarith)
      have hpow_le : (Real.log (2 * X)) ^ 3 ≤ (Real.log (2 * (nthPrime N : ℝ))) ^ 3 := by
        gcongr
      exact hquarter.trans (mul_le_mul_of_nonneg_left hpow_le (by positivity))
    have hsum_le :
        (∑ j ∈ Finset.range (L + 1),
            ((Finset.filter (fun k ↦ ¬ AndricaAt k) (shell j)).card : ℝ)) ≤
          ((L + 1 : ℕ) : ℝ) * ((C / 4) * (Real.log (2 * (nthPrime N : ℝ))) ^ 3) := by
      calc
        (∑ j ∈ Finset.range (L + 1),
            ((Finset.filter (fun k ↦ ¬ AndricaAt k) (shell j)).card : ℝ))
          ≤ ∑ _j ∈ Finset.range (L + 1),
              (C / 4) * (Real.log (2 * (nthPrime N : ℝ))) ^ 3 :=
            Finset.sum_le_sum hshell_bound
        _ = ((L + 1 : ℕ) : ℝ) * ((C / 4) * (Real.log (2 * (nthPrime N : ℝ))) ^ 3) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hL_bound :
        ((L + 1 : ℕ) : ℝ) ≤ Real.log (2 * (nthPrime N : ℝ)) / Real.log 2 := by
      have h2L : 2 ^ L ≤ nthPrime N :=
        (Nat.pow_log_le_self 2 hqN_ne).trans (Nat.div_le_self (nthPrime N) 100000)
      have h2L1_nat : 2 ^ (L + 1) ≤ 2 * nthPrime N := by
        rw [pow_succ']
        exact Nat.mul_le_mul_left 2 h2L
      have h2L1_real : (2 : ℝ) ^ (L + 1) ≤ 2 * (nthPrime N : ℝ) := by exact_mod_cast h2L1_nat
      have hlog_mul : ((L + 1 : ℕ) : ℝ) * Real.log 2 ≤ Real.log (2 * (nthPrime N : ℝ)) :=
        Real.le_log_of_pow_le (by norm_num) h2L1_real
      exact (le_div_iff₀ hlog2_pos).mpr hlog_mul
    have hcoef_nonneg : 0 ≤ (C / 4) * (Real.log (2 * (nthPrime N : ℝ))) ^ 3 := by positivity
    calc
      ((Finset.filter (fun k ↦ ¬ AndricaAt k) (Finset.range N)).card : ℝ)
        ≤ ((L + 1 : ℕ) : ℝ) * ((C / 4) * (Real.log (2 * (nthPrime N : ℝ))) ^ 3) :=
          hcard_le.trans hsum_le
      _ ≤ (Real.log (2 * (nthPrime N : ℝ)) / Real.log 2) *
            ((C / 4) * (Real.log (2 * (nthPrime N : ℝ))) ^ 3) :=
          mul_le_mul_of_nonneg_right hL_bound hcoef_nonneg
      _ = (C / (4 * Real.log 2)) * (Real.log (2 * (nthPrime N : ℝ))) ^ 4 := by ring

/-! ### Wave 5 — Direct Specializations Under Assumed-Solved GRH (`[Fact DirichletLNonvanishingRightOfHalf]`) -/

section SolvedGRH
set_option linter.concreteInstances false

/-- Under solved GRH (`[Fact DirichletLNonvanishingRightOfHalf]` from `Andrica.GRHLean`),
`CramerGapBridge` directly implies `andricaDiff n < (c / 2) * log p_n` with no manual `RiemannHypothesis` argument. -/
theorem andricaDiff_lt_log_of_grh [Fact DirichletLNonvanishingRightOfHalf]
    {c : ℝ} {N₀ : ℕ} (hbridge : CramerGapBridge c N₀) {n : ℕ} (hn : N₀ ≤ n) :
    andricaDiff n < (c / 2) * Real.log (nthPrime n : ℝ) :=
  andricaDiff_lt_log_of_riemannHypothesis riemannHypothesis hbridge hn

/-- Under solved GRH (`[Fact DirichletLNonvanishingRightOfHalf]`), `SchoenfeldThetaBridge` +
our verified sparse prime ladder directly implies `andricaDiff n ≤ max 1 ((1 / 4) * (log p_n)^2)` for all `n : ℕ`. -/
theorem andricaDiff_le_max_one_quarter_log_sq_of_grh [Fact DirichletLNonvanishingRightOfHalf]
    (hSch : SchoenfeldThetaBridge) (n : ℕ) :
    andricaDiff n ≤ max 1 ((1 / 4) * (Real.log (nthPrime n : ℝ)) ^ 2) :=
  andricaDiff_le_max_one_quarter_log_sq_of_rh riemannHypothesis hSch n

open Classical in
/-- Under solved GRH (`[Fact DirichletLNonvanishingRightOfHalf]`), `SelbergSecondMomentBridge`
directly implies global `O(log⁴ p_N)` counterexample sparsity across `Finset.range N` for every `N : ℕ`. -/
theorem card_not_andricaAt_range_le_log_pow_four_of_grh [Fact DirichletLNonvanishingRightOfHalf]
    {C : ℝ} (hC : 0 ≤ C) (hSel : SelbergSecondMomentBridge C) (N : ℕ) :
    ((Finset.filter (fun k ↦ ¬ AndricaAt k) (Finset.range N)).card : ℝ) ≤
      (C / (4 * Real.log 2)) * (Real.log (2 * (nthPrime N : ℝ))) ^ 4 :=
  card_not_andricaAt_range_le_log_pow_four riemannHypothesis hC hSel N

end SolvedGRH

end Andrica
