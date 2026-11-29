import Andrica.NearProductCounting
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Complex

/-!
# Mean squares of sparse Dirichlet products

Two triangular time weights compare an unweighted time integral with the
mass of ordered pairs of nearby frequencies. The upper bound allows complex
coefficients. For nonnegative coefficients the reverse bound controls the
count at a shorter length by its positive-coefficient mean square.
-/

namespace Andrica

private theorem integral_tent_cos (L u : ℝ) (hL : 0 < L) :
    (∫ t in (0 : ℝ)..L, 2 * (1 - t / L) * Real.cos (t * u)) =
      L * Real.sinc (L * u / 2) ^ 2 := by
  by_cases hu : u = 0
  · subst u
    simp only [mul_zero, zero_div, Real.sinc_zero, Real.cos_zero, mul_one, one_pow]
    have hd (t : ℝ) : HasDerivAt (fun y : ℝ ↦ 2 * y - y ^ 2 / L)
        (2 * (1 - t / L)) t := by
      convert ((hasDerivAt_id t).const_mul 2).sub (((hasDerivAt_id t).pow 2).div_const L)
        using 1
      · funext y; rfl
      · dsimp; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hd t)
      ((by fun_prop : Continuous (fun t : ℝ ↦ 2 * (1 - t / L))).intervalIntegrable _ _)]
    field_simp; ring
  · let F := fun t : ℝ ↦ 2 * ((1 - t / L) * Real.sin (t * u) / u -
        Real.cos (t * u) / (L * u ^ 2))
    have hd (t : ℝ) : HasDerivAt F (2 * (1 - t / L) * Real.cos (t * u)) t := by
      have hv := (hasDerivAt_id t).mul_const u
      have hw := (hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_id t).div_const L)
      convert ((((hw.mul hv.sin).div_const u).sub (hv.cos.div_const (L * u ^ 2))).const_mul 2)
        using 1 <;> dsimp [F]
      field_simp
      ring
    have hI := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := L)
      (fun t _ ↦ hd t)
      ((by fun_prop : Continuous (fun t : ℝ ↦ 2 * (1 - t / L) * Real.cos (t * u))).intervalIntegrable _ _)
    rw [hI, Real.sinc_of_ne_zero (by positivity : L * u / 2 ≠ 0)]
    have hc : Real.cos (L * u) = 1 - 2 * Real.sin (L * u / 2) ^ 2 := by
      convert Real.cos_two_mul_eq_one_sub (L * u / 2) using 2
      ring
    simp only [F, div_self hL.ne', sub_self, zero_mul, zero_div, Real.cos_zero, Real.sin_zero, hc]
    field_simp
    ring

/-- Fourier integral of the compact triangular time weight at arbitrary real frequency. -/
theorem intervalIntegral_tent_cexp (L u : ℝ) (hL : 0 < L) :
    (∫ t in (-L)..L, ((1 - |t|/L : ℝ) : ℂ) * Complex.exp (((t*u : ℝ) : ℂ) * Complex.I)) =
      ((L * Real.sinc (L*u/2)^2 : ℝ) : ℂ) := by
  let f := fun t : ℝ ↦ ((1 - |t|/L : ℝ) : ℂ) * Complex.exp (((t*u : ℝ) : ℂ) * Complex.I)
  have hf : Continuous f := by dsimp [f]; fun_prop
  change (∫ t in (-L)..L, f t) = _
  rw [← intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable (-L) 0)
    (hf.intervalIntegrable 0 L)]
  have hreflect : (∫ t in (-L)..0, f t) = ∫ t in (0 : ℝ)..L, f (-t) := by
    simp [intervalIntegral.integral_comp_neg]
  have hn : Continuous (fun t : ℝ ↦ f (-t)) := hf.comp continuous_neg
  rw [hreflect, ← intervalIntegral.integral_add
    (hn.intervalIntegrable 0 L) (hf.intervalIntegrable 0 L)]
  calc
    _ = ∫ t in (0 : ℝ)..L, ((2 * (1 - t / L) * Real.cos (t * u) : ℝ) : ℂ) := by
      apply intervalIntegral.integral_congr
      intro t ht
      have ht' := (Set.mem_Icc.mp ((Set.uIcc_of_le hL.le) ▸ ht)).1
      simp only [f, abs_neg, abs_of_nonneg ht', neg_mul, Complex.ofReal_neg, Complex.exp_mul_I,
        Complex.cos_neg, Complex.sin_neg, Complex.ofReal_mul, Complex.ofReal_ofNat,
        Complex.ofReal_cos]
      ring
    _ = _ := by rw [intervalIntegral.integral_ofReal, integral_tent_cos L u hL]

/-- Finite exponential polynomial with real frequencies, in angular-frequency normalization. -/
noncomputable def freqPoly {ι : Type*} (s : Finset ι) (c : ι → ℂ) (ν : ι → ℝ) (t : ℝ) : ℂ :=
  ∑ i ∈ s, c i * Complex.exp (((t * ν i : ℝ) : ℂ) * Complex.I)

/-- Exact quadratic form for the triangularly weighted mean square, also for complex coefficients. -/
theorem intervalIntegral_tent_norm_freqPoly_sq {ι : Type*} (s : Finset ι)
    (c : ι → ℂ) (ν : ι → ℝ) (L : ℝ) (hL : 0 < L) :
    (∫ t in (-L)..L, (1 - |t|/L) * ‖freqPoly s c ν t‖^2) =
      ∑ i ∈ s, ∑ j ∈ s, (c i * (starRingEnd ℂ) (c j)).re *
        (L * Real.sinc (L * (ν i - ν j)/2)^2) := by
  classical
  let phase (u t : ℝ) := Complex.exp (((t * u : ℝ) : ℂ) * Complex.I)
  let term (i j : ι) (t : ℝ) := (c i * (starRingEnd ℂ) (c j)) *
    (((1 - |t| / L : ℝ) : ℂ) * phase (ν i - ν j) t)
  have hphase (u v t : ℝ) :
      phase u t * (starRingEnd ℂ) (phase v t) = phase (u-v) t := by
    dsimp [phase]
    rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hpoint (t : ℝ) :
      (1 - |t|/L) * ‖freqPoly s c ν t‖^2 = (∑ i ∈ s, ∑ j ∈ s, term i j t).re := by
    have hn : ((‖freqPoly s c ν t‖^2 : ℝ) : ℂ) =
        freqPoly s c ν t * (starRingEnd ℂ) (freqPoly s c ν t) := by
      rw [Complex.mul_conj', ← Complex.ofReal_pow]
    have hsum : ((1 - |t|/L : ℝ) : ℂ) * ((‖freqPoly s c ν t‖^2 : ℝ) : ℂ) =
        ∑ i ∈ s, ∑ j ∈ s, term i j t := by
      rw [hn]
      change _ * ((∑ i ∈ s, c i * phase (ν i) t) *
        (starRingEnd ℂ) (∑ j ∈ s, c j * phase (ν j) t)) = _
      rw [map_sum, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_mul, mul_mul_mul_comm, hphase]
      dsimp only [term]
      ring
    simpa only [Complex.re_ofReal_mul, Complex.ofReal_re] using congrArg Complex.re hsum
  have hcont (i j : ι) : Continuous (term i j) := by
    dsimp [term, phase]
    fun_prop
  have hinner (i : ι) : Continuous (fun t ↦ ∑ j ∈ s, term i j t) :=
    continuous_finsetSum s fun j _ ↦ hcont i j
  have htotal : Continuous (fun t ↦ ∑ i ∈ s, ∑ j ∈ s, term i j t) :=
    continuous_finsetSum s fun i _ ↦ hinner i
  rw [intervalIntegral.integral_congr fun t _ ↦ hpoint t]
  change (∫ t in (-L)..L, Complex.reCLM (∑ i ∈ s, ∑ j ∈ s, term i j t)) = _
  rw [Complex.reCLM.intervalIntegral_comp_comm (htotal.intervalIntegrable _ _)]
  change (∫ t in (-L)..L, ∑ i ∈ s, ∑ j ∈ s, term i j t).re = _
  rw [intervalIntegral.integral_finsetSum fun i _ ↦ (hinner i).intervalIntegrable _ _,
    Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [intervalIntegral.integral_finsetSum fun j _ ↦ (hcont i j).intervalIntegrable _ _,
    Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  dsimp only [term, phase]
  rw [intervalIntegral.integral_const_mul, intervalIntegral_tent_cexp _ _ hL,
    Complex.re_mul_ofReal]

/-- Weighted count of ordered pairs of frequencies within the Fourier resolution. -/
noncomputable def nearFreqMass {ι : Type*} (s : Finset ι) (w ν : ι → ℝ) (T : ℝ) : ℝ := by
  classical
  exact ∑ i ∈ s, ∑ j ∈ s, if |ν i - ν j| ≤ 2 * Real.pi / T then w i * w j else 0

private theorem near_sinc_sq_lower {x : ℝ} (hx : |x| ≤ Real.pi/2) :
    (2/Real.pi)^2 ≤ (Real.sinc x)^2 := by
  have hp := Real.pi_pos
  by_cases h : x = 0
  · subst x
    rw [Real.sinc_zero, one_pow]
    have hle : 2 / Real.pi ≤ 1 := (div_le_one hp).2 Real.two_le_pi
    nlinarith [sq_nonneg (2/Real.pi), mul_nonneg (sub_nonneg.mpr hle)
      (show 0 ≤ 1+2/Real.pi by positivity)]
  · have hlin := Real.mul_abs_le_abs_sin hx
    have hdiv : 2/Real.pi ≤ |Real.sinc x| := by
      rw [Real.sinc_of_ne_zero h, abs_div]
      exact (le_div_iff₀ (abs_pos.mpr h)).2 hlin
    simpa only [sq_abs] using pow_le_pow_left₀ (by positivity : 0 ≤ 2/Real.pi) hdiv 2

theorem freqPoly_continuous {ι : Type*} (s : Finset ι) (c : ι → ℂ) (ν : ι → ℝ) :
    Continuous (freqPoly s c ν) := by
  unfold freqPoly
  fun_prop

private theorem norm_freqPoly_real_neg {ι : Type*} (s : Finset ι) (w ν : ι → ℝ) (t : ℝ) :
    ‖freqPoly s (fun i ↦ (w i : ℂ)) ν (-t)‖ = ‖freqPoly s (fun i ↦ (w i : ℂ)) ν t‖ := by
  have h : freqPoly s (fun i ↦ (w i : ℂ)) ν (-t) =
      (starRingEnd ℂ) (freqPoly s (fun i ↦ (w i : ℂ)) ν t) := by
    unfold freqPoly
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_I,
      Complex.conj_ofReal]
    push_cast
    ring_nf
  rw [h, Complex.norm_conj]

/-- For nonnegative coefficients, the near-pair mass is bounded by the time mean square. -/
theorem nearFreqMass_le_integral {ι : Type*} (s : Finset ι) (w ν : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) {T : ℝ} (hT : 0 < T) :
    T * nearFreqMass s w ν T ≤ Real.pi^2 *
      ∫ t in 0..T, ‖freqPoly s (fun i ↦ (w i : ℂ)) ν t‖^2 := by
  classical
  let L := T / 2
  have hL : 0 < L := half_pos hT
  let F := fun t : ℝ ↦ ‖freqPoly s (fun i ↦ (w i : ℂ)) ν t‖^2
  have hF : Continuous F := (freqPoly_continuous ..).norm.pow 2
  have hsym : (∫ t in (-L)..L, F t) = 2 * ∫ t in 0..L, F t := by
    have he : (∫ t in 0..L, F t) = ∫ t in (-L)..0, F t := by
      calc
        _ = ∫ t in 0..L, F (-t) := intervalIntegral.integral_congr fun t _ ↦ by
          dsimp [F]; rw [norm_freqPoly_real_neg]
        _ = _ := by simp
    linarith [intervalIntegral.integral_add_adjacent_intervals
      (hF.intervalIntegrable (μ := MeasureTheory.volume) (a := -L) (b := 0))
      (hF.intervalIntegrable (a := 0) (b := L))]
  have hcompare : (∫ t in (-L)..L, (1-|t|/L) * F t) ≤ 2 * ∫ t in 0..T, F t := by
    calc
      _ ≤ ∫ t in (-L)..L, F t := by
        apply intervalIntegral.integral_mono (by linarith)
          (((continuous_const.sub (continuous_abs.div_const L)).mul hF).intervalIntegrable ..)
          (hF.intervalIntegrable ..)
        intro t
        exact mul_le_of_le_one_left (show 0 ≤ F t from sq_nonneg _)
          (sub_le_self 1 (div_nonneg (abs_nonneg t) hL.le))
      _ = _ := hsym
      _ ≤ _ := by
        gcongr
        apply intervalIntegral.integral_mono_interval (le_refl _) hL.le (half_le_self hT.le)
          (Filter.Eventually.of_forall fun t ↦ sq_nonneg _) (hF.intervalIntegrable ..)
  have hsum : (2*T/Real.pi^2) * nearFreqMass s w ν T ≤
      ∫ t in (-L)..L, (1-|t|/L) * F t := by
    rw [show (∫ t in (-L)..L, (1-|t|/L) * F t) = _ from
      intervalIntegral_tent_norm_freqPoly_sq s (fun i ↦ (w i : ℂ)) ν L hL]
    simp only [nearFreqMass, Finset.mul_sum, Complex.conj_ofReal, ← Complex.ofReal_mul,
      Complex.ofReal_re]
    refine Finset.sum_le_sum fun i hi ↦ Finset.sum_le_sum fun j hj ↦ ?_
    have hwij := mul_nonneg (hw i hi) (hw j hj)
    split_ifs with h
    · have hx : |L * (ν i - ν j) / 2| ≤ Real.pi/2 := by
        have ht := (le_div_iff₀ hT).mp h
        rw [abs_div, abs_mul, abs_of_pos hL, abs_of_pos (by norm_num : (0:ℝ)<2)]
        dsimp [L]
        linarith
      have hk := mul_le_mul_of_nonneg_left (near_sinc_sq_lower hx) hL.le
      calc
        _ = (w i * w j) * (L * (2/Real.pi)^2) := by dsimp [L]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hk hwij
    · simp only [mul_zero]
      positivity
  have hboth := hsum.trans hcompare
  have hpos := sq_pos_of_pos Real.pi_pos
  change T * nearFreqMass s w ν T ≤ Real.pi^2 * ∫ t in 0..T, F t
  have hcalc : 2*(T * nearFreqMass s w ν T) ≤ (2 * ∫ t in 0..T, F t) * Real.pi^2 := by
    apply (div_le_iff₀ hpos).mp
    convert hboth using 1 <;> ring
  linarith

/-- Upper bound for the squared sinc when the two frequencies lie in bins this far apart. -/
noncomputable def tentBinKernel (d : ℕ) : ℝ :=
  if d ≤ 1 then 1 else (1/8 : ℝ) * (1 / ((d : ℝ)-1) - 1 / (d : ℝ))

/-- The two tails of the kernel telescope after the three central bins. -/
theorem sum_tentBinKernel_le (s : Finset ℤ) (k : ℤ) :
    (∑ l ∈ s, tentBinKernel (k-l).natAbs) ≤ 13/4 := by
  classical
  let ball (n : ℕ) := Finset.Icc (k - (n : ℤ)) (k + (n : ℤ))
  let row (n : ℕ) := ∑ l ∈ ball n, tentBinKernel (k-l).natAbs
  have step (n : ℕ) : row (n+1) = row n + 2 * tentBinKernel (n+1) := by
    let a : ℤ := k - (n+1 : ℕ)
    let b : ℤ := k + (n+1 : ℕ)
    have hb : ball (n+1) = insert a (insert b (ball n)) := by
      ext l
      simp only [a, b, ball, Finset.mem_Icc, Finset.mem_insert, Nat.cast_add, Nat.cast_one]
      omega
    have ha : a ∉ insert b (ball n) := by
      simp only [a, b, ball, Finset.mem_Icc, Finset.mem_insert, Nat.cast_add, Nat.cast_one]
      omega
    have hb' : b ∉ ball n := by
      simp only [b, ball, Finset.mem_Icc, Nat.cast_add, Nat.cast_one]
      omega
    have hleft : (k-a).natAbs = n+1 := by
      rw [show k - a = ((n + 1 : ℕ) : ℤ) by dsimp [a]; omega]
      rfl
    have hright : (k-b).natAbs = n+1 := by
      rw [show k - b = -((n + 1 : ℕ) : ℤ) by dsimp [b]; omega, Int.natAbs_neg]
      rfl
    simp only [row, hb, Finset.sum_insert ha, Finset.sum_insert hb', hleft, hright]
    ring
  have telescopes (n : ℕ) : row (n+1) = 13/4 - (1/4 : ℝ) / (n+1) := by
    induction n with
    | zero => rw [step 0]; norm_num [row, ball, tentBinKernel]
    | succ n ih =>
      rw [step, ih, tentBinKernel, ite_eq_right (by omega)]
      push_cast
      ring
  have hnonneg (d : ℕ) : 0 ≤ tentBinKernel d := by
    unfold tentBinKernel
    split_ifs with h
    · norm_num
    · have hd : (1 : ℝ) < d := by exact_mod_cast (show 1 < d by omega)
      apply mul_nonneg (by norm_num)
      exact sub_nonneg.mpr (one_div_le_one_div_of_le (by linarith) (by linarith))
  let R := s.sup (fun l => (k-l).natAbs)
  have hsub : s ⊆ ball (R+1) := by
    intro l hl
    have hdist : (k-l).natAbs ≤ R := Finset.le_sup (f := fun l => (k-l).natAbs) hl
    have habs : |k-l| ≤ (R : ℤ) := by
      simpa only [Int.natCast_natAbs] using (show ((k-l).natAbs : ℤ) ≤ R by exact_mod_cast hdist)
    obtain ⟨_, _⟩ := abs_le.mp habs
    apply Finset.mem_Icc.mpr
    omega
  calc
    _ ≤ row (R+1) := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun l _ _ => hnonneg _)
    _ ≤ _ := by rw [telescopes]; exact sub_le_self _ (by positivity)

/-- Frequency bins of width 2π/T. -/
noncomputable def freqBin (T x : ℝ) : ℤ := ⌊x / (2 * Real.pi / T)⌋

private theorem freqBin_bounds {T : ℝ} (hT : 0 < T) (x : ℝ) :
    (freqBin T x : ℝ) * (2 * Real.pi / T) ≤ x ∧
      x < ((freqBin T x : ℝ) + 1) * (2 * Real.pi / T) := by
  have hw : 0 < 2 * Real.pi / T := by positivity
  exact ⟨(le_div_iff₀ hw).mp (Int.floor_le _), (div_lt_iff₀ hw).mp (Int.lt_floor_add_one _)⟩

theorem abs_sub_le_of_freqBin_eq {T x y : ℝ} (hT : 0 < T)
    (he : freqBin T x = freqBin T y) : |x-y| ≤ 2 * Real.pi / T := by
  obtain ⟨hx, hx'⟩ := freqBin_bounds hT x
  obtain ⟨hy, hy'⟩ := freqBin_bounds hT y
  rw [he] at hx hx'
  rw [abs_le]
  constructor <;> linarith

theorem sinc_sq_le_tentBinKernel {T : ℝ} (hT : 0 < T) (x y : ℝ) :
    Real.sinc (T * (x-y))^2 ≤ tentBinKernel (freqBin T x - freqBin T y).natAbs := by
  let d := (freqBin T x - freqBin T y).natAbs
  change _ ≤ tentBinKernel d
  by_cases h : d ≤ 1
  · simp only [tentBinKernel, h, ↓reduceIte]
    simpa using (sq_le_sq₀ (abs_nonneg _) zero_le_one).mpr
      (Real.abs_sinc_le_one (T * (x-y)))
  · have hd : (2 : ℝ) ≤ d := by exact_mod_cast (by omega : 2 ≤ d)
    have hd' : (0 : ℝ) < d - 1 := by linarith
    let w := 2 * Real.pi / T
    have hw : 0 < w := by dsimp [w]; positivity
    obtain ⟨hx, hx'⟩ := freqBin_bounds hT x
    obtain ⟨hy, hy'⟩ := freqBin_bounds hT y
    change _ * w ≤ x at hx
    change x < (_ + 1) * w at hx'
    change _ * w ≤ y at hy
    change y < (_ + 1) * w at hy'
    have hsep : ((d : ℝ) - 1) * w ≤ |x - y| := by
      dsimp only [d]
      rw [Nat.cast_natAbs, Int.cast_abs, Int.cast_sub]
      rcases le_total (freqBin T x : ℝ) (freqBin T y : ℝ) with hxy | hyx
      · rw [abs_of_nonpos (sub_nonpos.mpr hxy)]
        linarith only [hx', hy, neg_le_abs (x-y)]
      · rw [abs_of_nonneg (sub_nonneg.mpr hyx)]
        linarith only [hx, hy', le_abs_self (x-y)]
    have hz : 4 * ((d : ℝ) - 1) ≤ |T * (x - y)| := by
      rw [abs_mul, abs_of_pos hT]
      have hwT : T * w = 2 * Real.pi := by dsimp [w]; field_simp
      calc
        _ ≤ (2 * Real.pi) * ((d : ℝ) - 1) :=
          mul_le_mul_of_nonneg_right (by linarith [Real.pi_gt_three]) hd'.le
        _ = T * (((d : ℝ) - 1) * w) := by rw [← hwT]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hsep hT.le
    have hz0 : T * (x-y) ≠ 0 := abs_pos.mp (by linarith)
    have hz2 : 8 * (d : ℝ) * (d - 1) ≤ (T*(x-y))^2 := by
      have hsq := (sq_le_sq₀ (by positivity) (abs_nonneg _)).mpr hz
      rw [sq_abs] at hsq
      nlinarith [mul_nonneg (sub_nonneg.mpr hd) hd'.le]
    have hK : tentBinKernel d = 1 / (8 * (d : ℝ) * (d - 1)) := by
      simp only [tentBinKernel, h, ↓reduceIte]
      field_simp
      ring
    rw [hK, Real.sinc_of_ne_zero hz0, div_pow]
    apply (div_le_div_iff₀ (sq_pos_of_ne_zero hz0) (by positivity)).mpr
    have hs : (Real.sin (T*(x-y)))^2 ≤ 1 := by
      nlinarith [Real.sin_sq_add_cos_sq (T*(x-y)), sq_nonneg (Real.cos (T*(x-y)))]
    simpa using (mul_le_mul_of_nonneg_right hs (by positivity : 0 ≤ 8 * (d : ℝ) * (d - 1))).trans
      (by simpa using hz2)

/-- The bin matrix has quadratic form at most 13/4 times the sum of squared bin masses. -/
theorem tentBin_quadratic_le {ι : Type*} (s : Finset ι) (b : ι → ℤ) (w : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) :
    (∑ i ∈ s, ∑ j ∈ s, (w i * w j) * tentBinKernel (b i-b j).natAbs) ≤
      (13/4 : ℝ) * ∑ i ∈ s, ∑ j ∈ s, if b i = b j then w i*w j else 0 := by
  classical
  let bins := s.image b
  let mass (k : ℤ) := ∑ i ∈ s, if b i = k then w i else 0
  let K (k l : ℤ) := tentBinKernel (k-l).natAbs
  have hmass (k : ℤ) : 0 ≤ mass k := by
    refine Finset.sum_nonneg fun i hi ↦ ?_
    split_ifs
    · exact hw i hi
    · exact le_rfl
  have hgroup (g : ℤ → ℝ) :
      ∑ i ∈ s, w i * g (b i) = ∑ k ∈ bins, mass k * g k := by
    dsimp only [mass]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    simp [ite_mul, bins, Finset.mem_image_of_mem b hi]
  have hleft : (∑ i ∈ s, ∑ j ∈ s, (w i * w j) * K (b i) (b j)) =
      ∑ k ∈ bins, ∑ l ∈ bins, (mass k * mass l) * K k l := by
    calc
      _ = ∑ i ∈ s, w i * ∑ j ∈ s, w j * K (b i) (b j) := by
        simp_rw [Finset.mul_sum, mul_assoc]
      _ = ∑ k ∈ bins, mass k * ∑ j ∈ s, w j * K k (b j) :=
        hgroup (fun k ↦ ∑ j ∈ s, w j * K k (b j))
      _ = _ := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [hgroup (K k), Finset.mul_sum]
        simp only [mul_assoc]
  have hright : (∑ i ∈ s, ∑ j ∈ s, if b i = b j then w i*w j else 0) =
      ∑ k ∈ bins, mass k ^ 2 := by
    calc
      _ = ∑ i ∈ s, w i * mass (b i) := by simp [mass, Finset.mul_sum, mul_ite, eq_comm]
      _ = _ := by simpa only [sq] using hgroup mass
  have hsym (k l : ℤ) : K k l = K l k := by
    exact congrArg tentBinKernel (by simpa only [neg_sub] using Int.natAbs_neg (l-k))
  have hnonneg (k l : ℤ) : 0 ≤ K k l := by
    dsimp only [K, tentBinKernel]
    split_ifs with h
    · exact zero_le_one
    · have hd : (1:ℝ) < ((k-l).natAbs : ℝ) := by exact_mod_cast Nat.lt_of_not_ge h
      exact mul_nonneg (by norm_num)
        (sub_nonneg.mpr (one_div_le_one_div_of_le (by linarith) (by linarith)))
  have hflip : (∑ k ∈ bins, ∑ l ∈ bins, mass l ^ 2 * K k l) =
      ∑ k ∈ bins, ∑ l ∈ bins, mass k ^ 2 * K k l := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    rw [hsym l k]
  have hbound : (∑ k ∈ bins, ∑ l ∈ bins, mass k ^ 2 * K k l) ≤
      (13/4 : ℝ) * ∑ k ∈ bins, mass k ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    rw [← Finset.mul_sum, mul_comm (13/4 : ℝ)]
    exact mul_le_mul_of_nonneg_left (sum_tentBinKernel_le bins k) (pow_nonneg (hmass k) 2)
  have htwice : 2 * (∑ k ∈ bins, ∑ l ∈ bins, (mass k * mass l) * K k l) ≤
      ∑ k ∈ bins, ∑ l ∈ bins, (mass k ^ 2 * K k l + mass l ^ 2 * K k l) := by
    simp_rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun l _ ↦ ?_
    have h := mul_nonneg (sq_nonneg (mass k - mass l)) (hnonneg k l)
    linarith only [h]
  simp_rw [Finset.sum_add_distrib] at htwice
  rw [hflip] at htwice
  change (∑ i ∈ s, ∑ j ∈ s, (w i * w j) * K (b i) (b j)) ≤ _
  rw [hleft, hright]
  linarith only [htwice, hbound]

/-- Complex coefficients are allowed in the upper comparison with the near-frequency mass. -/
theorem integral_norm_freqPoly_sq_le {ι : Type*} (s : Finset ι) (c : ι → ℂ) (ν : ι → ℝ)
    {T : ℝ} (hT : 0 < T) :
    (∫ t in 0..T, ‖freqPoly s c ν t‖^2) ≤
      13 * T * nearFreqMass s (fun i ↦ ‖c i‖) ν T := by
  classical
  let L := 2*T
  have hL : 0 < L := by dsimp [L]; positivity
  let F := fun t : ℝ ↦ ‖freqPoly s c ν t‖^2
  let G := fun t : ℝ ↦ (1-|t|/L) * F t
  have hF : Continuous F := (freqPoly_continuous ..).norm.pow 2
  have hG : Continuous G := (continuous_const.sub (continuous_abs.div_const L)).mul hF
  have hsub : (∫ t in 0..T, F t) ≤ 2 * ∫ t in (-L)..L, G t := by
    have hbound : (∫ t in 0..T, F t) ≤ ∫ t in 0..T, 2 * G t := by
      refine intervalIntegral.integral_mono_on hT.le (hF.intervalIntegrable ..)
        ((continuous_const.mul hG).intervalIntegrable ..) ?_
      intro t ht
      have ht0 := ht.1
      have htT : t ≤ T := ht.2
      have hhalf : |t|/L ≤ 1/2 := by
        rw [abs_of_nonneg ht0, div_le_iff₀ hL]
        dsimp [L]
        linarith
      dsimp only [G]
      nlinarith [mul_nonneg (sub_nonneg.mpr hhalf) (show 0 ≤ F t from sq_nonneg _)]
    have hext : (∫ t in 0..T, G t) ≤ ∫ t in (-L)..L, G t := by
      apply intervalIntegral.integral_mono_interval (by linarith) hT.le
        (by dsimp [L]; linarith) _ (hG.intervalIntegrable ..)
      filter_upwards [MeasureTheory.ae_restrict_mem (μ := MeasureTheory.volume)
        (measurableSet_Ioc (a := -L) (b := L))] with t ht
      have hat : |t| ≤ L := abs_le.mpr ⟨ht.1.le, ht.2⟩
      exact mul_nonneg (sub_nonneg.mpr ((div_le_one hL).2 hat)) (sq_nonneg _)
    rw [intervalIntegral.integral_const_mul] at hbound
    linarith
  let bin := fun i ↦ freqBin T (ν i)
  let w := fun i ↦ ‖c i‖
  have htentsum : (∫ t in (-L)..L, G t) ≤
      L * ∑ i ∈ s, ∑ j ∈ s, (w i*w j) * tentBinKernel (bin i-bin j).natAbs := by
    change (∫ t in (-L)..L, (1-|t|/L) * ‖freqPoly s c ν t‖^2) ≤ _
    rw [intervalIntegral_tent_norm_freqPoly_sq _ _ _ _ hL]
    simp only [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi ↦ Finset.sum_le_sum fun j hj ↦ ?_
    have hc : (c i * (starRingEnd ℂ) (c j)).re ≤ w i * w j := by
      simpa [w, norm_mul, Complex.norm_conj] using Complex.re_le_norm (c i * (starRingEnd ℂ) (c j))
    rw [show L * (ν i-ν j)/2 = T * (ν i-ν j) by dsimp [L]; ring]
    calc
      _ ≤ (w i*w j) * (L * Real.sinc (T*(ν i-ν j))^2) :=
        mul_le_mul_of_nonneg_right hc (mul_nonneg hL.le (sq_nonneg _))
      _ ≤ (w i*w j) * (L * tentBinKernel (bin i-bin j).natAbs) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (sinc_sq_le_tentBinKernel hT _ _) hL.le) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      _ = _ := by ring
  have hsame : (∑ i ∈ s, ∑ j ∈ s, if bin i = bin j then w i*w j else 0) ≤
      nearFreqMass s w ν T := by
    unfold nearFreqMass
    refine Finset.sum_le_sum fun i hi ↦ Finset.sum_le_sum fun j hj ↦ ?_
    by_cases e : bin i = bin j
    · simp [e, abs_sub_le_of_freqBin_eq hT e]
    · simp only [if_neg e]
      split_ifs
      · exact mul_nonneg (norm_nonneg _) (norm_nonneg _)
      · rfl
  have henergy := tentBin_quadratic_le s bin w (fun i _ ↦ norm_nonneg _)
  calc
    _ ≤ 2 * (L * ((13/4 : ℝ) * nearFreqMass s w ν T)) :=
      hsub.trans (mul_le_mul_of_nonneg_left (htentsum.trans
        (mul_le_mul_of_nonneg_left (henergy.trans
          (mul_le_mul_of_nonneg_left hsame (by norm_num))) hL.le)) (by norm_num))
    _ = _ := by dsimp [L,w]; ring

/-- Finite Dirichlet polynomial on a given integer support, at imaginary height t. -/
noncomputable def dirichletOn (s : Finset ℕ) (a : ℕ → ℂ) (t : ℝ) : ℂ :=
  ∑ n ∈ s, a n * (n : ℂ) ^ (-(t : ℂ) * Complex.I)

/-- Positive-model mean square on a sparse support times an initial interval. -/
noncomputable def nearProductEnergy (M : Finset ℕ) (N : ℕ) (T : ℝ) : ℝ :=
  ∫ t in 0..T, ‖dirichletOn M (fun _ ↦ 1) t *
    dirichletOn (Finset.Icc 1 N) (fun _ ↦ 1) t‖^2

private noncomputable def productFrequency (p : ℕ × ℕ) : ℝ := -Real.log (p.1*p.2 : ℕ)

private theorem dirichlet_product_eq (M : Finset ℕ) (hM : ∀ m ∈ M, 0 < m)
    (N : ℕ) (a b : ℕ → ℂ) (t : ℝ) :
    dirichletOn M a t * dirichletOn (Finset.Icc 1 N) b t =
      freqPoly (M ×ˢ Finset.Icc 1 N) (fun p ↦ a p.1 * b p.2) productFrequency t := by
  classical
  simp only [dirichletOn, freqPoly, Finset.sum_product, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun m hm ↦ Finset.sum_congr rfl fun n hn ↦ ?_
  have hmn : m*n ≠ 0 := (Nat.mul_pos (hM m hm) (Finset.mem_Icc.mp hn).1).ne'
  have hphase : (m : ℂ)^(-(t : ℂ)*Complex.I) * (n : ℂ)^(-(t : ℂ)*Complex.I) =
      Complex.exp (((t*productFrequency (m,n) : ℝ) : ℂ)*Complex.I) := by
    rw [← Complex.natCast_mul_natCast_cpow, ← Nat.cast_mul,
      Complex.cpow_def_of_ne_zero (by exact_mod_cast hmn), ← Complex.natCast_log]
    unfold productFrequency
    push_cast
    congr 1
    ring
  calc
    _ = (a m * b n) * ((m : ℂ)^(-(t : ℂ)*Complex.I) *
        (n : ℂ)^(-(t : ℂ)*Complex.I)) := by ring
    _ = _ := by rw [hphase]

private theorem nearFreqMass_ones_eq (M : Finset ℕ) (hM : ∀ m ∈ M, 0 < m)
    (N : ℕ) (T : ℝ) :
    nearFreqMass (M ×ˢ Finset.Icc 1 N) (fun _ ↦ 1) productFrequency T =
      (nearProductCount M N T : ℝ) := by
  classical
  simp only [nearFreqMass, Finset.sum_product, one_mul, nearProductCount, Nat.cast_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  simp only [nearProductPairs, Finset.natCast_card_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun n hn ↦ Finset.sum_congr rfl fun r hr ↦ ?_
  have ha : (m : ℝ)*n ≠ 0 := by exact_mod_cast (Nat.mul_pos (hM _ hm) (Finset.mem_Icc.mp hn).1).ne'
  have hb : (l : ℝ)*r ≠ 0 := by exact_mod_cast (Nat.mul_pos (hM _ hl) (Finset.mem_Icc.mp hr).1).ne'
  simp only [productFrequency, Nat.cast_mul, Real.log_div ha hb, neg_sub_neg, abs_sub_comm]

theorem dirichlet_product_integral_le_nearProductCount
    (M : Finset ℕ) (hM : ∀ m ∈ M, 0 < m) (N : ℕ)
    (a b : ℕ → ℂ) (ha : ∀ m ∈ M, ‖a m‖ ≤ 1)
    (hb : ∀ n ∈ Finset.Icc 1 N, ‖b n‖ ≤ 1) {T : ℝ} (hT : 0 < T) :
    (∫ t in 0..T, ‖dirichletOn M a t * dirichletOn (Finset.Icc 1 N) b t‖^2) ≤
      13 * T * nearProductCount M N T := by
  classical
  let s := M ×ˢ Finset.Icc 1 N
  let c := fun p : ℕ × ℕ ↦ a p.1 * b p.2
  have hnorm (p) (hp : p ∈ s) : ‖c p‖ ≤ 1 := by
    obtain ⟨hm,hn⟩ := Finset.mem_product.mp hp
    simpa [c, norm_mul] using mul_le_mul (ha _ hm) (hb _ hn) (norm_nonneg _) zero_le_one
  have hm : nearFreqMass s (fun p ↦ ‖c p‖) productFrequency T ≤
      nearFreqMass s (fun _ ↦ 1) productFrequency T := by
    unfold nearFreqMass
    refine Finset.sum_le_sum fun p hp ↦ Finset.sum_le_sum fun q hq ↦ ?_
    split_ifs
    · exact mul_le_mul (hnorm _ hp) (hnorm _ hq) (norm_nonneg _) zero_le_one
    · rfl
  rw [← nearFreqMass_ones_eq M hM N T]
  simp_rw [dirichlet_product_eq M hM N a b]
  exact (integral_norm_freqPoly_sq_le s c productFrequency hT).trans
    (mul_le_mul_of_nonneg_left hm (by positivity))

theorem nearProductCount_le_energy (M : Finset ℕ) (hM : ∀ m ∈ M, 0 < m) (N : ℕ)
    {T : ℝ} (hT : 0 < T) :
    T * nearProductCount M N T ≤ Real.pi^2 * nearProductEnergy M N T := by
  classical
  rw [← nearFreqMass_ones_eq M hM N T]
  unfold nearProductEnergy
  simp_rw [dirichlet_product_eq M hM N]
  simpa only [one_mul, Complex.ofReal_one] using
    nearFreqMass_le_integral (M ×ˢ Finset.Icc 1 N) (fun _ ↦ 1) productFrequency
      (fun _ _ ↦ zero_le_one) hT

private theorem product_length_arithmetic {I J J₀ E n r L T : ℝ}
    (hT : 0 < T) (hL : 0 ≤ L) (hI : I ≤ 13*T*J)
    (hJ : J ≤ 32*n^2*r^2/T + L*(r^2+J₀)) (hE : T*J₀ ≤ Real.pi^2*E) :
    I ≤ 416*n^2*r^2 + 13*L*(T*r^2 + Real.pi^2*E) := by
  calc
    I ≤ 13*T*J := hI
    _ ≤ 13*T*(32*n^2*r^2/T + L*(r^2+J₀)) :=
      mul_le_mul_of_nonneg_left hJ (by positivity)
    _ = 416*n^2*r^2 + 13*L*(T*r^2 + T*J₀) := by
      field_simp [hT.ne']
      <;> ring
    _ ≤ 416*n^2*r^2 + 13*L*(T*r^2 + Real.pi^2*E) := by
      nlinarith only [mul_le_mul_of_nonneg_left hE hL]

/-- A bounded-coefficient Dirichlet product at length N is controlled by the
positive-coefficient product at any comparison length N₀. -/
theorem dirichlet_product_integral_length_reduction
    (M : Finset ℕ) (hM : ∀ m ∈ M, 0 < m) (N N₀ : ℕ) (hN₀ : 0 < N₀)
    (a b : ℕ → ℂ) (ha : ∀ m ∈ M, ‖a m‖ ≤ 1)
    (hb : ∀ n ∈ Finset.Icc 1 N, ‖b n‖ ≤ 1) {T : ℝ} (hT : 0 < T) :
    (∫ t in 0..T, ‖dirichletOn M a t * dirichletOn (Finset.Icc 1 N) b t‖^2) ≤
      416 * (N : ℝ)^2 * (M.card : ℝ)^2 +
      13 * ((N : ℝ) / N₀) * (T * (M.card : ℝ)^2 + Real.pi^2 * nearProductEnergy M N₀ T) := by
  exact product_length_arithmetic (n := (N : ℝ)) (r := (M.card : ℝ))
    (L := (N : ℝ) / N₀) hT (by positivity)
    (dirichlet_product_integral_le_nearProductCount M hM N a b ha hb hT)
    (nearProductCount_length_reduction M hM N N₀ hN₀ hT)
    (nearProductCount_le_energy M hM N₀ hT)

end Andrica
