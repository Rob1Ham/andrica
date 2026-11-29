import Andrica.ShortIntervalDivisorMoment
import Andrica.DampedPerronInterval
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.NumberTheory.Divisors
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Divisor-weighted endpoint errors for finite Perron inversion
-/

namespace Andrica

open Finset Filter

private theorem distance_div_le_abs_log {a k M : ℝ} (ha : 0 < a) (hk : 0 < k)
    (haM : a ≤ M) (hkM : k ≤ M) : |a-k|/M ≤ |Real.log (a/k)| := by
  rcases le_total k a with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    refine (div_le_div_of_nonneg_left (sub_nonneg.mpr h) ha haM).trans ?_
    refine le_trans ?_ (le_abs_self _)
    have hlog := Real.log_le_sub_one_of_pos (div_pos hk ha)
    rw [Real.log_div hk.ne' ha.ne'] at hlog
    rw [Real.log_div ha.ne' hk.ne', sub_div, div_self ha.ne']
    linarith
  · rw [abs_of_nonpos (sub_nonpos.mpr h), neg_sub]
    refine (div_le_div_of_nonneg_left (sub_nonneg.mpr h) hk hkM).trans ?_
    refine le_trans ?_ (neg_le_abs _)
    rw [sub_div, div_self hk.ne']
    linarith [Real.log_le_sub_one_of_pos (div_pos ha hk)]

private theorem shell_charge_le {a k M η s : ℝ} (ha : 0 < a) (hk : 0 < k)
    (haM : a ≤ M) (hkM : k ≤ M) (hη : 0 ≤ η) (hs : 0 < s) (hfar : s ≤ |a-k|) :
    Andrica.perronEndpointCharge η (Real.log (a/k)) ≤ M*η/(Real.pi*s) := by
  have hM := ha.trans_le haM
  have hlog := (div_le_div_of_nonneg_right hfar hM.le).trans
    (distance_div_le_abs_log ha hk haM hkM)
  have hpos := (div_pos hs hM).trans_le hlog
  rw [Andrica.perronEndpointCharge, ite_eq_right (abs_pos.mp hpos)]
  refine (min_le_right _ _).trans ?_
  calc
    _ ≤ η / (Real.pi * (s/M)) := div_le_div_of_nonneg_left hη
      (mul_pos Real.pi_pos (div_pos hs hM)) (mul_le_mul_of_nonneg_left hlog Real.pi_pos.le)
    _ = _ := by field_simp

/-- An interval mass bound above scale r controls the middle Perron kernel
at the endpoint and on both sides of every dyadic shell. -/
theorem perronEndpointCharge_sum_le (S : Finset ℕ) (w : ℕ → ℝ) (a r M η A : ℝ) (J : ℕ)
    (ha : 0 < a) (hr : 0 < r) (haM : a ≤ M) (hη : 0 ≤ η) (_hA : 0 ≤ A)
    (hS : ∀ k ∈ S, 0 < k ∧ (k : ℝ) ≤ M) (hw : ∀ k ∈ S, 0 ≤ w k)
    (hmass : ∀ U ⊆ S, ∀ y t : ℝ, r ≤ t →
      (∀ k ∈ U, y ≤ (k : ℝ) ∧ (k : ℝ) ≤ y+t) → ∑ k ∈ U, w k ≤ A*t)
    (hcover : ∀ k ∈ S, |a-(k : ℝ)| ≤ 2^J*r) :
    ∑ k ∈ S, w k * Andrica.perronEndpointCharge η (Real.log (a/k)) ≤
      A*(r+(2*M*η/Real.pi)*J) := by
  classical
  let c := fun k : ℕ => Andrica.perronEndpointCharge η (Real.log (a/k))
  change ∑ k ∈ S, w k * c k ≤ _
  induction J generalizing S with
  | zero =>
    have hhalf (k : ℕ) : c k ≤ 1/2 := by
      dsimp [c, Andrica.perronEndpointCharge]
      split_ifs <;> simp
    have htotal := hmass S Subset.rfl (a-r) (2*r) (by linarith) (by
      intro k hk
      have ⟨hl, hu⟩ := abs_le.mp (hcover k hk)
      constructor <;> linarith [show (2:ℝ)^0 = 1 by norm_num])
    calc
      _ ≤ ∑ k ∈ S, w k * (1/2) := sum_le_sum fun k hk =>
        mul_le_mul_of_nonneg_left (hhalf k) (hw k hk)
      _ = (∑ k ∈ S, w k) * (1/2) := (sum_mul ..).symm
      _ ≤ A*(2*r) * (1/2) := by linarith only [htotal]
      _ = _ := by push_cast; ring
  | succ j ih =>
    let s := (2:ℝ)^j * r
    have hrs : r ≤ s := by
      simpa [s] using mul_le_mul_of_nonneg_right (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := j)) hr.le
    have hs := hr.trans_le hrs
    let inner := S.filter (fun k : ℕ => |a-(k:ℝ)| ≤ s)
    let outer := S.filter (fun k : ℕ => ¬ |a-(k:ℝ)| ≤ s)
    have hinner : inner ⊆ S := filter_subset ..
    have houter : outer ⊆ S := filter_subset ..
    have hcore := ih inner (fun k hk => hS k (hinner hk)) (fun k hk => hw k (hinner hk))
      (fun U hU => hmass U (hU.trans hinner)) (fun _ hk => (mem_filter.mp hk).2)
    have flank (U : Finset ℕ) (hU : U ⊆ outer) (y : ℝ)
        (hpos : ∀ k ∈ U, y ≤ (k:ℝ) ∧ (k:ℝ) ≤ y+s) :
        ∑ k ∈ U, w k * c k ≤ A*(M*η/Real.pi) := by
      have htotal := hmass U (hU.trans houter) y s hrs hpos
      have hb : 0 ≤ M*η/(Real.pi*s) := by
        have := ha.trans_le haM
        positivity
      calc
        _ ≤ ∑ k ∈ U, w k * (M*η/(Real.pi*s)) := by
          apply sum_le_sum
          intro k hk
          have hkS := houter (hU hk)
          have hfar := lt_of_not_ge (mem_filter.mp (hU hk)).2
          exact mul_le_mul_of_nonneg_left
            (shell_charge_le ha (by exact_mod_cast (hS k hkS).1) haM (hS k hkS).2 hη hs hfar.le)
            (hw k hkS)
        _ = (∑ k ∈ U, w k) * (M*η/(Real.pi*s)) := (sum_mul ..).symm
        _ ≤ A*s * (M*η/(Real.pi*s)) := mul_le_mul_of_nonneg_right htotal hb
        _ = A*(M*η/Real.pi) := by field_simp
    have hwide (k : ℕ) (hk : k ∈ outer) : |a-(k:ℝ)| ≤ 2*s := by
      simpa [s, pow_succ, mul_assoc, mul_left_comm, mul_comm] using hcover k (houter hk)
    have hleft := flank (outer.filter (fun k : ℕ => (k:ℝ) ≤ a)) (filter_subset ..) (a-2*s) (by
      intro k hk
      have ⟨ho, hside⟩ := mem_filter.mp hk
      have hfar := lt_of_not_ge (mem_filter.mp ho).2
      have hnear := hwide k ho
      rw [abs_of_nonneg (sub_nonneg.mpr hside)] at hfar hnear
      constructor <;> linarith)
    have hright := flank (outer.filter (fun k : ℕ => ¬ (k:ℝ) ≤ a)) (filter_subset ..) (a+s) (by
      intro k hk
      have ⟨ho, hside⟩ := mem_filter.mp hk
      have hfar := lt_of_not_ge (mem_filter.mp ho).2
      have hnear := hwide k ho
      rw [abs_of_nonpos (sub_nonpos.mpr (le_of_not_ge hside))] at hfar hnear
      constructor <;> linarith)
    have hout : ∑ k ∈ outer, w k * c k ≤ A*(M*η/Real.pi) + A*(M*η/Real.pi) := by
      rw [← sum_filter_add_sum_filter_not outer (fun k : ℕ => (k:ℝ) ≤ a)]
      exact add_le_add hleft hright
    calc
      _ = (∑ k ∈ inner, w k * c k) + ∑ k ∈ outer, w k * c k :=
        (sum_filter_add_sum_filter_not S _ _).symm
      _ ≤ _ := add_le_add hcore hout
      _ = _ := by push_cast; ring

/-- A dyadic shell cover with an explicit logarithmic bound on its length. -/
private theorem exists_endpoint_dyadic_cutoff (x r : ℝ) (hx : 1 ≤ x) (hr : 1 ≤ r) :
    ∃ J : ℕ, 3 * x ≤ (2 : ℝ) ^ J * r ∧ (J : ℝ) ≤ 3 * (1 + Real.log x) := by
  let j := ⌈2 * Real.log x⌉₊
  have hlog := Real.log_nonneg hx
  have hceil : 2 * Real.log x ≤ (j : ℝ) := Nat.le_ceil _
  have htwo : 1 / 2 ≤ Real.log 2 := by
    have h := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)
    norm_num at h ⊢
    linarith
  have hxpow : x ≤ (2 : ℝ) ^ j := by
    apply Real.le_pow_of_log_le (by norm_num)
    calc
      Real.log x = (2 * Real.log x) * (1 / 2) := by ring
      _ ≤ (j : ℝ) * Real.log 2 := mul_le_mul hceil htwo (by norm_num) (Nat.cast_nonneg _)
  refine ⟨j + 2, ?_, ?_⟩
  · calc
      3 * x ≤ (2 : ℝ)^j * 4 := by linarith
      _ = (2 : ℝ)^(j + 2) := by rw [pow_add]; norm_num
      _ ≤ (2 : ℝ)^(j + 2) * r := le_mul_of_one_le_right (by positivity) hr
  · have hlt : (j : ℝ) < 2 * Real.log x + 1 := Nat.ceil_lt_add_one (by linarith)
    push_cast
    linarith

/-- Once the half-power exceeds two, the integer floor retains enough scale
for the small-divisor witness at exponent ceil(4/α). -/
private theorem endpoint_floor_power_cover (α x r : ℝ) (hα : 0 < α) (hx : 2 ≤ x)
    (hhalf : 2 ≤ x ^ (α / 2)) (hr : x ^ α ≤ r) :
    2 ≤ ⌊r⌋₊ ∧ 2 * x ≤ (⌊r⌋₊ : ℝ) ^ ⌈4 / α⌉₊ := by
  have hx0 : 0 ≤ x := by linarith
  have hsq : (x ^ (α / 2)) ^ (2 : ℕ) = x ^ α := by
    rw [← Real.rpow_mul_natCast hx0]; norm_num
  have hfloor := Nat.lt_floor_add_one r
  have hsmall : x ^ (α / 2) ≤ (⌊r⌋₊ : ℝ) := by
    nlinarith [hsq, sq_nonneg (x ^ (α / 2) - 2)]
  have hD : (2 : ℝ) ≤ (⌊r⌋₊ : ℝ) := hhalf.trans hsmall
  refine ⟨by exact_mod_cast hD, ?_⟩
  have hB : 4 ≤ α * (⌈4 / α⌉₊ : ℝ) := by
    simpa only [mul_comm] using (div_le_iff₀ hα).mp (Nat.le_ceil (4 / α))
  calc
    2 * x ≤ x ^ (2 : ℕ) := by nlinarith
    _ = x ^ (2 : ℝ) := by norm_cast
    _ ≤ x ^ ((α / 2) * (⌈4 / α⌉₊ : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    _ = (x ^ (α / 2)) ^ ⌈4 / α⌉₊ := Real.rpow_mul_natCast hx0 _ _
    _ ≤ (⌊r⌋₊ : ℝ) ^ ⌈4 / α⌉₊ := pow_le_pow_left₀ (by positivity) hsmall _

/-- The logarithm of the floor also permits α greater than one. -/
private theorem endpoint_floor_log_le (α x η : ℝ) (hx : 1 ≤ x) (hη : η ≤ 1)
    (hD : 0 < ⌊max (x * η) (x ^ α)⌋₊) :
    Real.log (⌊max (x * η) (x ^ α)⌋₊ : ℝ) ≤ max 1 α * Real.log x := by
  have hx0 : 0 < x := by linarith
  have hmax : max (x * η) (x ^ α) ≤ x ^ max 1 α := by
    apply max_le
    · calc
        x * η ≤ x * 1 := mul_le_mul_of_nonneg_left hη hx0.le
        _ = x ^ (1 : ℝ) := by simp
        _ ≤ x ^ max 1 α := Real.rpow_le_rpow_of_exponent_le hx (le_max_left _ _)
    · exact Real.rpow_le_rpow_of_exponent_le hx (le_max_right _ _)
  have hnonneg : 0 ≤ max (x * η) (x ^ α) :=
    (Real.rpow_nonneg hx0.le _).trans (le_max_right _ _)
  calc
    Real.log (⌊max (x * η) (x ^ α)⌋₊ : ℝ) ≤ Real.log (x ^ max 1 α) :=
      Real.log_le_log (by exact_mod_cast hD) ((Nat.floor_le hnonneg).trans hmax)
    _ = max 1 α * Real.log x := Real.log_rpow hx0 _

/-- Uniform real parameters for the floor, dyadic cover, and harmonic factor. -/
private theorem eventually_endpoint_scales (α : ℝ) (hα : 0 < α) :
    1 ≤ ⌈4 / α⌉₊ ∧ ∀ᶠ x : ℝ in atTop, ∀ η : ℝ, 0 < η → η ≤ 1 →
      let r := max (x * η) (x ^ α)
      2 ≤ ⌊r⌋₊ ∧ 2 * x ≤ (⌊r⌋₊ : ℝ) ^ ⌈4 / α⌉₊ ∧
      Real.log (⌊r⌋₊ : ℝ) ≤ max 1 α * Real.log x ∧
      ∃ J : ℕ, 3 * x ≤ (2 : ℝ) ^ J * r ∧ (J : ℝ) ≤ 3 * (1 + Real.log x) := by
  constructor
  · have hp : (0 : ℝ) < (⌈4 / α⌉₊ : ℝ) := lt_of_lt_of_le (by positivity) (Nat.le_ceil _)
    exact_mod_cast hp
  · have hg : ∀ᶠ x : ℝ in atTop, 2 ≤ x ^ (α / 2) :=
      (tendsto_rpow_atTop (show 0 < α / 2 by positivity)).eventually_ge_atTop 2
    filter_upwards [eventually_ge_atTop (2 : ℝ), hg] with x hx hxhalf
    intro η _ hη
    let r := max (x * η) (x ^ α)
    obtain ⟨hD,hcover⟩ := endpoint_floor_power_cover α x r hα hx hxhalf (le_max_right _ _)
    have hr : 1 ≤ r :=
      (Real.one_le_rpow (by linarith : 1 ≤ x) hα.le).trans (le_max_right _ _)
    exact ⟨hD,hcover,endpoint_floor_log_le α x η (by linarith) hη (show 0 < ⌊r⌋₊ by omega),
      exists_endpoint_dyadic_cutoff x r (by linarith) hr⟩

private theorem charge_mem_Icc (η z : ℝ) (hη : 0 ≤ η) :
    0 ≤ Andrica.perronEndpointCharge η z ∧ Andrica.perronEndpointCharge η z ≤ 1/2 := by
  rw [Andrica.perronEndpointCharge]
  split_ifs
  · norm_num
  · exact ⟨le_min (by norm_num) (div_nonneg hη (mul_nonneg Real.pi_pos.le (abs_nonneg _))),
      min_le_left _ _⟩

/-- A bound for the integral ceiling of C at large x extends to the real
divisor exponent C at all x≥2, with the same logarithmic exponent L. -/
private theorem uniform_endpoint_of_eventual_ceiling (α C : ℝ) (hα : 0 < α) (_hC : 0 ≤ C)
    (L : ℕ) (K : ℝ) (hK : 0 < K)
    (hev : ∀ᶠ x : ℝ in atTop, ∀ (η a : ℝ) (S : Finset ℕ),
      0 < η → η ≤ 1 → x/2 ≤ a → a ≤ 4*x →
      (∀ n ∈ S, x ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2*x) →
      ∑ n ∈ S, (n.divisors.card : ℝ)^⌈C⌉₊ * Andrica.perronEndpointCharge η (Real.log (a/n)) ≤
        K*(x*η+x^α)*(1+Real.log x)^L) :
    ∃ K' : ℝ, 0 < K' ∧ ∀ (x η a : ℝ) (S : Finset ℕ),
      2 ≤ x → 0 < η → η ≤ 1 → x/2 ≤ a → a ≤ 4*x →
      (∀ n ∈ S, x ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2*x) →
      ∑ n ∈ S, (n.divisors.card : ℝ)^C * Andrica.perronEndpointCharge η (Real.log (a/n)) ≤
        K'*(x*η+x^α)*(1+Real.log x)^L := by
  classical
  obtain ⟨X, hX⟩ := eventually_atTop.mp hev
  let A := Icc 1 ⌈2*X⌉₊
  let M : ℝ := ∑ n ∈ A, (n.divisors.card : ℝ)^⌈C⌉₊
  refine ⟨max K M, hK.trans_le (le_max_left _ _), ?_⟩
  intro x η a S hx hη hη1 hax hxa hS
  have hn (n : ℕ) (hn : n ∈ S) : 0 < n := by
    have hx' := (hS n hn).1
    exact_mod_cast (show (0 : ℝ) < n by linarith)
  have hpow (n : ℕ) (hmem : n ∈ S) :
      (n.divisors.card : ℝ)^C ≤ (n.divisors.card : ℝ)^⌈C⌉₊ := by
    have hdiv : 0 < n.divisors.card := card_pos.mpr
      ⟨1, Nat.mem_divisors.mpr ⟨one_dvd _, (hn n hmem).ne'⟩⟩
    have hone : (1 : ℝ) ≤ n.divisors.card := by exact_mod_cast hdiv
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hone (Nat.le_ceil C)
  have hmajor : ∑ n ∈ S, (n.divisors.card : ℝ)^C * Andrica.perronEndpointCharge η (Real.log (a/n)) ≤
      ∑ n ∈ S, (n.divisors.card : ℝ)^⌈C⌉₊ * Andrica.perronEndpointCharge η (Real.log (a/n)) :=
    sum_le_sum fun n hmem => mul_le_mul_of_nonneg_right (hpow n hmem) (charge_mem_Icc _ _ hη.le).1
  apply hmajor.trans
  have hx1 : 1 ≤ x := by linarith
  have hsize : 1 ≤ x*η + x^α := by
    have := Real.one_le_rpow hx1 hα.le
    nlinarith [mul_nonneg (show 0 ≤ x by linarith) hη.le]
  have hlog : 1 ≤ (1+Real.log x)^L :=
    one_le_pow₀ (by linarith [Real.log_nonneg hx1])
  by_cases hb : X ≤ x
  · apply (hX x hb η a S hη hη1 hax hxa hS).trans
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left K M) (by linarith)) (by linarith)
  · have hsub : S ⊆ A := by
      intro n hmem
      apply mem_Icc.mpr
      refine ⟨hn n hmem, ?_⟩
      have hu : (n : ℝ) ≤ 2*X := by linarith [(hS n hmem).2]
      exact_mod_cast hu.trans (Nat.le_ceil _)
    have hm : ∑ n ∈ S, (n.divisors.card : ℝ)^⌈C⌉₊ *
        Andrica.perronEndpointCharge η (Real.log (a/n)) ≤ M := by
      calc
        _ ≤ ∑ n ∈ S, (n.divisors.card : ℝ)^⌈C⌉₊ := by
          apply sum_le_sum
          intro n hmem
          apply mul_le_of_le_one_right (by positivity)
          linarith [(charge_mem_Icc η (Real.log (a/n)) hη.le).2]
        _ ≤ M := sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    have hk' : 0 ≤ max K M := hK.le.trans (le_max_left _ _)
    exact hm.trans ((le_max_right K M).trans
      ((le_mul_of_one_le_right hk' hsize).trans
        (le_mul_of_one_le_right (mul_nonneg hk' (by linarith)) hlog)))

/-- Uniformly in the location and smoothing scale, all divisor-weighted endpoint
charges together cost a fixed logarithmic power times xη + x^α. -/
private theorem eventually_divisor_weighted_perron_endpoint (α : ℝ) (hα : 0 < α) (C : ℕ) :
    ∃ L : ℕ, ∃ K : ℝ, 0 < K ∧ ∀ᶠ x : ℝ in atTop, ∀ (η a : ℝ) (S : Finset ℕ),
      0 < η → η ≤ 1 → x / 2 ≤ a → a ≤ 4 * x →
      (∀ n ∈ S, x ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * x) →
      ∑ n ∈ S, (n.divisors.card : ℝ) ^ C * perronEndpointCharge η (Real.log (a / n)) ≤
        K * (x * η + x ^ α) * (1 + Real.log x) ^ L := by
  let B := ⌈4 / α⌉₊
  let m := 2 ^ ((2 * B - 1) * C)
  let P := (2 : ℝ) ^ ((B - 1) * C + 1)
  let u := max 1 α
  have hu : 1 ≤ u := le_max_left _ _
  have hu0 : 0 < u := zero_lt_one.trans_le hu
  have hP : 0 < P := by dsimp [P]; positivity
  obtain ⟨hB, hscales⟩ := eventually_endpoint_scales α hα
  refine ⟨m + 1, 25 * P * u ^ m, by positivity, ?_⟩
  filter_upwards [hscales, eventually_ge_atTop (2 : ℝ)] with x hscale hx
  intro η a S hη hη1 ha ha4 hS
  let r := max (x * η) (x ^ α)
  let D := ⌊r⌋₊
  let V := 1 + Real.log x
  let W := x * η + x ^ α
  have hx0 : 0 < x := by linarith
  have hr : 0 < r := (mul_pos hx0 hη).trans_le (le_max_left _ _)
  have hV : 1 ≤ V := by dsimp [V]; linarith [Real.log_nonneg (by linarith : 1 ≤ x)]
  have hW : 0 < W := by dsimp [W]; positivity
  obtain ⟨hD, hheight, hlog, J, hJcover, hJ⟩ := hscale η hη hη1
  have hharm : (∑ j ∈ Icc 1 (min D (D ^ B)), (j : ℝ)⁻¹) ≤ u * V := by
    calc
      _ ≤ ∑ j ∈ Icc 1 D, (j : ℝ)⁻¹ := by
        apply sum_le_sum_of_subset_of_nonneg
        · exact Icc_subset_Icc_right (min_le_left _ _)
        · intros; positivity
      _ = (harmonic D : ℝ) := by
        simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
      _ ≤ 1 + Real.log D := harmonic_le_one_add_log D
      _ ≤ u * V := by change Real.log (D : ℝ) ≤ u * Real.log x at hlog; dsimp [V]; linarith
  let A := P * (u * V) ^ m
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hnpos (n : ℕ) (hn : n ∈ S) : 0 < n := by
    exact_mod_cast (hx0.trans_le (hS n hn).1)
  have hsize (n : ℕ) (hn : n ∈ S) : n ≤ D ^ B := by
    exact_mod_cast ((hS n hn).2.trans hheight : (n : ℝ) ≤ (D : ℝ) ^ B)
  have hmass (U : Finset ℕ) (hU : U ⊆ S) (y t : ℝ) (ht : r ≤ t)
      (hI : ∀ n ∈ U, y ≤ (n : ℝ) ∧ (n : ℝ) ≤ y + t) :
      ∑ n ∈ U, (n.divisors.card : ℝ) ^ C ≤ A * t := by
    have hDt : (D : ℝ) ≤ t := (Nat.floor_le hr.le).trans ht
    have hm := short_interval_divisor_moment_le (D := D) (B := B) (C := C)
      (N := D ^ B) hD hB hDt hI (fun n hn =>
        ⟨hnpos n (hU hn), hsize n (hU hn), hsize n (hU hn)⟩)
    calc
      _ ≤ P * t * (∑ j ∈ Icc 1 (min D (D ^ B)), (j : ℝ)⁻¹) ^ m := hm
      _ ≤ P * t * (u * V) ^ m :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀
          (sum_nonneg fun _ _ => by positivity) hharm _) (mul_nonneg hP.le (hr.le.trans ht))
      _ = A * t := by dsimp only [A]; ring
  have hcover (n : ℕ) (hn : n ∈ S) : |a - (n : ℝ)| ≤ (2 : ℝ)^J * r := by
    apply le_trans _ hJcover
    obtain ⟨hlo, hhi⟩ := hS n hn
    rw [abs_le]
    constructor <;> linarith
  have hs := perronEndpointCharge_sum_le S (fun n => (n.divisors.card : ℝ) ^ C)
    a r (4*x) η A J (by linarith) hr ha4 hη.le hA
    (fun n hn => ⟨hnpos n hn, by linarith [(hS n hn).2]⟩) (fun _ _ => by positivity) hmass hcover
  have hrW : r ≤ W := max_le (le_add_of_nonneg_right (Real.rpow_nonneg hx0.le α)) (by dsimp [W]; linarith [mul_pos hx0 hη])
  have hxη : x*η ≤ W := by dsimp [W]; linarith [Real.rpow_pos_of_pos hx0 α]
  have hπ : 1 ≤ Real.pi := by linarith [Real.pi_gt_three]
  have hcoeff : 2 * (4*x) * η / Real.pi ≤ 8 * W := by
    calc
      _ ≤ 2 * (4*x) * η :=
        div_le_self (by positivity) hπ
      _ ≤ _ := by linarith
  have hWmul : W ≤ W * V := by simpa using mul_le_mul_of_nonneg_left hV hW.le
  have hbracket : r + (2*(4*x)*η/Real.pi) * J ≤ 25 * W * V := by
    have hterm := mul_le_mul hcoeff hJ (Nat.cast_nonneg J) (by positivity : 0 ≤ 8*W)
    nlinarith only [hrW, hWmul, hterm]
  calc
    _ ≤ A * (r + (2*(4*x)*η/Real.pi) * J) := hs
    _ ≤ A * (25 * W * V) := mul_le_mul_of_nonneg_left hbracket hA
    _ = _ := by dsimp only [A, V, W]; rw [mul_pow, pow_succ]; ring

/-- The full endpoint estimate for every real scale x ≥ 2 and divisor exponent C ≥ 0. -/
theorem divisor_weighted_perron_endpoint (α C : ℝ) (hα : 0 < α) (hC : 0 ≤ C) :
    ∃ L : ℕ, ∃ K : ℝ, 0 < K ∧ ∀ (x η a : ℝ) (S : Finset ℕ),
      2 ≤ x → 0 < η → η ≤ 1 → x / 2 ≤ a → a ≤ 4 * x →
      (∀ n ∈ S, x ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * x) →
      ∑ n ∈ S, (n.divisors.card : ℝ) ^ C * perronEndpointCharge η (Real.log (a / n)) ≤
        K * (x * η + x ^ α) * (1 + Real.log x) ^ L := by
  obtain ⟨L, K, hK, hev⟩ := eventually_divisor_weighted_perron_endpoint α hα ⌈C⌉₊
  exact ⟨L, uniform_endpoint_of_eventual_ceiling α C hα hC L K hK hev⟩

/-- Finite damped Perron inversion for complex coefficients on a positive
integer support, including the right endpoint of the interval. -/
theorem weighted_dampedPerronInterval_error (S : Finset ℕ) (c : ℕ → ℂ) (a b η T : ℝ)
    (ha : 0 < a) (hab : a ≤ b) (hη : 0 < η) (hT : 0 ≤ T)
    (hS : ∀ n ∈ S, 0 < n) :
    ‖(∑ n ∈ S.filter (fun n : ℕ => a < (n : ℝ) ∧ (n : ℝ) ≤ b), c n) -
      ∑ n ∈ S, (Andrica.dampedPerronInterval η T (Real.log (a/n)) (Real.log (b/n)) : ℂ) * c n‖ ≤
      (∑ n ∈ S, ‖c n‖ * (Andrica.perronEndpointCharge η (Real.log (a/n)) +
        Andrica.perronEndpointCharge η (Real.log (b/n)))) +
      Real.log (b/a) * Real.exp (-η*T) / (Real.pi*η) * ∑ n ∈ S, ‖c n‖ := by
  classical
  let P := fun n : ℕ => a < (n : ℝ) ∧ (n : ℝ) ≤ b
  let step := fun n : ℕ => if P n then (1 : ℝ) else 0
  let u := fun n : ℕ => Real.log (a/n)
  let v := fun n : ℕ => Real.log (b/n)
  let F := fun n : ℕ => Andrica.dampedPerronInterval η T (u n) (v n)
  let E := fun n : ℕ => Andrica.perronEndpointCharge η (u n) + Andrica.perronEndpointCharge η (v n)
  let R := Real.log (b/a) * Real.exp (-η*T) / (Real.pi*η)
  have hb := ha.trans_le hab
  have hpoint (n : ℕ) (hn : n ∈ S) : |step n - F n| ≤ E n + R := by
    have hn' : 0 < (n : ℝ) := by exact_mod_cast hS n hn
    have hup : u n < 0 ↔ a < (n : ℝ) :=
      (Real.log_neg_iff (div_pos ha hn')).trans (div_lt_one hn')
    have hvp : 0 ≤ v n ↔ (n : ℝ) ≤ b :=
      (Real.log_nonneg_iff (div_pos hb hn')).trans (one_le_div hn')
    have huv : u n ≤ v n :=
      Real.log_le_log (div_pos ha hn') (div_le_div_of_nonneg_right hab hn'.le)
    have hwidth : v n - u n = Real.log (b/a) := by
      dsimp [u, v]
      rw [Real.log_div hb.ne' hn'.ne', Real.log_div ha.ne' hn'.ne', Real.log_div hb.ne' ha.ne']
      ring
    simpa only [step, P, F, E, R, hup, hvp, hwidth] using
      Andrica.dampedPerronInterval_error η T (u n) (v n) hη hT huv
  have hfilter : (∑ n ∈ S.filter P, c n) = ∑ n ∈ S, (step n : ℂ) * c n := by
    rw [Finset.sum_filter]
    apply sum_congr rfl
    intro n _
    change (if P n then c n else 0) = (step n : ℂ) * c n
    by_cases h : P n
    · simp only [step, ite_eq_left h, Complex.ofReal_one, one_mul]
    · simp only [step, ite_eq_right h, Complex.ofReal_zero, zero_mul]
  change ‖(∑ n ∈ S.filter P, c n) - ∑ n ∈ S, (F n : ℂ) * c n‖ ≤
    (∑ n ∈ S, ‖c n‖ * E n) + R * ∑ n ∈ S, ‖c n‖
  rw [hfilter, ← sum_sub_distrib]
  calc
    _ ≤ ∑ n ∈ S, ‖(step n : ℂ) * c n - (F n : ℂ) * c n‖ := norm_sum_le ..
    _ ≤ ∑ n ∈ S, (‖c n‖ * E n + R * ‖c n‖) := by
      apply sum_le_sum
      intro n hn
      rw [← sub_mul, ← Complex.ofReal_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_right (hpoint n hn) (norm_nonneg _)).trans_eq (by ring)
    _ = _ := by rw [sum_add_distrib, mul_sum]

end Andrica
