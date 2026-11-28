import Andrica.SelbergWeightsAndQuadraticForm
import Mathlib.NumberTheory.EulerProduct.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Task `A2_01c` — `q`-Smooth Selberg `Λ²` Upper-Bound Sieve & 3-Regime `J_q(R)` Lower Bounds

Isolated Neon proof task (`Andrica/Tasks/A2_01c_CoprimeSelbergUpperBound.lean`).
Read `Andrica/SelbergWeightsAndQuadraticForm.lean` (`T126`) first!

Generalizes `T126` (`selbergSumJ`, `selbergWeight`) from all squarefree `d ≤ R` to squarefree
`d ≤ R` supported strictly on `q.primesBelow` (`∀ p ∈ d.primeFactors, p < q`), needed to bound
the inner sifted sets `S(A_q, q)` in the 1-step Buchstab linear lower-bound sieve (`A2_02`):
1. `selbergSmoothSet q R`: `(Finset.Icc 1 R).filter (fun d ↦ Squarefree d ∧ ∀ p ∈ d.primeFactors, p < q)`.
2. `selbergSmoothSumJ q R`: `∑ r ∈ selbergSmoothSet q R, 1 / (Nat.totient r : ℝ)`.
3. `selbergSmoothWeight q R d`: exact optimal Selberg `Λ²` weight supported on `selbergSmoothSet q R`.
4. `selbergSmoothWeight_properties_and_quad_form` (`A2_01c.1`):
   - `1 ≤ selbergSmoothSumJ q R` (for `1 ≤ R`),
   - `selbergSmoothWeight q R 1 = 1`, support `⊆ selbergSmoothSet q R`, `|λ_d| ≤ 1`,
   - exact diagonalization `∑ d₁, ∑ d₂, λ d₁ * λ d₂ / lcm d₁ d₂ = 1 / selbergSmoothSumJ q R`.
5. `siftedCount_le_selbergSmooth` (`A2_01c.2`):
   For any `A : Finset ℕ` (`∀ m ∈ A, 0 < m`), `X > 0`, `1 ≤ R`, `2 ≤ q`:
   if `∀ d ∈ selbergSmoothSet q R, ∀ d' ∈ selbergSmoothSet q R, |((A.filter (Nat.lcm d d' ∣ ·)).card : ℝ) - X / (Nat.lcm d d' : ℝ)| ≤ E`,
   then `((A.filter (fun m ↦ ∀ p ∈ q.primesBelow, ¬ p ∣ m)).card : ℝ) ≤ X / selbergSmoothSumJ q R + E * (R : ℝ) ^ 2`!
6. `selbergSmoothSumJ_lower_bounds` (`A2_01c.3` — 3-Regime Lower Bounds on `J_q(R)`):
   - **Regime 1 (`R < q`)**: `Real.log (R : ℝ) ≤ selbergSmoothSumJ q R` (`selbergSmoothSet q R = (Icc 1 R).filter Squarefree`, directly `selbergSumJ_ge_one_and_log_le`!).
   - **Regime 2 (`q ≤ R`, `R < q ^ 2`)**: `selbergSumJ R - ∑ p ∈ (Finset.Icc q R).filter Nat.Prime, (1 / ((p : ℝ) - 1)) * selbergSumJ (R / p) ≤ selbergSmoothSumJ q R`!
     *(Every squarefree `r ≤ R` with a prime factor `p ≥ q` has `r / p < q` since `R < q^2`, so `r` has a UNIQUE prime factor `p ≥ q`!)*
   - **Regime 3 (Rankin tail bound for arbitrary `c > 0`, `1 ≤ R`, `2 ≤ q`)**:
     `(∏ p ∈ q.primesBelow, (1 - 1 / (p : ℝ)))⁻¹ - (R : ℝ) ^ (-c) * (∏ p ∈ q.primesBelow, (1 + (p : ℝ) ^ c / ((p : ℝ) - 1))) ≤ selbergSmoothSumJ q R`!
     *(Because `∏_{p < q} (1 - 1/p)⁻¹ = ∏_{p < q} (1 + 1/(p-1)) = ∑_{d ∣ P(q)} 1/φ(d)`, and every squarefree `q`-smooth `d > R` satisfies `1 ≤ (d / R)^c`, so the tail `∑_{d ∣ P(q), d > R} 1/φ(d) ≤ R^{-c} ∑_{d ∣ P(q)} d^c / φ(d) = R^{-c} ∏_{p < q} (1 + p^c / (p - 1))`!)*

Do NOT edit any other file. Keep every `def` and `theorem` signature below byte-for-byte identical.
No `sorry`, no `axiom`, no `native_decide`.
-/

namespace Andrica

open Finset ArithmeticFunction

/-- Squarefree `q`-smooth moduli in `[1, R]`. -/
def selbergSmoothSet (q R : ℕ) : Finset ℕ :=
  (Finset.Icc 1 R).filter (fun d ↦ Squarefree d ∧ ∀ p ∈ d.primeFactors, p < q)

/-- Smooth Selberg normalization sum `J_q(R) = ∑_{d ≤ R, μ²(d)=1, p|d ⇒ p<q} 1/φ(d)`. -/
noncomputable def selbergSmoothSumJ (q R : ℕ) : ℝ :=
  ∑ r ∈ selbergSmoothSet q R, 1 / (Nat.totient r : ℝ)

/-- Optimal `q`-smooth Selberg `Λ²` weight `λ_d`. -/
noncomputable def selbergSmoothWeight (q R d : ℕ) : ℝ :=
  if d ∈ selbergSmoothSet q R then
    (ArithmeticFunction.moebius d : ℝ) * ((d : ℝ) / (Nat.totient d : ℝ)) *
      (∑ m ∈ (Finset.Icc 1 (R / d)).filter
          (fun m ↦ Squarefree m ∧ Nat.Coprime m d ∧ ∀ p ∈ m.primeFactors, p < q),
        1 / (Nat.totient m : ℝ)) / selbergSmoothSumJ q R
  else 0

private lemma mem_selbergSmoothSet {q R d : ℕ} :
    d ∈ selbergSmoothSet q R ↔ 1 ≤ d ∧ d ≤ R ∧ Squarefree d ∧ ∀ p ∈ d.primeFactors, p < q := by
  simp only [selbergSmoothSet, Finset.mem_filter, Finset.mem_Icc, and_assoc]

private lemma one_mem_selbergSmoothSet {q R : ℕ} (hR : 1 ≤ R) : 1 ∈ selbergSmoothSet q R := by
  rw [mem_selbergSmoothSet]
  refine ⟨le_rfl, hR, squarefree_one, ?_⟩
  simp

private lemma smooth_of_dvd {q d n : ℕ} (hd : d ∣ n) (hn : n ≠ 0)
    (hs : ∀ p ∈ n.primeFactors, p < q) : ∀ p ∈ d.primeFactors, p < q := by
  intro p hp
  have hp_mem := Nat.mem_primeFactors.mp hp
  exact hs p (Nat.mem_primeFactors.mpr ⟨hp_mem.1, hp_mem.2.1.trans hd, hn⟩)

private lemma smooth_mul {q a b : ℕ} (ha : ∀ p ∈ a.primeFactors, p < q)
    (hb : ∀ p ∈ b.primeFactors, p < q) : ∀ p ∈ (a * b).primeFactors, p < q := by
  intro p hp
  have hp_mem := Nat.mem_primeFactors.mp hp
  have hab0 := hp_mem.2.2
  have ha0 : a ≠ 0 := left_ne_zero_of_mul hab0
  have hb0 : b ≠ 0 := right_ne_zero_of_mul hab0
  rcases hp_mem.1.dvd_mul.mp hp_mem.2.1 with hpa | hpb
  · exact ha p (Nat.mem_primeFactors.mpr ⟨hp_mem.1, hpa, ha0⟩)
  · exact hb p (Nat.mem_primeFactors.mpr ⟨hp_mem.1, hpb, hb0⟩)

private lemma div_totient_eq_sum_divisors_inv_totient_smooth {d : ℕ} (hd : Squarefree d) :
    (d : ℝ) / (Nat.totient d : ℝ) = ∑ g ∈ d.divisors, 1 / (Nat.totient g : ℝ) := by
  induction d using Nat.recOnPosPrimePosCoprime with
  | prime_pow p n hp hn =>
    have hn1 : n = 1 := by
      by_contra h
      have : p * p ∣ p ^ n := by
        rw [← pow_two]
        exact pow_dvd_pow p (by omega)
      exact hp.not_isUnit (hd p this)
    subst hn1
    rw [pow_one, hp.divisors, Finset.sum_pair hp.ne_one.symm, Nat.totient_one,
      Nat.totient_prime hp]
    have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
    have hp1_ne : (p : ℝ) - 1 ≠ 0 := by
      have : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
      linarith
    have hcast : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
      rw [Nat.cast_sub hp.one_le, Nat.cast_one]
    rw [hcast]
    field_simp
    ring
  | zero => exact absurd hd not_squarefree_zero
  | one => simp
  | coprime a b ha hb hab iha ihb =>
    have ha_sq := Squarefree.of_mul_left hd
    have hb_sq := Squarefree.of_mul_right hd
    rw [Nat.totient_mul hab, Nat.cast_mul, Nat.cast_mul, ← div_mul_div_comm,
      iha ha_sq, ihb hb_sq, Finset.sum_mul_sum, ← Finset.sum_product']
    refine Finset.sum_bij (fun p _ ↦ p.1 * p.2) ?_ ?_ ?_ ?_
    · intro p hp
      have hp_mem := Finset.mem_product.mp hp
      exact Nat.mem_divisors.mpr ⟨Nat.mul_dvd_mul
        (Nat.dvd_of_mem_divisors hp_mem.1) (Nat.dvd_of_mem_divisors hp_mem.2),
        (Nat.mul_pos (by omega) (by omega)).ne'⟩
    · intro p₁ hp₁ p₂ hp₂ hmul
      exact hab.mul_injOn_divisors hp₁ hp₂ hmul
    · intro g hg
      obtain ⟨g₁, g₂, hg₁, hg₂, rfl⟩ := Nat.dvd_mul.mp (Nat.dvd_of_mem_divisors hg)
      exact ⟨(g₁, g₂), Finset.mem_product.mpr
        ⟨Nat.mem_divisors.mpr ⟨hg₁, (by omega)⟩, Nat.mem_divisors.mpr ⟨hg₂, (by omega)⟩⟩, rfl⟩
    · intro p hp
      have hp_mem := Finset.mem_product.mp hp
      have hcop : Nat.Coprime p.1 p.2 :=
        (hab.coprime_dvd_left (Nat.dvd_of_mem_divisors hp_mem.1)).coprime_dvd_right
          (Nat.dvd_of_mem_divisors hp_mem.2)
      rw [Nat.totient_mul hcop, Nat.cast_mul]
      ring

private lemma sum_selbergSmoothWeight_div_eq_of_mem {q R r : ℕ}
    (hr : r ∈ selbergSmoothSet q R) :
    ∑ a ∈ selbergSmoothSet q R,
      (if r ∣ a then selbergSmoothWeight q R a / (a : ℝ) else 0) =
      (ArithmeticFunction.moebius r : ℝ) / (selbergSmoothSumJ q R * (Nat.totient r : ℝ)) := by
  rw [mem_selbergSmoothSet] at hr
  rcases hr with ⟨hr1, hrR, hr_sq, hr_sm⟩
  have hr_pos : 0 < r := by omega
  have h1_mem : 1 ∈ selbergSmoothSet q R := one_mem_selbergSmoothSet (hr1.trans hrR)
  have hJ_pos : 0 < selbergSmoothSumJ q R := by
    have hle := Finset.single_le_sum
      (f := fun s ↦ 1 / (Nat.totient s : ℝ)) (fun _ _ ↦ by positivity) h1_mem
    simp only [Nat.totient_one, Nat.cast_one, div_one] at hle
    rw [selbergSmoothSumJ]
    linarith
  set S : Finset ℕ := selbergSmoothSet q R
  set K_r : Finset ℕ := (Finset.Icc 1 (R / r)).filter
    (fun k ↦ Squarefree k ∧ Nat.Coprime k r ∧ ∀ p ∈ k.primeFactors, p < q)
  have h1 :
      ∑ a ∈ S, (if r ∣ a then selbergSmoothWeight q R a / (a : ℝ) else 0) =
        ∑ a ∈ S.filter (r ∣ ·), selbergSmoothWeight q R a / (a : ℝ) := by
    rw [← Finset.sum_filter]
  have h2 :
      ∑ a ∈ S.filter (r ∣ ·), selbergSmoothWeight q R a / (a : ℝ) =
        ∑ k ∈ K_r, selbergSmoothWeight q R (r * k) / ((r * k : ℕ) : ℝ) := by
    refine (Finset.sum_bij (fun k _ ↦ r * k) ?_ ?_ ?_ (fun _ _ ↦ rfl)).symm
    · intro k hk
      have hk_filt := Finset.mem_filter.mp hk
      have hk_icc := Finset.mem_Icc.mp hk_filt.1
      refine Finset.mem_filter.mpr ⟨mem_selbergSmoothSet.mpr ⟨?_, ?_, ?_, ?_⟩, dvd_mul_right r k⟩
      · exact Nat.mul_pos hr_pos hk_icc.1
      · exact (Nat.mul_le_mul_left r hk_icc.2).trans (Nat.mul_div_le R r)
      · exact Nat.squarefree_mul_iff.mpr ⟨hk_filt.2.2.1.symm, hr_sq, hk_filt.2.1⟩
      · exact smooth_mul hr_sm hk_filt.2.2.2
    · intro k₁ _ k₂ _ hmul
      exact Nat.eq_of_mul_eq_mul_left hr_pos hmul
    · intro a ha
      have ha_filt := Finset.mem_filter.mp ha
      have ha_S := mem_selbergSmoothSet.mp ha_filt.1
      have hdvd : r ∣ a := ha_filt.2
      have ha_pos : 0 < a := by omega
      have hdiv_pos : 0 < a / r := Nat.div_pos (Nat.le_of_dvd ha_pos hdvd) hr_pos
      have hmul_eq : r * (a / r) = a := Nat.mul_div_cancel' hdvd
      have hrk_sq : Squarefree (r * (a / r)) := by rw [hmul_eq]; exact ha_S.2.2.1
      refine ⟨a / r, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hdiv_pos, ?_⟩, ?_, ?_, ?_⟩, hmul_eq⟩
      · exact Nat.div_le_div_right ha_S.2.1
      · exact hrk_sq.squarefree_of_dvd (dvd_mul_left (a / r) r)
      · exact (Nat.coprime_of_squarefree_mul hrk_sq).symm
      · exact smooth_of_dvd (Nat.div_dvd_of_dvd hdvd) ha_pos.ne' ha_S.2.2.2
  have h3 :
      ∑ k ∈ K_r, selbergSmoothWeight q R (r * k) / ((r * k : ℕ) : ℝ) =
        ((ArithmeticFunction.moebius r : ℝ) / selbergSmoothSumJ q R) *
          ∑ k ∈ K_r, ∑ m ∈ (Finset.Icc 1 ((R / r) / k)).filter
              (fun m ↦ Squarefree m ∧ Nat.Coprime m (r * k) ∧ ∀ p ∈ m.primeFactors, p < q),
            (ArithmeticFunction.moebius k : ℝ) / (Nat.totient (r * k * m) : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_filt := Finset.mem_filter.mp hk
    have hk_icc := Finset.mem_Icc.mp hk_filt.1
    have hk_pos : 0 < k := by omega
    have hk_sq : Squarefree k := hk_filt.2.1
    have hcop_kr : Nat.Coprime k r := hk_filt.2.2.1
    have hk_sm : ∀ p ∈ k.primeFactors, p < q := hk_filt.2.2.2
    have hrk_mem : r * k ∈ S := by
      refine mem_selbergSmoothSet.mpr ⟨Nat.mul_pos hr_pos hk_pos, ?_, ?_, ?_⟩
      · exact (Nat.mul_le_mul_left r hk_icc.2).trans (Nat.mul_div_le R r)
      · exact Nat.squarefree_mul_iff.mpr ⟨hcop_kr.symm, hr_sq, hk_sq⟩
      · exact smooth_mul hr_sm hk_sm
    have hμ_rk : ArithmeticFunction.moebius (r * k) =
        ArithmeticFunction.moebius r * ArithmeticFunction.moebius k :=
      ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop_kr.symm
    have hrk_ne : ((r * k : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (Nat.mul_pos hr_pos hk_pos).ne'
    have hφ_rk_ne : (Nat.totient (r * k) : ℝ) ≠ 0 :=
      by exact_mod_cast (Nat.totient_pos.mpr (Nat.mul_pos hr_pos hk_pos)).ne'
    rw [selbergSmoothWeight, ite_eq_left hrk_mem, hμ_rk, Int.cast_mul, Nat.div_div_eq_div_mul]
    rw [Finset.mul_sum, Finset.sum_div, Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hm_filt := Finset.mem_filter.mp hm
    have hm_pos : 0 < m := (Finset.mem_Icc.mp hm_filt.1).1
    have hcop_mrk : Nat.Coprime m (r * k) := hm_filt.2.2.1
    have hφ_m_ne : (Nat.totient m : ℝ) ≠ 0 :=
      by exact_mod_cast (Nat.totient_pos.mpr hm_pos).ne'
    have hφ_rkm : (Nat.totient (r * k * m) : ℝ) =
        (Nat.totient (r * k) : ℝ) * (Nat.totient m : ℝ) := by
      exact_mod_cast Nat.totient_mul hcop_mrk.symm
    rw [hφ_rkm]
    push_cast
    field_simp [hrk_ne, hφ_rk_ne, hφ_m_ne, hJ_pos.ne']
  have h4 :
      ∑ k ∈ K_r, ∑ m ∈ (Finset.Icc 1 ((R / r) / k)).filter
          (fun m ↦ Squarefree m ∧ Nat.Coprime m (r * k) ∧ ∀ p ∈ m.primeFactors, p < q),
        (ArithmeticFunction.moebius k : ℝ) / (Nat.totient (r * k * m) : ℝ) =
        ∑ n ∈ K_r, ∑ k ∈ n.divisors,
          (ArithmeticFunction.moebius k : ℝ) / (Nat.totient (r * n) : ℝ) := by
    trans ∑ p ∈ K_r.sigma (fun k ↦ (Finset.Icc 1 ((R / r) / k)).filter
          (fun m ↦ Squarefree m ∧ Nat.Coprime m (r * k) ∧ ∀ p ∈ m.primeFactors, p < q)),
        (ArithmeticFunction.moebius p.1 : ℝ) / (Nat.totient (r * p.1 * p.2) : ℝ)
    · exact Finset.sum_sigma' K_r _
        (fun k m ↦ (ArithmeticFunction.moebius k : ℝ) / (Nat.totient (r * k * m) : ℝ))
    trans ∑ u ∈ K_r.sigma Nat.divisors,
        (ArithmeticFunction.moebius u.2 : ℝ) / (Nat.totient (r * u.1) : ℝ)
    swap
    · exact (Finset.sum_sigma' K_r Nat.divisors
        (fun n k ↦ (ArithmeticFunction.moebius k : ℝ) / (Nat.totient (r * n) : ℝ))).symm
    refine Finset.sum_bij (fun p _ ↦ ⟨p.1 * p.2, p.1⟩) ?_ ?_ ?_ ?_
    · intro p hp
      have hp_mem := Finset.mem_sigma.mp hp
      have hk_filt := Finset.mem_filter.mp hp_mem.1
      have hk_icc := Finset.mem_Icc.mp hk_filt.1
      have hm_filt := Finset.mem_filter.mp hp_mem.2
      have hm_icc := Finset.mem_Icc.mp hm_filt.1
      have hprod_pos : 0 < p.1 * p.2 := Nat.mul_pos hk_icc.1 hm_icc.1
      have hcop_mrk : Nat.Coprime p.2 (r * p.1) := hm_filt.2.2.1
      have hcop_mr : Nat.Coprime p.2 r := hcop_mrk.coprime_dvd_right (dvd_mul_right r p.1)
      have hcop_mk : Nat.Coprime p.2 p.1 := hcop_mrk.coprime_dvd_right (dvd_mul_left p.1 r)
      refine Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hprod_pos, ?_⟩,
        ?_, ?_, ?_⟩, Nat.mem_divisors.mpr ⟨dvd_mul_right p.1 p.2, hprod_pos.ne'⟩⟩
      · exact (Nat.mul_le_mul_left p.1 hm_icc.2).trans (Nat.mul_div_le (R / r) p.1)
      · exact Nat.squarefree_mul_iff.mpr ⟨hcop_mk.symm, hk_filt.2.1, hm_filt.2.1⟩
      · exact Nat.Coprime.mul_left hk_filt.2.2.1 hcop_mr
      · exact smooth_mul hk_filt.2.2.2 hm_filt.2.2.2
    · intro p₁ hp₁ p₂ hp₂ hp
      have hfst : p₁.1 * p₁.2 = p₂.1 * p₂.2 := congr_arg Sigma.fst hp
      have hsnd : p₁.1 = p₂.1 := congr_arg Sigma.snd hp
      rcases p₁ with ⟨k₁, m₁⟩
      rcases p₂ with ⟨k₂, m₂⟩
      dsimp at hfst hsnd
      subst hsnd
      have hk_pos : 0 < k₁ := by
        have hk_mem := (Finset.mem_sigma.mp hp₁).1
        exact (Finset.mem_Icc.mp (Finset.mem_filter.mp hk_mem).1).1
      have hm : m₁ = m₂ := Nat.eq_of_mul_eq_mul_left hk_pos hfst
      subst hm
      rfl
    · intro u hu
      have hu_mem := Finset.mem_sigma.mp hu
      have hn_filt := Finset.mem_filter.mp hu_mem.1
      have hn_icc := Finset.mem_Icc.mp hn_filt.1
      have hn_pos : 0 < u.1 := hn_icc.1
      have hk_dvd : u.2 ∣ u.1 := Nat.dvd_of_mem_divisors hu_mem.2
      have hk_pos : 0 < u.2 := Nat.pos_of_mem_divisors hu_mem.2
      have hk_le : u.2 ≤ u.1 := Nat.le_of_dvd hn_pos hk_dvd
      have hm_pos : 0 < u.1 / u.2 := Nat.div_pos hk_le hk_pos
      have hm_le : u.1 / u.2 ≤ (R / r) / u.2 := Nat.div_le_div_right hn_icc.2
      have hn_sq : Squarefree u.1 := hn_filt.2.1
      have hcop_nr : Nat.Coprime u.1 r := hn_filt.2.2.1
      have hn_sm : ∀ p ∈ u.1.primeFactors, p < q := hn_filt.2.2.2
      have hmul_eq : u.2 * (u.1 / u.2) = u.1 := Nat.mul_div_cancel' hk_dvd
      have hkm_sq : Squarefree (u.2 * (u.1 / u.2)) := by rw [hmul_eq]; exact hn_sq
      have hcop_km : Nat.Coprime u.2 (u.1 / u.2) := Nat.coprime_of_squarefree_mul hkm_sq
      have hm_dvd_n : u.1 / u.2 ∣ u.1 := Nat.div_dvd_of_dvd hk_dvd
      have hcop_mr : Nat.Coprime (u.1 / u.2) r := hcop_nr.coprime_dvd_left hm_dvd_n
      have hcop_kr : Nat.Coprime u.2 r := hcop_nr.coprime_dvd_left hk_dvd
      refine ⟨⟨u.2, u.1 / u.2⟩, Finset.mem_sigma.mpr ⟨?_, ?_⟩, ?_⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hk_pos, hk_le.trans hn_icc.2⟩,
          hn_sq.squarefree_of_dvd hk_dvd, hcop_kr, smooth_of_dvd hk_dvd hn_pos.ne' hn_sm⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm_pos, hm_le⟩,
          hn_sq.squarefree_of_dvd hm_dvd_n, Nat.Coprime.mul_right hcop_mr hcop_km.symm,
          smooth_of_dvd hm_dvd_n hn_pos.ne' hn_sm⟩
      · ext
        · exact hmul_eq
        · rfl
    · intro p _
      simp [mul_assoc]
  have h5 :
      ∑ n ∈ K_r, ∑ k ∈ n.divisors,
        (ArithmeticFunction.moebius k : ℝ) / (Nat.totient (r * n) : ℝ) =
        1 / (Nat.totient r : ℝ) := by
    have h1_Kr : 1 ∈ K_r := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, Nat.div_pos hrR hr_pos⟩,
        squarefree_one, Nat.coprime_one_left r, ?_⟩
      simp
    have hsingle :
        ∑ n ∈ K_r, ∑ k ∈ n.divisors,
          (ArithmeticFunction.moebius k : ℝ) / (Nat.totient (r * n) : ℝ) =
          ∑ k ∈ (1 : ℕ).divisors,
            (ArithmeticFunction.moebius k : ℝ) / (Nat.totient (r * 1) : ℝ) := by
      refine Finset.sum_eq_single_of_mem 1 h1_Kr fun n _ hn1 ↦ ?_
      rw [← Finset.sum_div]
      have hmu_sum : ∑ k ∈ n.divisors, ArithmeticFunction.moebius k = 0 := by
        rw [← ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.moebius_mul_coe_zeta,
          ArithmeticFunction.one_apply, ite_eq_right hn1]
      have hmu_real : ∑ k ∈ n.divisors, (ArithmeticFunction.moebius k : ℝ) = 0 := by
        exact_mod_cast hmu_sum
      rw [hmu_real, zero_div]
    rw [hsingle]
    simp
  rw [h1, h2, h3, h4, h5]
  ring

/-- **A2_01c.1 (`q`-Smooth Selberg Weights & Exact Quadratic-Form Diagonalization)**:
For `1 ≤ R`, `1 ≤ J_q(R)`, `λ_1 = 1`, `|λ_d| ≤ 1`, and `∑_{d₁, d₂} λ_{d₁} λ_{d₂} / lcm(d₁, d₂) = 1 / J_q(R)`. -/
theorem selbergSmoothWeight_properties_and_quad_form {q R : ℕ} (hR : 1 ≤ R) :
    1 ≤ selbergSmoothSumJ q R ∧
    selbergSmoothWeight q R 1 = 1 ∧
    (∀ d : ℕ, |selbergSmoothWeight q R d| ≤ 1) ∧
    (∑ d₁ ∈ selbergSmoothSet q R, ∑ d₂ ∈ selbergSmoothSet q R,
      selbergSmoothWeight q R d₁ * selbergSmoothWeight q R d₂ / (Nat.lcm d₁ d₂ : ℝ)) =
      1 / selbergSmoothSumJ q R := by
  have h1_mem : 1 ∈ selbergSmoothSet q R := one_mem_selbergSmoothSet hR
  have hge1 : 1 ≤ selbergSmoothSumJ q R := by
    have hle := Finset.single_le_sum
      (f := fun r ↦ 1 / (Nat.totient r : ℝ)) (fun _ _ ↦ by positivity) h1_mem
    simp only [Nat.totient_one, Nat.cast_one, div_one] at hle
    exact hle
  have hJ_pos : 0 < selbergSmoothSumJ q R := by linarith
  have hone : selbergSmoothWeight q R 1 = 1 := by
    rw [selbergSmoothWeight, ite_eq_left h1_mem]
    simp only [ArithmeticFunction.moebius_apply_one, Int.cast_one, Nat.cast_one, Nat.totient_one,
      div_one, one_mul, Nat.div_one, Nat.coprime_one_right_eq_true, true_and]
    change selbergSmoothSumJ q R / selbergSmoothSumJ q R = 1
    exact div_self hJ_pos.ne'
  have hbound : ∀ d : ℕ, |selbergSmoothWeight q R d| ≤ 1 := by
    intro d
    by_cases hd_mem : d ∈ selbergSmoothSet q R
    · rw [mem_selbergSmoothSet] at hd_mem
      rcases hd_mem with ⟨hd1, hdR, hd_sq, hd_sm⟩
      have hd_mem' : d ∈ selbergSmoothSet q R :=
        mem_selbergSmoothSet.mpr ⟨hd1, hdR, hd_sq, hd_sm⟩
      set M_d : Finset ℕ := (Finset.Icc 1 (R / d)).filter
        (fun m ↦ Squarefree m ∧ Nat.Coprime m d ∧ ∀ p ∈ m.primeFactors, p < q)
      have hprod_le :
          ((d : ℝ) / (Nat.totient d : ℝ)) * (∑ m ∈ M_d, 1 / (Nat.totient m : ℝ)) ≤
            selbergSmoothSumJ q R := by
        rw [div_totient_eq_sum_divisors_inv_totient_smooth hd_sq, Finset.sum_mul_sum,
          ← Finset.sum_product']
        have hrewrite :
            ∑ x ∈ d.divisors ×ˢ M_d,
              (1 / (Nat.totient x.1 : ℝ)) * (1 / (Nat.totient x.2 : ℝ)) =
              ∑ x ∈ d.divisors ×ˢ M_d, 1 / (Nat.totient (x.1 * x.2) : ℝ) := by
          refine Finset.sum_congr rfl fun x hx ↦ ?_
          have hx_mem := Finset.mem_product.mp hx
          have hxg : x.1 ∣ d := Nat.dvd_of_mem_divisors hx_mem.1
          have hxm : Nat.Coprime x.2 d := (Finset.mem_filter.mp hx_mem.2).2.2.1
          have hcop : Nat.Coprime x.1 x.2 := hxm.symm.coprime_dvd_left hxg
          rw [Nat.totient_mul hcop, Nat.cast_mul]
          ring
        rw [hrewrite]
        have hinj : ∀ x₁ ∈ d.divisors ×ˢ M_d, ∀ x₂ ∈ d.divisors ×ˢ M_d,
            x₁.1 * x₁.2 = x₂.1 * x₂.2 → x₁ = x₂ := by
          have hgcd : ∀ x ∈ d.divisors ×ˢ M_d, Nat.gcd (x.1 * x.2) d = x.1 := by
            intro x hx
            have hx_mem := Finset.mem_product.mp hx
            obtain ⟨k, hk⟩ := Nat.dvd_of_mem_divisors hx_mem.1
            have hxm : Nat.Coprime x.2 d := (Finset.mem_filter.mp hx_mem.2).2.2.1
            have hcop_km : Nat.Coprime x.2 k :=
              hxm.coprime_dvd_right ⟨x.1, by rw [hk, mul_comm]⟩
            calc
              Nat.gcd (x.1 * x.2) d = Nat.gcd (x.1 * x.2) (x.1 * k) := by rw [hk]
              _ = x.1 * Nat.gcd x.2 k := Nat.gcd_mul_left x.1 x.2 k
              _ = x.1 * 1 := by rw [hcop_km.gcd_eq_one]
              _ = x.1 := mul_one x.1
          intro x₁ hx₁ x₂ hx₂ hmul
          have hg12 : x₁.1 = x₂.1 := by
            rw [← hgcd x₁ hx₁, ← hgcd x₂ hx₂, hmul]
          have hx1_pos : 0 < x₁.1 := Nat.pos_of_mem_divisors (Finset.mem_product.mp hx₁).1
          have hm12 : x₁.2 = x₂.2 := by
            rw [hg12] at hmul
            exact Nat.eq_of_mul_eq_mul_left (hg12 ▸ hx1_pos) hmul
          exact Prod.ext hg12 hm12
        have hsub :
            (d.divisors ×ˢ M_d).image (fun x : ℕ × ℕ ↦ x.1 * x.2) ⊆ selbergSmoothSet q R := by
          intro n hn
          obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hn
          have hx_mem := Finset.mem_product.mp hx
          have hx1_pos : 0 < x.1 := Nat.pos_of_mem_divisors hx_mem.1
          have hx1_dvd : x.1 ∣ d := Nat.dvd_of_mem_divisors hx_mem.1
          have hx1_le : x.1 ≤ d := Nat.le_of_dvd (by omega) hx1_dvd
          have hx2_filt := Finset.mem_filter.mp hx_mem.2
          have hx2_icc := Finset.mem_Icc.mp hx2_filt.1
          have hx2_sq : Squarefree x.2 := hx2_filt.2.1
          have hxm : Nat.Coprime x.2 d := hx2_filt.2.2.1
          have hcop : Nat.Coprime x.1 x.2 := hxm.symm.coprime_dvd_left hx1_dvd
          refine mem_selbergSmoothSet.mpr ⟨Nat.mul_pos hx1_pos hx2_icc.1, ?_, ?_, ?_⟩
          · exact (Nat.mul_le_mul hx1_le hx2_icc.2).trans (Nat.mul_div_le R d)
          · exact Nat.squarefree_mul_iff.mpr ⟨hcop, hd_sq.squarefree_of_dvd hx1_dvd, hx2_sq⟩
          · exact smooth_mul (smooth_of_dvd hx1_dvd (by omega) hd_sm) hx2_filt.2.2.2
        rw [← Finset.sum_image (f := fun n ↦ 1 / (Nat.totient n : ℝ)) hinj]
        exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
      rw [selbergSmoothWeight, ite_eq_left hd_mem']
      set T := ∑ m ∈ M_d, 1 / (Nat.totient m : ℝ)
      have hT_nonneg : 0 ≤ T := Finset.sum_nonneg fun _ _ ↦ by positivity
      have hfact :
          (ArithmeticFunction.moebius d : ℝ) * ((d : ℝ) / (Nat.totient d : ℝ)) * T /
              selbergSmoothSumJ q R =
            (ArithmeticFunction.moebius d : ℝ) *
              (((d : ℝ) / (Nat.totient d : ℝ) * T) / selbergSmoothSumJ q R) := by
        ring
      rw [hfact, abs_mul]
      have hμ : |(ArithmeticFunction.moebius d : ℝ)| ≤ 1 := by
        exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := d))
      have hratio_nonneg : 0 ≤ ((d : ℝ) / (Nat.totient d : ℝ) * T) / selbergSmoothSumJ q R :=
        div_nonneg (mul_nonneg (div_nonneg (Nat.cast_nonneg d) (Nat.cast_nonneg _)) hT_nonneg)
          hJ_pos.le
      have hratio_le : |((d : ℝ) / (Nat.totient d : ℝ) * T) / selbergSmoothSumJ q R| ≤ 1 := by
        rw [abs_of_nonneg hratio_nonneg, div_le_one hJ_pos]
        exact hprod_le
      nlinarith [abs_nonneg (ArithmeticFunction.moebius d : ℝ),
        abs_nonneg (((d : ℝ) / (Nat.totient d : ℝ) * T) / selbergSmoothSumJ q R)]
    · rw [selbergSmoothWeight, ite_eq_right hd_mem]
      norm_num
  refine ⟨hge1, hone, hbound, ?_⟩
  set S : Finset ℕ := selbergSmoothSet q R
  have hexpand :
      ∑ a₁ ∈ S, ∑ a₂ ∈ S,
        selbergSmoothWeight q R a₁ * selbergSmoothWeight q R a₂ / (Nat.lcm a₁ a₂ : ℝ) =
        ∑ a₁ ∈ S, ∑ a₂ ∈ S, ∑ r ∈ S,
          (Nat.totient r : ℝ) *
            (if r ∣ a₁ then selbergSmoothWeight q R a₁ / (a₁ : ℝ) else 0) *
            (if r ∣ a₂ then selbergSmoothWeight q R a₂ / (a₂ : ℝ) else 0) := by
    refine Finset.sum_congr rfl fun a₁ ha₁ ↦ Finset.sum_congr rfl fun a₂ ha₂ ↦ ?_
    have ha1_mem := mem_selbergSmoothSet.mp ha₁
    have ha2_mem := mem_selbergSmoothSet.mp ha₂
    have ha1_pos : 0 < a₁ := by omega
    have ha2_pos : 0 < a₂ := by omega
    have ha1_ne : (a₁ : ℝ) ≠ 0 := by exact_mod_cast ha1_pos.ne'
    have ha2_ne : (a₂ : ℝ) ≠ 0 := by exact_mod_cast ha2_pos.ne'
    have hlcm_ne : (Nat.lcm a₁ a₂ : ℝ) ≠ 0 :=
      by exact_mod_cast Nat.lcm_ne_zero ha1_pos.ne' ha2_pos.ne'
    have hgcd_lcm :
        (Nat.gcd a₁ a₂ : ℝ) * (Nat.lcm a₁ a₂ : ℝ) = (a₁ : ℝ) * (a₂ : ℝ) := by
      exact_mod_cast Nat.gcd_mul_lcm a₁ a₂
    have hdiv_lcm :
        1 / (Nat.lcm a₁ a₂ : ℝ) = (Nat.gcd a₁ a₂ : ℝ) / ((a₁ : ℝ) * (a₂ : ℝ)) := by
      field_simp [ha1_ne, ha2_ne, hlcm_ne]
      linarith [hgcd_lcm]
    have hgcd_sum :
        (Nat.gcd a₁ a₂ : ℝ) =
          ∑ r ∈ S, (if r ∣ a₁ ∧ r ∣ a₂ then (Nat.totient r : ℝ) else 0) := by
      have htot : (Nat.gcd a₁ a₂ : ℝ) = ∑ r ∈ (Nat.gcd a₁ a₂).divisors, (Nat.totient r : ℝ) := by
        exact_mod_cast (Nat.sum_totient (Nat.gcd a₁ a₂)).symm
      rw [htot, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext r
      simp only [S, mem_selbergSmoothSet, Finset.mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff]
      constructor
      · intro ⟨⟨hr1, hr2⟩, _⟩
        have hr_pos : 0 < r := Nat.pos_of_dvd_of_pos hr1 ha1_pos
        exact ⟨⟨hr_pos, (Nat.le_of_dvd ha1_pos hr1).trans ha1_mem.2.1,
          ha1_mem.2.2.1.squarefree_of_dvd hr1,
          smooth_of_dvd hr1 ha1_pos.ne' ha1_mem.2.2.2⟩, hr1, hr2⟩
      · intro ⟨_, hr1, hr2⟩
        exact ⟨⟨hr1, hr2⟩, Nat.gcd_ne_zero_left ha1_pos.ne'⟩
    rw [div_eq_mul_one_div, hdiv_lcm, hgcd_sum, mul_div_assoc', Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    by_cases h1 : r ∣ a₁ <;> by_cases h2 : r ∣ a₂ <;> simp [h1, h2]
    ring
  have hswap :
      ∑ a₁ ∈ S, ∑ a₂ ∈ S, ∑ r ∈ S,
        (Nat.totient r : ℝ) *
          (if r ∣ a₁ then selbergSmoothWeight q R a₁ / (a₁ : ℝ) else 0) *
          (if r ∣ a₂ then selbergSmoothWeight q R a₂ / (a₂ : ℝ) else 0) =
        ∑ r ∈ S, (Nat.totient r : ℝ) *
          (∑ a ∈ S, if r ∣ a then selbergSmoothWeight q R a / (a : ℝ) else 0) ^ 2 := by
    calc
      ∑ a₁ ∈ S, ∑ a₂ ∈ S, ∑ r ∈ S,
          (Nat.totient r : ℝ) *
            (if r ∣ a₁ then selbergSmoothWeight q R a₁ / (a₁ : ℝ) else 0) *
            (if r ∣ a₂ then selbergSmoothWeight q R a₂ / (a₂ : ℝ) else 0)
        = ∑ a₁ ∈ S, ∑ r ∈ S, ∑ a₂ ∈ S,
            (Nat.totient r : ℝ) *
              (if r ∣ a₁ then selbergSmoothWeight q R a₁ / (a₁ : ℝ) else 0) *
              (if r ∣ a₂ then selbergSmoothWeight q R a₂ / (a₂ : ℝ) else 0) := by
          refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ r ∈ S, ∑ a₁ ∈ S, ∑ a₂ ∈ S,
            (Nat.totient r : ℝ) *
              (if r ∣ a₁ then selbergSmoothWeight q R a₁ / (a₁ : ℝ) else 0) *
              (if r ∣ a₂ then selbergSmoothWeight q R a₂ / (a₂ : ℝ) else 0) := Finset.sum_comm
      _ = ∑ r ∈ S, (Nat.totient r : ℝ) *
            (∑ a ∈ S, if r ∣ a then selbergSmoothWeight q R a / (a : ℝ) else 0) ^ 2 := by
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a₁ _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a₂ _ ↦ by ring
  rw [hexpand, hswap]
  have hdiag :
      ∑ r ∈ S, (Nat.totient r : ℝ) *
        (∑ a ∈ S, if r ∣ a then selbergSmoothWeight q R a / (a : ℝ) else 0) ^ 2 =
        (1 / selbergSmoothSumJ q R ^ 2) * selbergSmoothSumJ q R := by
    symm
    rw [selbergSmoothSumJ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    rw [sum_selbergSmoothWeight_div_eq_of_mem hr]
    have hr_mem := mem_selbergSmoothSet.mp hr
    have hr_pos : 0 < r := by omega
    have hφ_ne : (Nat.totient r : ℝ) ≠ 0 :=
      by exact_mod_cast (Nat.totient_pos.mpr hr_pos).ne'
    have hμ_sq : (ArithmeticFunction.moebius r : ℝ) ^ 2 = 1 := by
      exact_mod_cast ArithmeticFunction.moebius_sq_eq_one_of_squarefree hr_mem.2.2.1
    rw [div_pow, hμ_sq]
    field_simp [hJ_pos.ne', hφ_ne]
    rw [← selbergSmoothSumJ, div_self (pow_ne_zero 2 hJ_pos.ne')]
  rw [hdiag]
  field_simp [hJ_pos.ne']

/-- **A2_01c.2 (`q`-Smooth Selberg Upper-Bound Sieve)**:
Bounds the `q`-sifted cardinality of `A` by `X / J_q(R) + E * R^2` given uniform remainder `E`
on `lcm(d₁, d₂)` for `d₁, d₂ ∈ selbergSmoothSet q R`. -/
theorem siftedCount_le_selbergSmooth (A : Finset ℕ) (hA : ∀ m ∈ A, 0 < m)
    {q R : ℕ} {X E : ℝ} (hR : 1 ≤ R) (hE : 0 ≤ E)
    (hrem : ∀ d₁ ∈ selbergSmoothSet q R, ∀ d₂ ∈ selbergSmoothSet q R,
      |((A.filter (Nat.lcm d₁ d₂ ∣ ·)).card : ℝ) - X / (Nat.lcm d₁ d₂ : ℝ)| ≤ E) :
    ((A.filter (fun m ↦ ∀ p ∈ q.primesBelow, ¬ p ∣ m)).card : ℝ) ≤
      X / selbergSmoothSumJ q R + E * (R : ℝ) ^ 2 := by
  have _ := hA
  have hprops := selbergSmoothWeight_properties_and_quad_form (q := q) hR
  have hone := hprops.2.1
  have hbound := hprops.2.2.1
  have hquad := hprops.2.2.2
  set S := selbergSmoothSet q R
  let w : ℕ → ℝ := fun m ↦ ∑ d ∈ S, if d ∣ m then selbergSmoothWeight q R d else 0
  have h1_mem : 1 ∈ S := one_mem_selbergSmoothSet hR
  have hw_sifted :
      ∀ m ∈ A.filter (fun m ↦ ∀ p ∈ q.primesBelow, ¬ p ∣ m), w m ^ 2 = 1 := by
    intro m hm
    have hm_filt := Finset.mem_filter.mp hm
    have hm_sift := hm_filt.2
    have hsum : w m = selbergSmoothWeight q R 1 := by
      have hsingle : w m = if 1 ∣ m then selbergSmoothWeight q R 1 else 0 := by
        refine Finset.sum_eq_single_of_mem
          (f := fun d ↦ if d ∣ m then selbergSmoothWeight q R d else 0)
          1 h1_mem fun d hd hd1 ↦ ?_
        have hd_mem := mem_selbergSmoothSet.mp hd
        have hd_pos : 0 < d := by omega
        have hd2 : 2 ≤ d := by omega
        rw [ite_eq_right]
        intro hd_dvd
        have hp_prime : d.minFac.Prime := Nat.minFac_prime (by omega)
        have hp_dvd : d.minFac ∣ d := Nat.minFac_dvd d
        have hp_mem_pf : d.minFac ∈ d.primeFactors :=
          Nat.mem_primeFactors.mpr ⟨hp_prime, hp_dvd, hd_pos.ne'⟩
        have hp_lt : d.minFac < q := hd_mem.2.2.2 d.minFac hp_mem_pf
        exact hm_sift d.minFac (Nat.mem_primesBelow.mpr ⟨hp_lt, hp_prime⟩) (hp_dvd.trans hd_dvd)
      rw [hsingle, ite_eq_left (one_dvd m)]
    rw [hsum, hone, one_pow]
  have hcard_le :
      ((A.filter (fun m ↦ ∀ p ∈ q.primesBelow, ¬ p ∣ m)).card : ℝ) ≤ ∑ m ∈ A, w m ^ 2 := by
    calc
      ((A.filter (fun m ↦ ∀ p ∈ q.primesBelow, ¬ p ∣ m)).card : ℝ)
        = ∑ m ∈ A.filter (fun m ↦ ∀ p ∈ q.primesBelow, ¬ p ∣ m), (1 : ℝ) := by simp
      _ = ∑ m ∈ A.filter (fun m ↦ ∀ p ∈ q.primesBelow, ¬ p ∣ m), w m ^ 2 := by
          refine Finset.sum_congr rfl fun m hm ↦ (hw_sifted m hm).symm
      _ ≤ ∑ m ∈ A, w m ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ sq_nonneg _
  have hexpand :
      ∑ m ∈ A, w m ^ 2 =
        ∑ d₁ ∈ S, ∑ d₂ ∈ S,
          selbergSmoothWeight q R d₁ * selbergSmoothWeight q R d₂ *
            ((A.filter (Nat.lcm d₁ d₂ ∣ ·)).card : ℝ) := by
    have hsq_m : ∀ m : ℕ,
        w m ^ 2 = ∑ d₁ ∈ S, ∑ d₂ ∈ S,
          if Nat.lcm d₁ d₂ ∣ m then selbergSmoothWeight q R d₁ * selbergSmoothWeight q R d₂ else 0 := by
      intro m
      rw [sq, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun d₁ _ ↦ Finset.sum_congr rfl fun d₂ _ ↦ ?_
      by_cases h1 : d₁ ∣ m <;> by_cases h2 : d₂ ∣ m
      · rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left (Nat.lcm_dvd h1 h2)]
      · have hnot : ¬ Nat.lcm d₁ d₂ ∣ m := fun h ↦ h2 ((Nat.dvd_lcm_right d₁ d₂).trans h)
        rw [ite_eq_left h1, ite_eq_right h2, ite_eq_right hnot, mul_zero]
      · have hnot : ¬ Nat.lcm d₁ d₂ ∣ m := fun h ↦ h1 ((Nat.dvd_lcm_left d₁ d₂).trans h)
        rw [ite_eq_right h1, ite_eq_left h2, ite_eq_right hnot, zero_mul]
      · have hnot : ¬ Nat.lcm d₁ d₂ ∣ m := fun h ↦ h1 ((Nat.dvd_lcm_left d₁ d₂).trans h)
        rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right hnot, zero_mul]
    simp_rw [hsq_m]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d₁ _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d₂ _ ↦ ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hsplit :
      ∑ d₁ ∈ S, ∑ d₂ ∈ S,
          selbergSmoothWeight q R d₁ * selbergSmoothWeight q R d₂ *
            ((A.filter (Nat.lcm d₁ d₂ ∣ ·)).card : ℝ) =
        X * (∑ d₁ ∈ S, ∑ d₂ ∈ S,
          selbergSmoothWeight q R d₁ * selbergSmoothWeight q R d₂ / (Nat.lcm d₁ d₂ : ℝ)) +
        ∑ d₁ ∈ S, ∑ d₂ ∈ S,
          selbergSmoothWeight q R d₁ * selbergSmoothWeight q R d₂ *
            (((A.filter (Nat.lcm d₁ d₂ ∣ ·)).card : ℝ) - X / (Nat.lcm d₁ d₂ : ℝ)) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d₁ _ ↦ ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d₂ _ ↦ ?_
    ring
  have hrem_bound :
      ∑ d₁ ∈ S, ∑ d₂ ∈ S,
        selbergSmoothWeight q R d₁ * selbergSmoothWeight q R d₂ *
          (((A.filter (Nat.lcm d₁ d₂ ∣ ·)).card : ℝ) - X / (Nat.lcm d₁ d₂ : ℝ)) ≤
        E * (R : ℝ) ^ 2 := by
    have hpt : ∀ d₁ ∈ S, ∀ d₂ ∈ S,
        selbergSmoothWeight q R d₁ * selbergSmoothWeight q R d₂ *
          (((A.filter (Nat.lcm d₁ d₂ ∣ ·)).card : ℝ) - X / (Nat.lcm d₁ d₂ : ℝ)) ≤ E := by
      intro d₁ hd₁ d₂ hd₂
      refine (le_abs_self _).trans ?_
      rw [abs_mul, abs_mul]
      have h1 : |selbergSmoothWeight q R d₁| ≤ 1 := hbound d₁
      have h2 : |selbergSmoothWeight q R d₂| ≤ 1 := hbound d₂
      have h3 : |((A.filter (Nat.lcm d₁ d₂ ∣ ·)).card : ℝ) - X / (Nat.lcm d₁ d₂ : ℝ)| ≤ E :=
        hrem d₁ hd₁ d₂ hd₂
      have h12 : |selbergSmoothWeight q R d₁| * |selbergSmoothWeight q R d₂| ≤ 1 := by
        nlinarith [abs_nonneg (selbergSmoothWeight q R d₁), abs_nonneg (selbergSmoothWeight q R d₂)]
      calc
        |selbergSmoothWeight q R d₁| * |selbergSmoothWeight q R d₂| *
            |((A.filter (Nat.lcm d₁ d₂ ∣ ·)).card : ℝ) - X / (Nat.lcm d₁ d₂ : ℝ)|
          ≤ 1 * E := mul_le_mul h12 h3 (abs_nonneg _) zero_le_one
        _ = E := one_mul E
    have hsum_E :
        ∑ d₁ ∈ S, ∑ d₂ ∈ S,
          selbergSmoothWeight q R d₁ * selbergSmoothWeight q R d₂ *
            (((A.filter (Nat.lcm d₁ d₂ ∣ ·)).card : ℝ) - X / (Nat.lcm d₁ d₂ : ℝ)) ≤
          E * (S.card : ℝ) ^ 2 := by
      calc
        ∑ d₁ ∈ S, ∑ d₂ ∈ S,
            selbergSmoothWeight q R d₁ * selbergSmoothWeight q R d₂ *
              (((A.filter (Nat.lcm d₁ d₂ ∣ ·)).card : ℝ) - X / (Nat.lcm d₁ d₂ : ℝ))
          ≤ ∑ _ ∈ S, ∑ _ ∈ S, E :=
            Finset.sum_le_sum fun d₁ hd₁ ↦ Finset.sum_le_sum fun d₂ hd₂ ↦ hpt d₁ hd₁ d₂ hd₂
        _ = E * (S.card : ℝ) ^ 2 := by
            simp only [Finset.sum_const, nsmul_eq_mul]
            ring
    have hcard_S : (S.card : ℝ) ≤ (R : ℝ) := by
      have hsub : S ⊆ Finset.Icc 1 R := Finset.filter_subset _ _
      have hle : S.card ≤ (Finset.Icc 1 R).card := Finset.card_le_card hsub
      rw [Nat.card_Icc] at hle
      have hR_eq : R + 1 - 1 = R := by omega
      rw [hR_eq] at hle
      exact_mod_cast hle
    have hsq_le : (S.card : ℝ) ^ 2 ≤ (R : ℝ) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hcard_S 2
    exact hsum_E.trans (mul_le_mul_of_nonneg_left hsq_le hE)
  calc
    ((A.filter (fun m ↦ ∀ p ∈ q.primesBelow, ¬ p ∣ m)).card : ℝ)
      ≤ ∑ m ∈ A, w m ^ 2 := hcard_le
    _ = X * (∑ d₁ ∈ S, ∑ d₂ ∈ S,
          selbergSmoothWeight q R d₁ * selbergSmoothWeight q R d₂ / (Nat.lcm d₁ d₂ : ℝ)) +
        ∑ d₁ ∈ S, ∑ d₂ ∈ S,
          selbergSmoothWeight q R d₁ * selbergSmoothWeight q R d₂ *
            (((A.filter (Nat.lcm d₁ d₂ ∣ ·)).card : ℝ) - X / (Nat.lcm d₁ d₂ : ℝ)) := by
        rw [hexpand, hsplit]
    _ = X / selbergSmoothSumJ q R +
        ∑ d₁ ∈ S, ∑ d₂ ∈ S,
          selbergSmoothWeight q R d₁ * selbergSmoothWeight q R d₂ *
            (((A.filter (Nat.lcm d₁ d₂ ∣ ·)).card : ℝ) - X / (Nat.lcm d₁ d₂ : ℝ)) := by
        rw [hquad, mul_one_div]
    _ ≤ X / selbergSmoothSumJ q R + E * (R : ℝ) ^ 2 := add_le_add le_rfl hrem_bound

private lemma prod_one_add_eq_sum_divisors {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime)
    {f : ℕ → ℝ} (hf1 : f 1 = 1) (hfmul : ∀ a b : ℕ, Nat.Coprime a b → f (a * b) = f a * f b) :
    ∏ p ∈ s, (1 + f p) = ∑ d ∈ (∏ p ∈ s, p).divisors, f d := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hf1]
  | @insert p s hp ih =>
    have hp_prime : p.Prime := hs p (Finset.mem_insert_self p s)
    have hs' : ∀ r ∈ s, r.Prime := fun r hr ↦ hs r (Finset.mem_insert_of_mem hr)
    set Q := ∏ r ∈ s, r
    have hQ_pos : 0 < Q :=
      Finset.prod_pos fun r hr ↦ (hs' r hr).pos
    have hcop_pQ : Nat.Coprime p Q := by
      refine Nat.Coprime.prod_right fun r hr ↦ ?_
      have hne : p ≠ r := fun h ↦ hp (h ▸ hr)
      exact (Nat.coprime_primes hp_prime (hs' r hr)).mpr hne
    have hdisj : Disjoint Q.divisors (Q.divisors.image (p * ·)) := by
      rw [Finset.disjoint_left]
      intro d hd1 hd2
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hd2
      have hp_dvd_Q : p ∣ Q := (dvd_mul_right p k).trans (Nat.dvd_of_mem_divisors hd1)
      exact hp_prime.not_dvd_one ((Nat.dvd_gcd hp_dvd_Q dvd_rfl).trans (by rw [hcop_pQ.symm.gcd_eq_one]))
    have hdiv_eq : (p * Q).divisors = Q.divisors ∪ Q.divisors.image (p * ·) := by
      ext x
      simp only [Finset.mem_union, Finset.mem_image, Nat.mem_divisors]
      constructor
      · intro ⟨hx_dvd, hmul_ne⟩
        by_cases hpx : p ∣ x
        · right
          refine ⟨x / p, ⟨?_, hQ_pos.ne'⟩, Nat.mul_div_cancel' hpx⟩
          have hmul_dvd : p * (x / p) ∣ p * Q := by rw [Nat.mul_div_cancel' hpx]; exact hx_dvd
          exact (Nat.mul_dvd_mul_iff_left hp_prime.pos).mp hmul_dvd
        · left
          have hcop_px : Nat.Coprime p x := hp_prime.coprime_iff_not_dvd.mpr hpx
          exact ⟨hcop_px.symm.dvd_of_dvd_mul_left hx_dvd, hQ_pos.ne'⟩
      · rintro (⟨hx_dvd, _⟩ | ⟨k, ⟨hk_dvd, _⟩, rfl⟩)
        · exact ⟨hx_dvd.trans (dvd_mul_left Q p), (Nat.mul_pos hp_prime.pos hQ_pos).ne'⟩
        · exact ⟨Nat.mul_dvd_mul_left p hk_dvd, (Nat.mul_pos hp_prime.pos hQ_pos).ne'⟩
    rw [Finset.prod_insert hp, Finset.prod_insert hp, ih hs', one_add_mul, hdiv_eq,
      Finset.sum_union hdisj, Finset.sum_image (fun a _ b _ hab ↦
        Nat.eq_of_mul_eq_mul_left hp_prime.pos hab), Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hcop_pd : Nat.Coprime p d := hcop_pQ.coprime_dvd_right (Nat.dvd_of_mem_divisors hd)
    exact (hfmul p d hcop_pd).symm

private lemma sup_id_mem_of_nonempty {s : Finset ℕ} (hs : s.Nonempty) : s.sup id ∈ s := by
  induction s using Finset.induction_on with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | @insert a s ha ih =>
    rw [Finset.sup_insert]
    rcases s.eq_empty_or_nonempty with rfl | hs'
    · simp
    · rcases le_total a (s.sup id) with h | h
      · rw [id_eq, sup_of_le_right h]
        exact Finset.mem_insert_of_mem (ih hs')
      · rw [id_eq, sup_of_le_left h]
        exact Finset.mem_insert_self a s

private def maxPrimePair (r : ℕ) : ℕ × ℕ :=
  (r.primeFactors.sup id, r / r.primeFactors.sup id)

/-- **A2_01c.3 (3-Regime Lower Bounds on `J_q(R)`: Direct, Inclusion-Exclusion, and Rankin)**:
1. For `1 ≤ R < q`, `Real.log R ≤ J_q(R)`.
2. For `2 ≤ q ≤ R < q ^ 2`, `J(R) - ∑_{q ≤ p ≤ R} (1/(p-1)) J(R/p) ≤ J_q(R)`.
3. For all `1 ≤ R`, `2 ≤ q`, and `0 < c`, Rankin's tail bound gives
   `(∏_{p < q} (1 - 1/p))⁻¹ - R^(-c) * ∏_{p < q} (1 + p^c / (p - 1)) ≤ J_q(R)`. -/
theorem selbergSmoothSumJ_three_regime_lower_bounds {q R : ℕ} (hR : 1 ≤ R) :
    (R < q → Real.log (R : ℝ) ≤ selbergSmoothSumJ q R) ∧
    (2 ≤ q → q ≤ R → R < q ^ 2 →
      selbergSumJ R -
        ∑ p ∈ (Finset.Icc q R).filter Nat.Prime,
          (1 / ((p : ℝ) - 1)) * selbergSumJ (R / p) ≤ selbergSmoothSumJ q R) ∧
    (∀ c : ℝ, 0 < c →
      (∏ p ∈ q.primesBelow, (1 - 1 / (p : ℝ)))⁻¹ -
        (R : ℝ) ^ (-c) * (∏ p ∈ q.primesBelow, (1 + (p : ℝ) ^ c / ((p : ℝ) - 1))) ≤
          selbergSmoothSumJ q R) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hRq
    have heq : selbergSmoothSet q R = (Finset.Icc 1 R).filter Squarefree := by
      ext d
      simp only [mem_selbergSmoothSet, Finset.mem_filter, Finset.mem_Icc]
      constructor
      · intro ⟨hd1, hdR, hd_sq, _⟩
        exact ⟨⟨hd1, hdR⟩, hd_sq⟩
      · intro ⟨⟨hd1, hdR⟩, hd_sq⟩
        refine ⟨hd1, hdR, hd_sq, fun p hp ↦ ?_⟩
        have hp_mem := Nat.mem_primeFactors.mp hp
        have hp_le : p ≤ d := Nat.le_of_dvd (by omega) hp_mem.2.1
        omega
    rw [selbergSmoothSumJ, heq]
    exact (selbergSumJ_ge_one_and_log_le hR).2
  · intro hq2 hqR _
    set S_all := (Finset.Icc 1 R).filter Squarefree
    set T := S_all.filter (fun r ↦ ¬ ∀ p ∈ r.primeFactors, p < q)
    have hsplit : selbergSumJ R = selbergSmoothSumJ q R + ∑ r ∈ T, 1 / (Nat.totient r : ℝ) := by
      have hsm_eq : selbergSmoothSet q R = S_all.filter (fun r ↦ ∀ p ∈ r.primeFactors, p < q) := by
        ext d
        simp [S_all, mem_selbergSmoothSet, and_assoc]
      rw [selbergSumJ, selbergSmoothSumJ, hsm_eq]
      exact (Finset.sum_filter_add_sum_filter_not S_all (fun r ↦ ∀ p ∈ r.primeFactors, p < q)
        (fun r ↦ 1 / (Nat.totient r : ℝ))).symm
    set P_qR := (Finset.Icc q R).filter Nat.Prime
    set U : Finset (ℕ × ℕ) := (P_qR ×ˢ S_all).filter (fun x ↦ x.2 ≤ R / x.1)
    have hU_eq :
        ∑ p ∈ P_qR, (1 / ((p : ℝ) - 1)) * selbergSumJ (R / p) =
          ∑ x ∈ U, (1 / ((x.1 : ℝ) - 1)) * (1 / (Nat.totient x.2 : ℝ)) := by
      have hsum_prod :
          ∑ x ∈ U, (1 / ((x.1 : ℝ) - 1)) * (1 / (Nat.totient x.2 : ℝ)) =
            ∑ p ∈ P_qR, ∑ m ∈ S_all.filter (· ≤ R / p),
              (1 / ((p : ℝ) - 1)) * (1 / (Nat.totient m : ℝ)) := by
        dsimp only [U]
        rw [Finset.sum_filter (p := fun x : ℕ × ℕ ↦ x.2 ≤ R / x.1), Finset.sum_product]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        exact (Finset.sum_filter (fun m ↦ m ≤ R / p) _).symm
      rw [hsum_prod]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      have hdiv_le : R / p ≤ R := Nat.div_le_self R p
      have hfilt_eq : S_all.filter (· ≤ R / p) = (Finset.Icc 1 (R / p)).filter Squarefree := by
        ext m
        simp only [S_all, Finset.mem_filter, Finset.mem_Icc]
        exact ⟨fun ⟨⟨⟨h1, _⟩, hsq⟩, h2⟩ ↦ ⟨⟨h1, h2⟩, hsq⟩,
          fun ⟨⟨h1, h2⟩, hsq⟩ ↦ ⟨⟨⟨h1, h2.trans hdiv_le⟩, hsq⟩, h2⟩⟩
      rw [hfilt_eq, selbergSumJ, Finset.mul_sum]
    have hT_le_U :
        ∑ r ∈ T, 1 / (Nat.totient r : ℝ) ≤
          ∑ x ∈ U, (1 / ((x.1 : ℝ) - 1)) * (1 / (Nat.totient x.2 : ℝ)) := by
      have hp_mem_and_ge : ∀ r ∈ T, r.primeFactors.sup id ∈ r.primeFactors ∧ q ≤ r.primeFactors.sup id := by
        intro r hr
        have hr_filt := Finset.mem_filter.mp hr
        push Not at hr_filt
        obtain ⟨p₀, hp₀_mem, hp₀_ge⟩ := hr_filt.2
        refine ⟨sup_id_mem_of_nonempty ⟨p₀, hp₀_mem⟩, ?_⟩
        exact hp₀_ge.trans (Finset.le_sup (f := id) hp₀_mem)
      have hg_mem : ∀ r ∈ T, maxPrimePair r ∈ U := by
        intro r hr
        obtain ⟨hp_pf, hp_ge⟩ := hp_mem_and_ge r hr
        have hp_mem := Nat.mem_primeFactors.mp hp_pf
        have hr_all := Finset.mem_filter.mp (Finset.mem_filter.mp hr).1
        have hr_icc := Finset.mem_Icc.mp hr_all.1
        have hr_pos : 0 < r := hr_icc.1
        have hp_le_r : r.primeFactors.sup id ≤ r := Nat.le_of_dvd hr_pos hp_mem.2.1
        have hm_pos : 0 < r / r.primeFactors.sup id := Nat.div_pos hp_le_r hp_mem.1.pos
        have hm_le_Rp : r / r.primeFactors.sup id ≤ R / r.primeFactors.sup id :=
          Nat.div_le_div_right hr_icc.2
        have hm_le_R : r / r.primeFactors.sup id ≤ R :=
          hm_le_Rp.trans (Nat.div_le_self R _)
        have hm_sq : Squarefree (r / r.primeFactors.sup id) :=
          hr_all.2.squarefree_of_dvd (Nat.div_dvd_of_dvd hp_mem.2.1)
        refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨hp_ge, hp_le_r.trans hr_icc.2⟩, hp_mem.1⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm_pos, hm_le_R⟩, hm_sq⟩⟩, hm_le_Rp⟩
      have hg_inj : ∀ r₁ ∈ T, ∀ r₂ ∈ T, maxPrimePair r₁ = maxPrimePair r₂ → r₁ = r₂ := by
        intro r₁ hr₁ r₂ hr₂ heq
        have hp1_dvd : r₁.primeFactors.sup id ∣ r₁ :=
          (Nat.mem_primeFactors.mp (hp_mem_and_ge r₁ hr₁).1).2.1
        have hp2_dvd : r₂.primeFactors.sup id ∣ r₂ :=
          (Nat.mem_primeFactors.mp (hp_mem_and_ge r₂ hr₂).1).2.1
        have hfst : r₁.primeFactors.sup id = r₂.primeFactors.sup id := congr_arg Prod.fst heq
        have hsnd : r₁ / r₁.primeFactors.sup id = r₂ / r₂.primeFactors.sup id :=
          congr_arg Prod.snd heq
        calc
          r₁ = r₁.primeFactors.sup id * (r₁ / r₁.primeFactors.sup id) :=
              (Nat.mul_div_cancel' hp1_dvd).symm
          _ = r₁.primeFactors.sup id * (r₂ / r₂.primeFactors.sup id) := by rw [hsnd]
          _ = r₂.primeFactors.sup id * (r₂ / r₂.primeFactors.sup id) := by rw [hfst]
          _ = r₂ := Nat.mul_div_cancel' hp2_dvd
      have hg_val : ∀ r ∈ T,
          1 / (Nat.totient r : ℝ) =
            (1 / (((maxPrimePair r).1 : ℝ) - 1)) * (1 / (Nat.totient (maxPrimePair r).2 : ℝ)) := by
        intro r hr
        obtain ⟨hp_pf, hp_ge⟩ := hp_mem_and_ge r hr
        have hp_mem := Nat.mem_primeFactors.mp hp_pf
        have hr_sq : Squarefree r := (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).2
        set p := r.primeFactors.sup id
        have hmul : p * (r / p) = r := Nat.mul_div_cancel' hp_mem.2.1
        have hsq_mul : Squarefree (p * (r / p)) := by rw [hmul]; exact hr_sq
        have hcop : Nat.Coprime p (r / p) := Nat.coprime_of_squarefree_mul hsq_mul
        have htot : Nat.totient r = (p - 1) * Nat.totient (r / p) := by
          conv_lhs => rw [← hmul]
          rw [Nat.totient_mul hcop, Nat.totient_prime hp_mem.1]
        have hcast : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
          rw [Nat.cast_sub hp_mem.1.one_le, Nat.cast_one]
        have hp1_ne : (p : ℝ) - 1 ≠ 0 := by
          have : (2 : ℝ) ≤ p := by exact_mod_cast hp_mem.1.two_le
          linarith
        have hr_pos : 0 < r := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).1).1
        have hm_pos : 0 < r / p := Nat.div_pos (Nat.le_of_dvd hr_pos hp_mem.2.1) hp_mem.1.pos
        have hφ_ne : (Nat.totient (r / p) : ℝ) ≠ 0 :=
          by exact_mod_cast (Nat.totient_pos.mpr hm_pos).ne'
        change 1 / (Nat.totient r : ℝ) = (1 / ((p : ℝ) - 1)) * (1 / (Nat.totient (r / p) : ℝ))
        rw [htot, Nat.cast_mul, hcast]
        field_simp [hp1_ne, hφ_ne]
      have hU_nonneg : ∀ x ∈ U, 0 ≤ (1 / ((x.1 : ℝ) - 1)) * (1 / (Nat.totient x.2 : ℝ)) := by
        intro x hx
        have hx1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp hx).1).1).1).1
        have hsub_nonneg : (0 : ℝ) ≤ (x.1 : ℝ) - 1 := by
          have : (2 : ℝ) ≤ x.1 := by exact_mod_cast hq2.trans hx1
          linarith
        exact mul_nonneg (one_div_nonneg.mpr hsub_nonneg) (by positivity)
      calc
        ∑ r ∈ T, 1 / (Nat.totient r : ℝ)
          = ∑ r ∈ T, (1 / (((maxPrimePair r).1 : ℝ) - 1)) *
              (1 / (Nat.totient (maxPrimePair r).2 : ℝ)) := Finset.sum_congr rfl hg_val
        _ = ∑ x ∈ T.image maxPrimePair, (1 / ((x.1 : ℝ) - 1)) * (1 / (Nat.totient x.2 : ℝ)) :=
            (Finset.sum_image
              (f := fun x : ℕ × ℕ ↦ (1 / ((x.1 : ℝ) - 1)) * (1 / (Nat.totient x.2 : ℝ)))
              hg_inj).symm
        _ ≤ ∑ x ∈ U, (1 / ((x.1 : ℝ) - 1)) * (1 / (Nat.totient x.2 : ℝ)) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hg_mem)
              fun x hx _ ↦ hU_nonneg x hx
    rw [hsplit, sub_le_iff_le_add]
    exact add_le_add le_rfl (hT_le_U.trans_eq hU_eq.symm)
  · intro c hc
    set P := ∏ p ∈ q.primesBelow, p
    have hP_pos : 0 < P :=
      Finset.prod_pos fun p hp ↦ (Nat.prime_of_mem_primesBelow hp).pos
    have hP_sq : Squarefree P := by
      refine Finset.squarefree_prod_of_pairwise_isCoprime ?_ ?_
      · intro p hp r hr hne
        simp only [Function.onFun, ← Nat.coprime_iff_isRelPrime]
        exact (Nat.coprime_primes (Nat.prime_of_mem_primesBelow hp)
          (Nat.prime_of_mem_primesBelow hr)).mpr hne
      · intro p hp
        exact (Nat.prime_of_mem_primesBelow hp).prime.squarefree
    have hP_pf : P.primeFactors = q.primesBelow :=
      Nat.primeFactors_prod (fun p hp ↦ Nat.prime_of_mem_primesBelow hp)
    have hsm_eq : selbergSmoothSet q R = P.divisors.filter (· ≤ R) := by
      ext d
      simp only [mem_selbergSmoothSet, Finset.mem_filter, Nat.mem_divisors]
      constructor
      · intro ⟨hd1, hdR, hd_sq, hd_sm⟩
        refine ⟨⟨?_, hP_pos.ne'⟩, hdR⟩
        have hd_prod : d = ∏ p ∈ d.primeFactors, p := by
          have h1 := Nat.prod_factorization_pow_eq_self (by omega : d ≠ 0)
          rw [Nat.prod_factorization_eq_prod_primeFactors] at h1
          have h2 : ∏ p ∈ d.primeFactors, p ^ (d.factorization p) = ∏ p ∈ d.primeFactors, p := by
            refine Finset.prod_congr rfl fun p hp ↦ ?_
            have hp_prime := Nat.prime_of_mem_primeFactors hp
            have hle := hd_sq.natFactorization_le_one p
            have hpos := hp_prime.factorization_pos_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hp)
            have heq : d.factorization p = 1 := by omega
            rw [heq, pow_one]
          omega
        have hsub : d.primeFactors ⊆ q.primesBelow := by
          intro p hp
          exact Nat.mem_primesBelow.mpr ⟨hd_sm p hp, Nat.prime_of_mem_primeFactors hp⟩
        rw [hd_prod]
        exact Finset.prod_dvd_prod_of_subset _ _ id hsub
      · intro ⟨⟨hd_dvd, _⟩, hdR⟩
        have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd hP_pos
        refine ⟨hd_pos, hdR, hP_sq.squarefree_of_dvd hd_dvd, fun p hp ↦ ?_⟩
        have hp_mem := Nat.mem_primeFactors.mp hp
        have hp_P : p ∈ P.primeFactors :=
          Nat.mem_primeFactors.mpr ⟨hp_mem.1, hp_mem.2.1.trans hd_dvd, hP_pos.ne'⟩
        rw [hP_pf] at hp_P
        exact Nat.lt_of_mem_primesBelow hp_P
    have hid1 :
        (∏ p ∈ q.primesBelow, (1 - 1 / (p : ℝ)))⁻¹ =
          ∑ d ∈ P.divisors, 1 / (Nat.totient d : ℝ) := by
      rw [← Finset.prod_inv_distrib]
      have hprod_eq :
          ∏ p ∈ q.primesBelow, (1 - 1 / (p : ℝ))⁻¹ =
            ∏ p ∈ q.primesBelow, (1 + 1 / (Nat.totient p : ℝ)) := by
        refine Finset.prod_congr rfl fun p hp ↦ ?_
        have hp_prime := Nat.prime_of_mem_primesBelow hp
        have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp_prime.ne_zero
        have hp1 : (p : ℝ) - 1 ≠ 0 := by
          have : (2 : ℝ) ≤ p := by exact_mod_cast hp_prime.two_le
          linarith
        have hcast : (Nat.totient p : ℝ) = (p : ℝ) - 1 := by
          rw [Nat.totient_prime hp_prime, Nat.cast_sub hp_prime.one_le, Nat.cast_one]
        rw [hcast]
        field_simp [hp0, hp1]
        ring
      rw [hprod_eq]
      exact prod_one_add_eq_sum_divisors (fun p hp ↦ Nat.prime_of_mem_primesBelow hp)
        (by simp) (fun a b hab ↦ by rw [Nat.totient_mul hab, Nat.cast_mul]; ring)
    have hid2 :
        ∏ p ∈ q.primesBelow, (1 + (p : ℝ) ^ c / ((p : ℝ) - 1)) =
          ∑ d ∈ P.divisors, (d : ℝ) ^ c / (Nat.totient d : ℝ) := by
      have hprod_eq :
          ∏ p ∈ q.primesBelow, (1 + (p : ℝ) ^ c / ((p : ℝ) - 1)) =
            ∏ p ∈ q.primesBelow, (1 + (p : ℝ) ^ c / (Nat.totient p : ℝ)) := by
        refine Finset.prod_congr rfl fun p hp ↦ ?_
        have hp_prime := Nat.prime_of_mem_primesBelow hp
        rw [Nat.totient_prime hp_prime, Nat.cast_sub hp_prime.one_le, Nat.cast_one]
      rw [hprod_eq]
      refine prod_one_add_eq_sum_divisors (fun p hp ↦ Nat.prime_of_mem_primesBelow hp)
        (by simp) (fun a b hab ↦ ?_)
      rw [Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg a) (Nat.cast_nonneg b),
        Nat.totient_mul hab, Nat.cast_mul]
      ring
    have hsplit_P :
        ∑ d ∈ P.divisors, 1 / (Nat.totient d : ℝ) =
          selbergSmoothSumJ q R + ∑ d ∈ P.divisors.filter (fun d ↦ ¬ d ≤ R), 1 / (Nat.totient d : ℝ) := by
      rw [selbergSmoothSumJ, hsm_eq]
      exact (Finset.sum_filter_add_sum_filter_not P.divisors (· ≤ R)
        (fun d ↦ 1 / (Nat.totient d : ℝ))).symm
    have htail_le :
        ∑ d ∈ P.divisors.filter (fun d ↦ ¬ d ≤ R), 1 / (Nat.totient d : ℝ) ≤
          (R : ℝ) ^ (-c) * ∑ d ∈ P.divisors, (d : ℝ) ^ c / (Nat.totient d : ℝ) := by
      have hpt : ∀ d ∈ P.divisors.filter (fun d ↦ ¬ d ≤ R),
          1 / (Nat.totient d : ℝ) ≤ (R : ℝ) ^ (-c) * ((d : ℝ) ^ c / (Nat.totient d : ℝ)) := by
        intro d hd
        have hd_filt := Finset.mem_filter.mp hd
        have hRd : R < d := Nat.lt_of_not_le hd_filt.2
        have hR_pos : (0 : ℝ) < R := by exact_mod_cast (by omega : 0 < R)
        have hd_nonneg : (0 : ℝ) ≤ d := Nat.cast_nonneg d
        have hdiv_ge1 : 1 ≤ (d : ℝ) / (R : ℝ) :=
          (one_le_div hR_pos).mpr (by exact_mod_cast hRd.le)
        have hrpow_ge1 : 1 ≤ ((d : ℝ) / (R : ℝ)) ^ c := Real.one_le_rpow hdiv_ge1 hc.le
        rw [Real.div_rpow hd_nonneg hR_pos.le, div_eq_mul_inv,
          ← Real.rpow_neg hR_pos.le c, mul_comm ((d : ℝ) ^ c) ((R : ℝ) ^ (-c))] at hrpow_ge1
        have hφ_nonneg : (0 : ℝ) ≤ 1 / (Nat.totient d : ℝ) := by positivity
        calc
          1 / (Nat.totient d : ℝ) = 1 * (1 / (Nat.totient d : ℝ)) := (one_mul _).symm
          _ ≤ ((R : ℝ) ^ (-c) * (d : ℝ) ^ c) * (1 / (Nat.totient d : ℝ)) :=
              mul_le_mul_of_nonneg_right hrpow_ge1 hφ_nonneg
          _ = (R : ℝ) ^ (-c) * ((d : ℝ) ^ c / (Nat.totient d : ℝ)) := by ring
      calc
        ∑ d ∈ P.divisors.filter (fun d ↦ ¬ d ≤ R), 1 / (Nat.totient d : ℝ)
          ≤ ∑ d ∈ P.divisors.filter (fun d ↦ ¬ d ≤ R),
              (R : ℝ) ^ (-c) * ((d : ℝ) ^ c / (Nat.totient d : ℝ)) :=
            Finset.sum_le_sum hpt
        _ = (R : ℝ) ^ (-c) * ∑ d ∈ P.divisors.filter (fun d ↦ ¬ d ≤ R),
              (d : ℝ) ^ c / (Nat.totient d : ℝ) := (Finset.mul_sum _ _ _).symm
        _ ≤ (R : ℝ) ^ (-c) * ∑ d ∈ P.divisors, (d : ℝ) ^ c / (Nat.totient d : ℝ) := by
            refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (Nat.cast_nonneg R) _)
            exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦
              by positivity
    rw [hid1, hid2, hsplit_P]
    exact sub_le_iff_le_add.mpr (add_le_add le_rfl htail_le)

end Andrica
