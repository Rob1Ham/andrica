import Andrica.TaperedFloorFreeChebyshevGateway
import Andrica.Wheel210ZeroCollarChebyshevGateway

/-!
# Track A — Log-Free `Wheel-210` Full-Octave `(D₁, 2 D₁]` Fejér Taper Harmonic Bound (`≤ 16 / 105 + 65 / D₁`) & Gateway `3P⁶` (`T121`)

Exploits `φ(210) / 210 = 8 / 35` to apply a full-octave `(D₁, 2 D₁]` smooth Fejér linear taper `w(d) = (2 D₁ - d) / D₁`
on `gcd(d, 210) = 1` while paying `< 16 / 105 ≈ 0.1524 H`, yielding the 100%-GRH-free, 100%-floor-free, zero-collar,
full-octave smooth-tapered `(7 / 10) * H = 0.70 H` Chebyshev remainder gateway (`3P⁶`) at `D₁ ≈ p_n^{7/16}`.
-/

namespace Andrica

/-- Full-octave piecewise-linear Fejér tent taper equal to `1` on `[0, D₁]` and `(2 D₁ - d) / D₁` on `(D₁, 2 D₁]`. -/
noncomputable def andricaOctaveTaperWeight (D₁ d : ℕ) : ℝ :=
  if d ≤ D₁ then 1
  else if d ≤ 2 * D₁ then (2 * (D₁ : ℝ) - (d : ℝ)) / (D₁ : ℝ)
  else 0

private lemma card_range_210_coprime :
    ((Finset.range 210).filter (fun r ↦ Nat.Coprime r 210)).card = 48 := by
  decide

/-- **T121.1 (`210`-Periodic Coprime Counting Bound on `Finset.Ioc`)**:
Every interval `Finset.Ioc a b` contains at most `48 * ((b - a) / 210 + 1)` integers coprime to `210`. -/
theorem card_Ioc_coprime_210_le (a b : ℕ) :
    ((Finset.Ioc a b).filter (fun d ↦ Nat.Coprime d 210)).card ≤
      48 * ((b - a) / 210 + 1) := by
  by_cases hba : b ≤ a
  · have h_empty : Finset.Ioc a b = ∅ := Finset.Ioc_eq_empty_of_le hba
    simp [h_empty]
  · have hab : a < b := by omega
    let S := (Finset.Ioc a b).filter (fun d ↦ Nat.Coprime d 210)
    let T := Finset.range ((b - a) / 210 + 1) ×ˢ
      ((Finset.range 210).filter (fun r ↦ Nat.Coprime r 210))
    let f : ℕ → ℕ × ℕ := fun d ↦ ((d - (a + 1)) / 210, d % 210)
    have hmaps : Set.MapsTo f S T := by
      intro d hd
      simp only [S, Finset.mem_coe, Finset.mem_filter, Finset.mem_Ioc] at hd
      rcases hd with ⟨⟨had, hdb⟩, hdcop⟩
      simp only [T, f, Finset.mem_coe, Finset.mem_product, Finset.mem_range, Finset.mem_filter]
      refine ⟨?_, Nat.mod_lt d (by norm_num), ?_⟩
      · have hle : d - (a + 1) ≤ b - a := by omega
        have hdiv : (d - (a + 1)) / 210 ≤ (b - a) / 210 := Nat.div_le_div_right hle
        omega
      · unfold Nat.Coprime at hdcop ⊢
        rw [← Nat.gcd_rec 210 d, Nat.gcd_comm]
        exact hdcop
    have hinj : Set.InjOn f S := by
      intro d₁ hd₁ d₂ hd₂ hf
      simp only [S, Finset.mem_coe, Finset.mem_filter, Finset.mem_Ioc] at hd₁ hd₂
      have hq : (d₁ - (a + 1)) / 210 = (d₂ - (a + 1)) / 210 := congrArg Prod.fst hf
      have hr : d₁ % 210 = d₂ % 210 := congrArg Prod.snd hf
      have hdm1 : 210 * ((d₁ - (a + 1)) / 210) + (d₁ - (a + 1)) % 210 = d₁ - (a + 1) :=
        Nat.div_add_mod (d₁ - (a + 1)) 210
      have hdm2 : 210 * ((d₂ - (a + 1)) / 210) + (d₂ - (a + 1)) % 210 = d₂ - (a + 1) :=
        Nat.div_add_mod (d₂ - (a + 1)) 210
      have hmod1 : (d₁ - (a + 1)) % 210 < 210 := Nat.mod_lt _ (by norm_num)
      have hmod2 : (d₂ - (a + 1)) % 210 < 210 := Nat.mod_lt _ (by norm_num)
      have hdm1' : 210 * (d₁ / 210) + d₁ % 210 = d₁ := Nat.div_add_mod d₁ 210
      have hdm2' : 210 * (d₂ / 210) + d₂ % 210 = d₂ := Nat.div_add_mod d₂ 210
      omega
    have hcard : S.card ≤ T.card := Finset.card_le_card_of_injOn f hmaps hinj
    have hT : T.card = 48 * ((b - a) / 210 + 1) := by
      simp only [T, Finset.card_product, Finset.card_range, card_range_210_coprime, mul_comm]
    exact hcard.trans_eq hT

/-- **T121.2 (Log-Free `Wheel-210` Full-Octave `(D₁, 2 D₁]` Fejér Taper Harmonic Bound)**:
For every `1 ≤ D₁`, the `gcd(d, 210) = 1` harmonic penalty of the full-octave linear taper `(2 D₁ - d) / D₁`
on `(D₁, 2 D₁]` is bounded purely algebraically by `16 / 105 + 65 / D₁` (`≈ 0.1524`). -/
theorem sum_wheel210_octaveTaper_div_Ioc_le {D₁ : ℕ} (hD₁ : 1 ≤ D₁) :
    (∑ d ∈ (Finset.Ioc D₁ (2 * D₁)).filter (fun d ↦ Nat.Coprime d 210),
      (((2 * (D₁ : ℝ) - (d : ℝ)) / (D₁ : ℝ)) / (d : ℝ))) ≤
      16 / 105 + 65 / (D₁ : ℝ) := by
  let S := (Finset.Ioc D₁ (2 * D₁)).filter (fun d ↦ Nat.Coprime d 210)
  let S₁ := (Finset.Ioc D₁ (3 * D₁ / 2)).filter (fun d ↦ Nat.Coprime d 210)
  let S₂ := (Finset.Ioc (3 * D₁ / 2) (2 * D₁)).filter (fun d ↦ Nat.Coprime d 210)
  have hsplit : S = S₁ ∪ S₂ := by
    ext d
    simp only [S, S₁, S₂, Finset.mem_filter, Finset.mem_Ioc, Finset.mem_union]
    have hIoc : (D₁ < d ∧ d ≤ 2 * D₁) ↔
        (D₁ < d ∧ d ≤ 3 * D₁ / 2) ∨ (3 * D₁ / 2 < d ∧ d ≤ 2 * D₁) := by omega
    tauto
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro d h1 h2
    simp only [S₁, S₂, Finset.mem_filter, Finset.mem_Ioc] at h1 h2
    omega
  have hD₁_pos : (0 : ℝ) < (D₁ : ℝ) := by exact_mod_cast hD₁
  have hS₁_sum :
      (∑ d ∈ S₁, (((2 * (D₁ : ℝ) - (d : ℝ)) / (D₁ : ℝ)) / (d : ℝ))) ≤
        (S₁.card : ℝ) / (D₁ : ℝ) := by
    have hpt :
        (∑ d ∈ S₁, (((2 * (D₁ : ℝ) - (d : ℝ)) / (D₁ : ℝ)) / (d : ℝ))) ≤
          ∑ _d ∈ S₁, 1 / (D₁ : ℝ) := by
      refine Finset.sum_le_sum fun d hd ↦ ?_
      simp only [S₁, Finset.mem_filter, Finset.mem_Ioc] at hd
      have hd_ge : (D₁ : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd.1.1.le
      have hd_le : (d : ℝ) ≤ 2 * (D₁ : ℝ) := by exact_mod_cast (by omega : d ≤ 2 * D₁)
      have hnum_nn : 0 ≤ 2 * (D₁ : ℝ) - (d : ℝ) := by linarith
      have hnum_le : (2 * (D₁ : ℝ) - (d : ℝ)) / (D₁ : ℝ) ≤ 1 := by
        rw [div_le_one hD₁_pos]
        linarith
      have hterm_nn : 0 ≤ (2 * (D₁ : ℝ) - (d : ℝ)) / (D₁ : ℝ) :=
        div_nonneg hnum_nn hD₁_pos.le
      calc
        ((2 * (D₁ : ℝ) - (d : ℝ)) / (D₁ : ℝ)) / (d : ℝ)
            ≤ ((2 * (D₁ : ℝ) - (d : ℝ)) / (D₁ : ℝ)) / (D₁ : ℝ) :=
              div_le_div_of_nonneg_left hterm_nn hD₁_pos hd_ge
        _ ≤ 1 / (D₁ : ℝ) := div_le_div_of_nonneg_right hnum_le hD₁_pos.le
    rw [Finset.sum_const, nsmul_eq_mul, mul_one_div] at hpt
    exact hpt
  have hS₂_sum :
      (∑ d ∈ S₂, (((2 * (D₁ : ℝ) - (d : ℝ)) / (D₁ : ℝ)) / (d : ℝ))) ≤
        (S₂.card : ℝ) / (3 * (D₁ : ℝ)) := by
    have hpt :
        (∑ d ∈ S₂, (((2 * (D₁ : ℝ) - (d : ℝ)) / (D₁ : ℝ)) / (d : ℝ))) ≤
          ∑ _d ∈ S₂, 1 / (3 * (D₁ : ℝ)) := by
      refine Finset.sum_le_sum fun d hd ↦ ?_
      simp only [S₂, Finset.mem_filter, Finset.mem_Ioc] at hd
      have hd_lower : 3 * (D₁ : ℝ) ≤ 2 * (d : ℝ) := by
        exact_mod_cast (by omega : 3 * D₁ ≤ 2 * d)
      have hd_upper : (d : ℝ) ≤ 2 * (D₁ : ℝ) := by exact_mod_cast hd.1.2
      have hnum_nn : 0 ≤ 2 * (D₁ : ℝ) - (d : ℝ) := by linarith
      have hnum_le : (2 * (D₁ : ℝ) - (d : ℝ)) / (D₁ : ℝ) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ hD₁_pos (by norm_num : (0 : ℝ) < 2)]
        linarith
      have hden_le : 3 * (D₁ : ℝ) / 2 ≤ (d : ℝ) := by linarith
      have hden_pos : 0 < 3 * (D₁ : ℝ) / 2 := by positivity
      have hterm_nn : 0 ≤ (2 * (D₁ : ℝ) - (d : ℝ)) / (D₁ : ℝ) :=
        div_nonneg hnum_nn hD₁_pos.le
      calc
        ((2 * (D₁ : ℝ) - (d : ℝ)) / (D₁ : ℝ)) / (d : ℝ)
            ≤ ((2 * (D₁ : ℝ) - (d : ℝ)) / (D₁ : ℝ)) / (3 * (D₁ : ℝ) / 2) :=
              div_le_div_of_nonneg_left hterm_nn hden_pos hden_le
        _ ≤ (1 / 2) / (3 * (D₁ : ℝ) / 2) :=
              div_le_div_of_nonneg_right hnum_le hden_pos.le
        _ = 1 / (3 * (D₁ : ℝ)) := by ring
    rw [Finset.sum_const, nsmul_eq_mul, mul_one_div] at hpt
    exact hpt
  have hS₁_card : (S₁.card : ℝ) ≤ (4 / 35 : ℝ) * (D₁ : ℝ) + 48 := by
    have hc := card_Ioc_coprime_210_le D₁ (3 * D₁ / 2)
    have hmul : 210 * ((3 * D₁ / 2 - D₁) / 210) ≤ 3 * D₁ / 2 - D₁ :=
      Nat.mul_div_le (3 * D₁ / 2 - D₁) 210
    have hnat : 420 * ((3 * D₁ / 2 - D₁) / 210) ≤ D₁ := by omega
    have hreal : (((3 * D₁ / 2 - D₁) / 210 : ℕ) : ℝ) ≤ (D₁ : ℝ) / 420 := by
      have hcast : (420 : ℝ) * (((3 * D₁ / 2 - D₁) / 210 : ℕ) : ℝ) ≤ (D₁ : ℝ) := by
        exact_mod_cast hnat
      linarith
    have hc_real : (S₁.card : ℝ) ≤ 48 * ((((3 * D₁ / 2 - D₁) / 210 : ℕ) : ℝ) + 1) := by
      exact_mod_cast hc
    linarith
  have hS₂_card : (S₂.card : ℝ) ≤ (4 / 35 : ℝ) * (D₁ : ℝ) + 49 := by
    have hc := card_Ioc_coprime_210_le (3 * D₁ / 2) (2 * D₁)
    have hmul : 210 * ((2 * D₁ - 3 * D₁ / 2) / 210) ≤ 2 * D₁ - 3 * D₁ / 2 :=
      Nat.mul_div_le (2 * D₁ - 3 * D₁ / 2) 210
    have hnat : 420 * ((2 * D₁ - 3 * D₁ / 2) / 210) ≤ D₁ + 1 := by omega
    have hreal : (((2 * D₁ - 3 * D₁ / 2) / 210 : ℕ) : ℝ) ≤ ((D₁ : ℝ) + 1) / 420 := by
      have hcast : (420 : ℝ) * (((2 * D₁ - 3 * D₁ / 2) / 210 : ℕ) : ℝ) ≤ (D₁ : ℝ) + 1 := by
        exact_mod_cast hnat
      linarith
    have hc_real : (S₂.card : ℝ) ≤ 48 * ((((2 * D₁ - 3 * D₁ / 2) / 210 : ℕ) : ℝ) + 1) := by
      exact_mod_cast hc
    linarith
  have h1 : (S₁.card : ℝ) / (D₁ : ℝ) ≤ 4 / 35 + 48 / (D₁ : ℝ) := by
    calc
      (S₁.card : ℝ) / (D₁ : ℝ) ≤ ((4 / 35 : ℝ) * (D₁ : ℝ) + 48) / (D₁ : ℝ) :=
        div_le_div_of_nonneg_right hS₁_card hD₁_pos.le
      _ = 4 / 35 + 48 / (D₁ : ℝ) := by
        field_simp [hD₁_pos.ne']
  have h2 : (S₂.card : ℝ) / (3 * (D₁ : ℝ)) ≤ 4 / 105 + (49 / 3 : ℝ) / (D₁ : ℝ) := by
    calc
      (S₂.card : ℝ) / (3 * (D₁ : ℝ)) ≤ ((4 / 35 : ℝ) * (D₁ : ℝ) + 49) / (3 * (D₁ : ℝ)) :=
        div_le_div_of_nonneg_right hS₂_card (by positivity)
      _ = 4 / 105 + (49 / 3 : ℝ) / (D₁ : ℝ) := by
        field_simp [hD₁_pos.ne']
        ring
  have h3 : 4 / 35 + 48 / (D₁ : ℝ) + (4 / 105 + (49 / 3 : ℝ) / (D₁ : ℝ)) ≤
      16 / 105 + 65 / (D₁ : ℝ) := by
    have hinv_nn : (0 : ℝ) ≤ 1 / (D₁ : ℝ) := by positivity
    have hcoeff : (48 + 49 / 3 : ℝ) ≤ 65 := by norm_num
    have hmul := mul_le_mul_of_nonneg_right hcoeff hinv_nn
    linarith [show 48 / (D₁ : ℝ) + (49 / 3 : ℝ) / (D₁ : ℝ) = (48 + 49 / 3 : ℝ) * (1 / (D₁ : ℝ)) by ring,
      show 65 / (D₁ : ℝ) = 65 * (1 / (D₁ : ℝ)) by ring]
  change (∑ d ∈ S, (((2 * (D₁ : ℝ) - (d : ℝ)) / (D₁ : ℝ)) / (d : ℝ))) ≤
    16 / 105 + 65 / (D₁ : ℝ)
  rw [hsplit, Finset.sum_union hdisj]
  linarith

/-- **T121.3 (Filtered Zero-Floor-Error Weighted Chebyshev Remainder Monotonicity Inequality)**:
For any decidable predicate `P : ℕ → Prop`, `1 ≤ a`, `a ≤ D₁ + 1`, `D₁ ≤ D₂`, `L ≤ U`, and weight `w : ℕ → ℝ`
equal to `1` on `(Icc a D₁).filter P` and nonnegative on `(Ioc D₁ D₂).filter P`, monotonicity of `Chebyshev.psi`
bounds the sharp-cutoff filtered sum by the smooth-tapered filtered sum plus `(U - L) * ∑ w(d)/d`. -/
theorem sum_filtered_chebyshevPsiRemainder_diff_le_weighted_add_harmonic
    (P : ℕ → Prop) [DecidablePred P]
    {L U a D₁ D₂ : ℕ} (hLU : L ≤ U) (ha : 1 ≤ a) (haD : a ≤ D₁ + 1) (hD : D₁ ≤ D₂)
    (w : ℕ → ℝ)
    (hw_one : ∀ d ∈ (Finset.Icc a D₁).filter P, w d = 1)
    (hw_nn : ∀ d ∈ (Finset.Ioc D₁ D₂).filter P, 0 ≤ w d) :
    (∑ d ∈ (Finset.Icc a D₁).filter P,
      (chebyshevPsiRemainder ((U : ℝ) / (d : ℝ)) -
        chebyshevPsiRemainder ((L : ℝ) / (d : ℝ)))) ≤
    (∑ d ∈ (Finset.Icc a D₂).filter P,
      w d * (chebyshevPsiRemainder ((U : ℝ) / (d : ℝ)) -
        chebyshevPsiRemainder ((L : ℝ) / (d : ℝ)))) +
    ((U - L : ℕ) : ℝ) * ∑ d ∈ (Finset.Ioc D₁ D₂).filter P, w d / (d : ℝ) := by
  have _ := ha
  have hsplit :
      (Finset.Icc a D₂).filter P =
        (Finset.Icc a D₁).filter P ∪ (Finset.Ioc D₁ D₂).filter P := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]
    have hIcc : (a ≤ d ∧ d ≤ D₂) ↔ (a ≤ d ∧ d ≤ D₁) ∨ (D₁ < d ∧ d ≤ D₂) := by omega
    tauto
  have hdisj : Disjoint ((Finset.Icc a D₁).filter P) ((Finset.Ioc D₁ D₂).filter P) := by
    rw [Finset.disjoint_left]
    intro d hd1 hd2
    simp only [Finset.mem_filter, Finset.mem_Icc] at hd1
    simp only [Finset.mem_filter, Finset.mem_Ioc] at hd2
    omega
  have h1 :
      (∑ d ∈ (Finset.Icc a D₁).filter P,
        w d * (chebyshevPsiRemainder ((U : ℝ) / (d : ℝ)) -
          chebyshevPsiRemainder ((L : ℝ) / (d : ℝ)))) =
      ∑ d ∈ (Finset.Icc a D₁).filter P,
        (chebyshevPsiRemainder ((U : ℝ) / (d : ℝ)) -
          chebyshevPsiRemainder ((L : ℝ) / (d : ℝ))) := by
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    rw [hw_one d hd, one_mul]
  have h2 :
      0 ≤ (∑ d ∈ (Finset.Ioc D₁ D₂).filter P,
          w d * (chebyshevPsiRemainder ((U : ℝ) / (d : ℝ)) -
            chebyshevPsiRemainder ((L : ℝ) / (d : ℝ)))) +
        ((U - L : ℕ) : ℝ) * ∑ d ∈ (Finset.Ioc D₁ D₂).filter P, w d / (d : ℝ) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_nonneg fun d hd ↦ ?_
    have hd_mem := hd
    simp only [Finset.mem_filter, Finset.mem_Ioc] at hd_mem
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
    have hid :
        w d * (chebyshevPsiRemainder ((U : ℝ) / (d : ℝ)) -
          chebyshevPsiRemainder ((L : ℝ) / (d : ℝ))) +
          ((U - L : ℕ) : ℝ) * (w d / (d : ℝ)) =
        w d * (Chebyshev.psi ((U : ℝ) / (d : ℝ)) - Chebyshev.psi ((L : ℝ) / (d : ℝ))) := by
      unfold chebyshevPsiRemainder
      rw [Nat.cast_sub hLU]
      ring
    rw [hid]
    refine mul_nonneg (hw_nn d hd) ?_
    have hle : (L : ℝ) / (d : ℝ) ≤ (U : ℝ) / (d : ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast hLU) hd_pos.le
    exact sub_nonneg.mpr (Chebyshev.psi_mono hle)
  rw [hsplit, Finset.sum_union hdisj, h1]
  linarith

/-- **T121.4 (Endgame Gateway `3P⁶` — Unconditional `θ = 9 / 16` Zero-Collar Full-Octave `(D₁, 2 D₁]` Fejér-Tapered `Wheel-210` `(7 / 10) * H` Gateway)**:
Combines `T119.5` (`θ = 9 / 16` zero-collar `Wheel-210` `(9 / 10) * H` gateway) with `T121.2`–`T121.3`
(`16 / 105 + 65 / D₁ ≤ 1 / 5` for `D₁ ≥ 3000`), reducing `AndricaAt n` unconditionally to `(7 / 10) * H = 0.70 H`
on the full-octave smooth-tapered `gcd(d, 210) = 1` Chebyshev remainder sum at `D₁ = p_n / ⌊(p_n / 210)^{9/16}⌋ ≈ p_n^{7/16}`. -/
theorem exists_unconditional_wheel210_nine_sixteenths_octaveTapered_gateway :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      let D₁ := nthPrime n / Nat.floor (((nthPrime n / 210 : ℕ) : ℝ) ^ (9 / 16 : ℝ))
      (∑ d ∈ (Finset.Icc 11 (2 * D₁)).filter (fun d ↦ Nat.Coprime d 210),
        andricaOctaveTaperWeight D₁ d *
          (chebyshevPsiRemainder ((counterexampleUpper n : ℝ) / (d : ℝ)) -
            chebyshevPsiRemainder ((nthPrime n : ℝ) / (d : ℝ)))) ≤
        (7 / 10 : ℝ) * (andricaSpan n : ℝ) →
      AndricaAt n := by
  obtain ⟨N₁, hN₁⟩ := exists_unconditional_wheel210_nine_sixteenths_zeroCollar_gateway
  have hp_atTop : Filter.Tendsto (fun n : ℕ ↦ (nthPrime n : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop.comp
      (Nat.nth_strictMono Nat.infinite_setOfPred_prime).tendsto_atTop
  have hL210_atTop :
      Filter.Tendsto (fun n : ℕ ↦ ((nthPrime n / 210 : ℕ) : ℝ)) Filter.atTop Filter.atTop := by
    refine Filter.tendsto_atTop_atTop.mpr fun B ↦ ?_
    obtain ⟨M, hM⟩ := Filter.tendsto_atTop_atTop.mp hp_atTop (210 * B + 210)
    refine ⟨M, fun n hn ↦ ?_⟩
    have h1 := hM n hn
    have h2 : (nthPrime n : ℝ) ≤ 210 * ((nthPrime n / 210 : ℕ) : ℝ) + 209 := by
      have : nthPrime n ≤ 210 * (nthPrime n / 210) + 209 := by omega
      exact_mod_cast this
    linarith
  have hrpow7_atTop :
      Filter.Tendsto (fun n : ℕ ↦ ((nthPrime n / 210 : ℕ) : ℝ) ^ (7 / 16 : ℝ))
        Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 7 / 16)).comp hL210_atTop
  have hev : ∀ᶠ n in Filter.atTop,
      (16 : ℝ) ≤ ((nthPrime n / 210 : ℕ) : ℝ) ∧
        (3000 : ℝ) ≤ ((nthPrime n / 210 : ℕ) : ℝ) ^ (7 / 16 : ℝ) :=
    (hL210_atTop.eventually_ge_atTop 16).and (hrpow7_atTop.eventually_ge_atTop 3000)
  obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp hev
  refine ⟨max N₁ N₂, fun n hn htap ↦ ?_⟩
  rcases hN₂ n (le_trans (le_max_right N₁ N₂) hn) with ⟨hL16, hL3000⟩
  set p := nthPrime n
  set U := counterexampleUpper n
  set H := andricaSpan n
  set K₁ := Nat.floor (((p / 210 : ℕ) : ℝ) ^ (9 / 16 : ℝ))
  set D₁ := p / K₁
  have hL_pos : (0 : ℝ) < ((p / 210 : ℕ) : ℝ) := by linarith
  have hK1_pos : 0 < K₁ :=
    Nat.floor_pos.mpr (Real.one_le_rpow (by linarith) (by norm_num))
  have hK1_pos_R : (0 : ℝ) < (K₁ : ℝ) := by exact_mod_cast hK1_pos
  have hK1_le : (K₁ : ℝ) ≤ ((p / 210 : ℕ) : ℝ) ^ (9 / 16 : ℝ) :=
    Nat.floor_le (Real.rpow_nonneg hL_pos.le _)
  have hD1_ge_3000 : 3000 ≤ D₁ := by
    have h1 : ((p / 210 : ℕ) : ℝ) ^ (7 / 16 : ℝ) ≤ ((p / 210 : ℕ) : ℝ) / (K₁ : ℝ) := by
      have ha : ((p / 210 : ℕ) : ℝ) / ((p / 210 : ℕ) : ℝ) ^ (9 / 16 : ℝ) ≤
          ((p / 210 : ℕ) : ℝ) / (K₁ : ℝ) :=
        div_le_div_of_nonneg_left hL_pos.le hK1_pos_R hK1_le
      have hb : ((p / 210 : ℕ) : ℝ) / ((p / 210 : ℕ) : ℝ) ^ (9 / 16 : ℝ) =
          ((p / 210 : ℕ) : ℝ) ^ (7 / 16 : ℝ) := by
        rw [show ((p / 210 : ℕ) : ℝ) / ((p / 210 : ℕ) : ℝ) ^ (9 / 16 : ℝ) =
            ((p / 210 : ℕ) : ℝ) ^ (1 : ℝ) / ((p / 210 : ℕ) : ℝ) ^ (9 / 16 : ℝ) by rw [Real.rpow_one],
          ← Real.rpow_sub hL_pos]
        norm_num
      linarith only [ha, hb]
    have h2 : (3000 : ℝ) * (K₁ : ℝ) ≤ (p : ℝ) := by
      have h2' : (3000 : ℝ) ≤ ((p / 210 : ℕ) : ℝ) / (K₁ : ℝ) := le_trans hL3000 h1
      have h3 : (3000 : ℝ) * (K₁ : ℝ) ≤ ((p / 210 : ℕ) : ℝ) := (le_div_iff₀ hK1_pos_R).mp h2'
      have h4 : ((p / 210 : ℕ) : ℝ) ≤ (p : ℝ) := by exact_mod_cast Nat.div_le_self p 210
      linarith only [h3, h4]
    have h2_nat : 3000 * K₁ ≤ p := by exact_mod_cast h2
    exact (Nat.le_div_iff_mul_le hK1_pos).mpr (by linarith only [h2_nat])
  have hD1_ge1 : 1 ≤ D₁ := by omega
  have hU_eq : U = p + H := by
    dsimp only [U, p, H]
    rw [counterexampleUpper_eq]
    unfold andricaSpan
    omega
  have hp_le_U : p ≤ U := by omega
  have hU_sub : U - p = H := by omega
  have hw_one : ∀ d ∈ (Finset.Icc 11 D₁).filter (fun d ↦ Nat.Coprime d 210),
      andricaOctaveTaperWeight D₁ d = 1 := by
    intro d hd
    simp only [Finset.mem_filter, Finset.mem_Icc] at hd
    unfold andricaOctaveTaperWeight
    split_ifs <;> first | rfl | omega
  have hw_Ioc : ∀ d ∈ (Finset.Ioc D₁ (2 * D₁)).filter (fun d ↦ Nat.Coprime d 210),
      andricaOctaveTaperWeight D₁ d = (2 * (D₁ : ℝ) - (d : ℝ)) / (D₁ : ℝ) := by
    intro d hd
    simp only [Finset.mem_filter, Finset.mem_Ioc] at hd
    unfold andricaOctaveTaperWeight
    split_ifs <;> first | omega | rfl
  have hw_nn : ∀ d ∈ (Finset.Ioc D₁ (2 * D₁)).filter (fun d ↦ Nat.Coprime d 210),
      0 ≤ andricaOctaveTaperWeight D₁ d := by
    intro d hd
    rw [hw_Ioc d hd]
    simp only [Finset.mem_filter, Finset.mem_Ioc] at hd
    have hD1_pos : (0 : ℝ) < (D₁ : ℝ) := by exact_mod_cast hD1_ge1
    have hd_le : (d : ℝ) ≤ 2 * (D₁ : ℝ) := by exact_mod_cast hd.1.2
    exact div_nonneg (by linarith only [hd_le]) hD1_pos.le
  have hmain := sum_filtered_chebyshevPsiRemainder_diff_le_weighted_add_harmonic
    (fun d ↦ Nat.Coprime d 210) hp_le_U (by omega : 1 ≤ 11) (by omega : 11 ≤ D₁ + 1)
    (by omega : D₁ ≤ 2 * D₁) (andricaOctaveTaperWeight D₁) hw_one hw_nn
  have hharm_eq :
      (∑ d ∈ (Finset.Ioc D₁ (2 * D₁)).filter (fun d ↦ Nat.Coprime d 210),
        andricaOctaveTaperWeight D₁ d / (d : ℝ)) =
      ∑ d ∈ (Finset.Ioc D₁ (2 * D₁)).filter (fun d ↦ Nat.Coprime d 210),
        (((2 * (D₁ : ℝ) - (d : ℝ)) / (D₁ : ℝ)) / (d : ℝ)) := by
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    rw [hw_Ioc d hd]
  have hharm_le :
      (∑ d ∈ (Finset.Ioc D₁ (2 * D₁)).filter (fun d ↦ Nat.Coprime d 210),
        andricaOctaveTaperWeight D₁ d / (d : ℝ)) ≤ 1 / 5 := by
    rw [hharm_eq]
    have h1 := sum_wheel210_octaveTaper_div_Ioc_le hD1_ge1
    have hD1_pos : (0 : ℝ) < (D₁ : ℝ) := by exact_mod_cast hD1_ge1
    have h3000_R : (3000 : ℝ) ≤ (D₁ : ℝ) := by exact_mod_cast hD1_ge_3000
    have h65_le : 65 / (D₁ : ℝ) ≤ 65 / 3000 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) h3000_R
    linarith only [h1, h65_le]
  have hH_nn : (0 : ℝ) ≤ (H : ℝ) := Nat.cast_nonneg _
  have hsharp :
      (∑ d ∈ (Finset.Icc 11 D₁).filter (fun d ↦ Nat.Coprime d 210),
        (chebyshevPsiRemainder ((U : ℝ) / (d : ℝ)) -
          chebyshevPsiRemainder ((p : ℝ) / (d : ℝ)))) ≤
        (9 / 10 : ℝ) * (H : ℝ) := by
    rw [hU_sub] at hmain
    have hmul :
        (H : ℝ) *
          (∑ d ∈ (Finset.Ioc D₁ (2 * D₁)).filter (fun d ↦ Nat.Coprime d 210),
            andricaOctaveTaperWeight D₁ d / (d : ℝ)) ≤
          (H : ℝ) * (1 / 5) :=
      mul_le_mul_of_nonneg_left hharm_le hH_nn
    have htap' :
        (∑ d ∈ (Finset.Icc 11 (2 * D₁)).filter (fun d ↦ Nat.Coprime d 210),
          andricaOctaveTaperWeight D₁ d *
            (chebyshevPsiRemainder ((U : ℝ) / (d : ℝ)) -
              chebyshevPsiRemainder ((p : ℝ) / (d : ℝ)))) ≤
          (7 / 10 : ℝ) * (H : ℝ) := htap
    linarith only [hmain, hmul, htap']
  exact hN₁ n (le_trans (le_max_left N₁ N₂) hn) hsharp

end Andrica
