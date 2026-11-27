import Andrica.VaughanIdentityAndL2

/-!
# Generalized Zero-Sum Boundary Vaughan Identity (`T133`)

Formalizes the generalized Vaughan decomposition with arbitrary Möbius-type weight `μ_tilde : ℕ → ℝ`
and its boundary-adjusted specialization `zeroSumMoebiusWeight V_top`, for which
`∑_{a = 1}^{V_top} zeroSumMoebiusWeight V_top a / a = 0` holds identically:
1. `gen_vaughan_vonMangoldt_eq`:
   Exact pointwise Vaughan identity for any `μ_tilde : ℕ → ℝ` (`μ_tilde 0 = 0`) and `V < k`.
2. `zeroSumMoebiusWeight_properties`:
   Exact harmonic cancellation `∑_{a = 1}^{V_top} μ̃(a) / a = 0`, support `[1, V_top]`, and
   `genVaughanBeta (zeroSumMoebiusWeight V_top) v = 0` for all `1 ≤ v < V_top`.
3. `sum_genVaughanTypeICoeff_zeroSum_div_eq_zero`:
   Exact Type-`I_2` harmonic cancellation `∑_{c = 1}^{V_top * V} genVaughanTypeICoeff V μ̃ c / c = 0`.
-/

namespace Andrica

/-- Generalized Vaughan Type-`I_2` convolution coefficient `(μ_tilde * Λ_{≤ V})(c)`. -/
noncomputable def genVaughanTypeICoeff (V : ℕ) (μ_tilde : ℕ → ℝ) (c : ℕ) : ℝ :=
  ∑ ab ∈ c.divisorsAntidiagonal.filter (fun ab ↦ ab.2 ≤ V),
    μ_tilde ab.1 * ArithmeticFunction.vonMangoldt ab.2

/-- Generalized Vaughan Type-`II` cofactor weight `(μ_tilde * ζ - 1)(v)`. -/
noncomputable def genVaughanBeta (μ_tilde : ℕ → ℝ) (v : ℕ) : ℝ :=
  (∑ a ∈ v.divisors, μ_tilde a) - if v = 1 then 1 else 0

/-- Zero-sum boundary-adjusted Möbius weight supported on `[1, V_top]`. -/
noncomputable def zeroSumMoebiusWeight (V_top a : ℕ) : ℝ :=
  if 1 ≤ a ∧ a < V_top then (ArithmeticFunction.moebius a : ℝ)
  else if a = V_top then
    -(V_top : ℝ) * ∑ j ∈ Finset.Ico 1 V_top, (ArithmeticFunction.moebius j : ℝ) / (j : ℝ)
  else 0

/-- **T133.1 (Exact Generalized Pointwise Vaughan Identity)**:
For any `μ_tilde : ℕ → ℝ` with `μ_tilde 0 = 0` and any `V < k`, `Λ(k)` decomposes into `(μ_tilde * log)(k)`
minus `(genVaughanTypeICoeff * 1)(k)` minus `(Λ_{> V} * genVaughanBeta)(k)`. -/
theorem gen_vaughan_vonMangoldt_eq {V k : ℕ} (μ_tilde : ℕ → ℝ)
    (h0 : μ_tilde 0 = 0) (hk : V < k) :
    ArithmeticFunction.vonMangoldt k =
      (∑ ab ∈ k.divisorsAntidiagonal, μ_tilde ab.1 * Real.log (ab.2 : ℝ)) -
      (∑ cm ∈ k.divisorsAntidiagonal, genVaughanTypeICoeff V μ_tilde cm.1) -
      (∑ uv ∈ k.divisorsAntidiagonal.filter (fun uv ↦ V < uv.1),
        ArithmeticFunction.vonMangoldt uv.1 * genVaughanBeta μ_tilde uv.2) := by
  have hk0 : k ≠ 0 := by omega
  let M : ArithmeticFunction ℝ := ⟨μ_tilde, h0⟩
  let ΛV : ArithmeticFunction ℝ :=
    ⟨fun n ↦ if 1 ≤ n ∧ n ≤ V then ArithmeticFunction.vonMangoldt n else 0, by simp⟩
  let ζR : ArithmeticFunction ℝ := (ArithmeticFunction.zeta : ArithmeticFunction ℝ)
  let B_fn : ArithmeticFunction ℝ := M * ζR - 1
  have halg :
      (ArithmeticFunction.vonMangoldt - ΛV) * B_fn =
        M * (ζR * ArithmeticFunction.vonMangoldt) -
        (M * ΛV) * ζR -
        ArithmeticFunction.vonMangoldt +
        ΛV := by
    dsimp [B_fn]
    ring
  have hval := congr_arg (fun f : ArithmeticFunction ℝ ↦ f k) halg
  have hζΛ : ζR * ArithmeticFunction.vonMangoldt = ArithmeticFunction.log :=
    ArithmeticFunction.zeta_mul_vonMangoldt
  have hΛVk : ΛV k = 0 := by
    change (if 1 ≤ k ∧ k ≤ V then ArithmeticFunction.vonMangoldt k else 0) = 0
    simp [Nat.not_le.mpr hk]
  have hMlog :
      (M * (ζR * ArithmeticFunction.vonMangoldt)) k =
        ∑ ab ∈ k.divisorsAntidiagonal, μ_tilde ab.1 * Real.log (ab.2 : ℝ) := by
    rw [hζΛ, ArithmeticFunction.mul_apply]
    refine Finset.sum_congr rfl fun ab _ ↦ ?_
    change μ_tilde ab.1 * ArithmeticFunction.log ab.2 = μ_tilde ab.1 * Real.log (ab.2 : ℝ)
    rw [ArithmeticFunction.log_apply]
  have hMΛV : ∀ c : ℕ, c ≠ 0 → (M * ΛV) c = genVaughanTypeICoeff V μ_tilde c := by
    intro c hc0
    rw [ArithmeticFunction.mul_apply]
    unfold genVaughanTypeICoeff
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun ab hab ↦ ?_
    rw [Nat.mem_divisorsAntidiagonal] at hab
    have hb1 : 1 ≤ ab.2 := Nat.pos_of_ne_zero (fun h ↦ hc0 (by simpa [h] using hab.1.symm))
    change μ_tilde ab.1 *
        (if 1 ≤ ab.2 ∧ ab.2 ≤ V then ArithmeticFunction.vonMangoldt ab.2 else 0) =
      if ab.2 ≤ V then μ_tilde ab.1 * ArithmeticFunction.vonMangoldt ab.2 else 0
    split_ifs with h1 h2 h2
    · rfl
    · exact False.elim (h2 h1.2)
    · exact False.elim (h1 ⟨hb1, h2⟩)
    · simp
  have hI_term :
      ((M * ΛV) * ζR) k =
        ∑ cm ∈ k.divisorsAntidiagonal, genVaughanTypeICoeff V μ_tilde cm.1 := by
    rw [ArithmeticFunction.mul_apply]
    refine Finset.sum_congr rfl fun cm hcm ↦ ?_
    rw [Nat.mem_divisorsAntidiagonal] at hcm
    have hc0 : cm.1 ≠ 0 := fun h ↦ hk0 (by simpa [h] using hcm.1.symm)
    have hm0 : cm.2 ≠ 0 := fun h ↦ hk0 (by simpa [h] using hcm.1.symm)
    have hζm : ζR cm.2 = 1 := by simp [ζR, hm0]
    rw [hζm, mul_one, hMΛV cm.1 hc0]
  have hB_eq : ∀ v : ℕ, 1 ≤ v → B_fn v = genVaughanBeta μ_tilde v := by
    intro v _
    dsimp [B_fn]
    change (M * ζR) v - (1 : ArithmeticFunction ℝ) v = genVaughanBeta μ_tilde v
    rw [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply]
    unfold genVaughanBeta
    rfl
  have hLHS :
      ((ArithmeticFunction.vonMangoldt - ΛV) * B_fn) k =
        ∑ uv ∈ k.divisorsAntidiagonal.filter (fun uv ↦ V < uv.1),
          ArithmeticFunction.vonMangoldt uv.1 * genVaughanBeta μ_tilde uv.2 := by
    rw [ArithmeticFunction.mul_apply, Finset.sum_filter]
    refine Finset.sum_congr rfl fun uv huv ↦ ?_
    rw [Nat.mem_divisorsAntidiagonal] at huv
    have hu1 : 1 ≤ uv.1 := Nat.pos_of_ne_zero (fun h ↦ hk0 (by simpa [h] using huv.1.symm))
    have hv1 : 1 ≤ uv.2 := Nat.pos_of_ne_zero (fun h ↦ hk0 (by simpa [h] using huv.1.symm))
    change (ArithmeticFunction.vonMangoldt uv.1 -
        (if 1 ≤ uv.1 ∧ uv.1 ≤ V then ArithmeticFunction.vonMangoldt uv.1 else 0)) *
        B_fn uv.2 =
      if V < uv.1 then ArithmeticFunction.vonMangoldt uv.1 * genVaughanBeta μ_tilde uv.2 else 0
    rw [hB_eq uv.2 hv1]
    by_cases hV1 : V < uv.1
    · have hnot : ¬(1 ≤ uv.1 ∧ uv.1 ≤ V) := fun h ↦ by omega
      simp [hV1, hnot]
    · have hle : uv.1 ≤ V := Nat.le_of_not_gt hV1
      simp [hV1, hu1, hle]
  change ((ArithmeticFunction.vonMangoldt - ΛV) * B_fn) k =
    (M * (ζR * ArithmeticFunction.vonMangoldt)) k -
      ((M * ΛV) * ζR) k -
      ArithmeticFunction.vonMangoldt k +
      ΛV k at hval
  rw [hLHS, hMlog, hI_term, hΛVk] at hval
  linarith

/-- **T133.2 (Exact Harmonic Vanishing, Support & Low-Divisor Annihilation of `zeroSumMoebiusWeight`)**:
For `2 ≤ V_top`, `∑_{a=1}^{V_top} μ̃(a) / a = 0`, `μ̃(a) = 0` for `V_top < a`, and `genVaughanBeta μ̃ v = 0` for `1 ≤ v < V_top`. -/
theorem zeroSumMoebiusWeight_properties {V_top : ℕ} (hV : 2 ≤ V_top) :
    (∑ a ∈ Finset.Icc 1 V_top, zeroSumMoebiusWeight V_top a / (a : ℝ)) = 0 ∧
      (∀ a : ℕ, V_top < a → zeroSumMoebiusWeight V_top a = 0) ∧
      (∀ v : ℕ, 1 ≤ v → v < V_top → genVaughanBeta (zeroSumMoebiusWeight V_top) v = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · have hsplit : Finset.Icc 1 V_top = insert V_top (Finset.Ico 1 V_top) := by
      ext a
      simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]
      omega
    have hnotmem : V_top ∉ Finset.Ico 1 V_top := by simp
    rw [hsplit, Finset.sum_insert hnotmem]
    have htop :
        zeroSumMoebiusWeight V_top V_top / (V_top : ℝ) =
          -(∑ j ∈ Finset.Ico 1 V_top, (ArithmeticFunction.moebius j : ℝ) / (j : ℝ)) := by
      unfold zeroSumMoebiusWeight
      have hVpos : (V_top : ℝ) ≠ 0 := by positivity
      simp
      field_simp [hVpos]
    have hico :
        (∑ j ∈ Finset.Ico 1 V_top, zeroSumMoebiusWeight V_top j / (j : ℝ)) =
          ∑ j ∈ Finset.Ico 1 V_top, (ArithmeticFunction.moebius j : ℝ) / (j : ℝ) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_Ico] at hj
      unfold zeroSumMoebiusWeight
      simp [hj.1, hj.2]
    rw [htop, hico]
    ring
  · intro a ha
    unfold zeroSumMoebiusWeight
    have hnot1 : ¬(1 ≤ a ∧ a < V_top) := fun h ↦ by omega
    have hnot2 : a ≠ V_top := by omega
    simp [hnot1, hnot2]
  · intro v hv1 hv2
    unfold genVaughanBeta
    have hsum :
        (∑ a ∈ v.divisors, zeroSumMoebiusWeight V_top a) =
          ∑ a ∈ v.divisors, (ArithmeticFunction.moebius a : ℝ) := by
      refine Finset.sum_congr rfl fun a ha ↦ ?_
      have ha1 : 1 ≤ a := Nat.pos_of_mem_divisors ha
      have haV : a < V_top := lt_of_le_of_lt (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_divisors ha)) hv2
      unfold zeroSumMoebiusWeight
      simp [ha1, haV]
    rw [hsum]
    have hμζ :
        ((ArithmeticFunction.moebius : ArithmeticFunction ℝ) *
          (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) = (1 : ArithmeticFunction ℝ) :=
      ArithmeticFunction.coe_moebius_mul_coe_zeta
    have hval := congr_arg (fun f : ArithmeticFunction ℝ ↦ f v) hμζ
    rw [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at hval
    have hval' :
        (∑ a ∈ v.divisors, (ArithmeticFunction.moebius a : ℝ)) = if v = 1 then 1 else 0 := by
      simpa using hval
    rw [hval', sub_self]

/-- **T133.3 (Exact Convolution Harmonic Vanishing `∑_{c=1}^{V_top * V} (μ̃ * Λ_{≤ V})(c) / c = 0`)**:
Annihilates the second Type-I logarithmic main-term sum identically alongside `∑ μ̃(a) / a = 0`. -/
theorem sum_genVaughanTypeICoeff_zeroSum_div_eq_zero {V V_top : ℕ}
    (hV : 1 ≤ V) (hVt : 2 ≤ V_top) :
    (∑ c ∈ Finset.Icc 1 (V_top * V),
      genVaughanTypeICoeff V (zeroSumMoebiusWeight V_top) c / (c : ℝ)) = 0 := by
  have _ : 1 ≤ V_top * V := Nat.mul_pos (by omega) hV
  have hw := zeroSumMoebiusWeight_properties hVt
  have hsum_w : (∑ a ∈ Finset.Icc 1 V_top, zeroSumMoebiusWeight V_top a / (a : ℝ)) = 0 := hw.1
  have hsupp : ∀ a : ℕ, V_top < a → zeroSumMoebiusWeight V_top a = 0 := hw.2.1
  have hprod :
      (∑ c ∈ Finset.Icc 1 (V_top * V),
        ∑ ab ∈ (Finset.Icc 1 V_top ×ˢ Finset.Icc 1 V).filter (fun ab ↦ ab.1 * ab.2 = c),
          (zeroSumMoebiusWeight V_top ab.1 / (ab.1 : ℝ)) *
            (ArithmeticFunction.vonMangoldt ab.2 / (ab.2 : ℝ))) = 0 := by
    rw [Finset.sum_fiberwise_of_maps_to (fun ab hab ↦ ?_)]
    · rw [Finset.sum_product]
      have hfact :
          (∑ a ∈ Finset.Icc 1 V_top, ∑ b ∈ Finset.Icc 1 V,
            (zeroSumMoebiusWeight V_top a / (a : ℝ)) *
              (ArithmeticFunction.vonMangoldt b / (b : ℝ))) =
            (∑ a ∈ Finset.Icc 1 V_top, zeroSumMoebiusWeight V_top a / (a : ℝ)) *
              (∑ b ∈ Finset.Icc 1 V, ArithmeticFunction.vonMangoldt b / (b : ℝ)) := by
        simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [hfact, hsum_w, zero_mul]
    · simp only [Finset.mem_product, Finset.mem_Icc] at hab ⊢
      exact ⟨Nat.mul_pos hab.1.1 hab.2.1, Nat.mul_le_mul hab.1.2 hab.2.2⟩
  rw [← hprod]
  refine Finset.sum_congr rfl fun c hc ↦ ?_
  rw [Finset.mem_Icc] at hc
  have hc0 : c ≠ 0 := by omega
  unfold genVaughanTypeICoeff
  rw [Finset.sum_div]
  have h_eq1 :
      (∑ ab ∈ c.divisorsAntidiagonal.filter (fun ab ↦ ab.2 ≤ V),
        zeroSumMoebiusWeight V_top ab.1 * ArithmeticFunction.vonMangoldt ab.2 / (c : ℝ)) =
      ∑ ab ∈ c.divisorsAntidiagonal.filter (fun ab ↦ ab.1 ≤ V_top ∧ ab.2 ≤ V),
        (zeroSumMoebiusWeight V_top ab.1 / (ab.1 : ℝ)) *
          (ArithmeticFunction.vonMangoldt ab.2 / (ab.2 : ℝ)) := by
    rw [Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun ab hab ↦ ?_
    rw [Nat.mem_divisorsAntidiagonal] at hab
    have hcreal : (c : ℝ) = (ab.1 : ℝ) * (ab.2 : ℝ) := by
      exact_mod_cast hab.1.symm
    by_cases hb : ab.2 ≤ V
    · by_cases ha : ab.1 ≤ V_top
      · simp [ha, hb, hcreal]
        ring
      · have hw0 : zeroSumMoebiusWeight V_top ab.1 = 0 := hsupp ab.1 (Nat.lt_of_not_ge ha)
        simp [ha, hb, hw0]
    · simp [hb]
  rw [h_eq1]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext ab
  simp only [Finset.mem_filter, Nat.mem_divisorsAntidiagonal, Finset.mem_product, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨hab_mul, hne⟩, ha, hb⟩
    have ha1 : 1 ≤ ab.1 := Nat.pos_of_ne_zero (fun h ↦ hne (by simpa [h] using hab_mul.symm))
    have hb1 : 1 ≤ ab.2 := Nat.pos_of_ne_zero (fun h ↦ hne (by simpa [h] using hab_mul.symm))
    exact ⟨⟨⟨ha1, ha⟩, ⟨hb1, hb⟩⟩, hab_mul⟩
  · rintro ⟨⟨⟨_, ha⟩, ⟨_, hb⟩⟩, hab_mul⟩
    exact ⟨⟨hab_mul, hc0⟩, ha, hb⟩

end Andrica
