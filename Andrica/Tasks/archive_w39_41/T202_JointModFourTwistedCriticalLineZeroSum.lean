import Andrica.DirichletPolyTwistedSecondDiffZeroSum
import Andrica.JointModFourTwistedResonantScalingGateway

/-!
# Task `T202` — Pole-Free Character Twisted Critical-Line Zero Sum & Global `D₀ ≤ ⌊p⌋₊` Joint `(ζ, L(·, χ_{-4}))` Gateway `1I`

Isolated Neon proof task (`Andrica/Tasks/T202_JointModFourTwistedCriticalLineZeroSum.lean`).
Read `Andrica/DirichletPolyTwistedSecondDiffZeroSum.lean` (`T191` — COMPLETE BLUEPRINT for `T202.2`–`T202.3`!),
`Andrica/JointModFourFactorizedResonantGateway.lean` (`T174a`, lines `55–100` and `1705–2508`:
`chiFourDirichletChar`, `fejerTent_one_mod_four_decomp`, `psiOneChar_eq_smoothedPerron_vertical_two`), and
`Andrica/JointModFourTwistedResonantScalingGateway.lean` (`T183`: `twisted_vonMangoldt_conv_prime_and_composite`,
`twisted_fejerTent_one_mod_four_sum_eq`) first!

Gate-0 verified with **`0` violations** (`v_proj = 0, v_conv = 0`) in `research/scratch/wave40_gate0_t200_t203.py`
and `research/scratch/wave39_gate0_and_endgame_synthesis.py`:
Combines `T191`'s global `D₀ ≤ ⌊p⌋₊` shared-factorization contour shift with `T174a`'s `(1 + χ_{-4}) / 2` projection
and `T183`'s composite-nonpositive odd Dirichlet convolution!

### Exact Step-by-Step Proof Blueprint:
1. **`T202.1` (`odd_mul_mod_four_indicator_eq_half_add_chiFourReal`)**:
   For `Odd d` and any `k : ℕ`:
   `2 * (if (d * k) % 4 = 1 then (1 : ℝ) else 0) = (if Odd k then 1 else 0) + chiFourReal d * chiFourReal k`.
   *12-Line Proof*: Split `d % 4 = 1 ∨ d % 4 = 3` (`since Odd d`) and `k % 4 ∈ {0, 1, 2, 3}`, unfold `chiFourReal`, `omega` / `ring`!

2. **`T202.2` (`exists_char_dirichletPoly_twisted_secondDiff_zeroSum_of_grh`)**:
   Exact pole-free non-principal character (`χ ≠ 1`) analogue of `T191.2` (`exists_dirichletPoly_twisted_secondDiffPsiOne_zeroSum_of_rh`):
   - Mirror `DirichletPolyTwistedSecondDiffZeroSum.lean` (`T191.2`) using `exists_quarterLine_zero_factorization_of_char_grh hχ hGRH`
     and `psiOneChar_eq_smoothedPerron_vertical_two` (`just as in JointModFourFactorizedResonantGateway.lean lines 1150–1360` —
     even simpler because `χ ≠ 1` has **ZERO `s = 1` pole**, so there is no `- (h / d)^2` main term!)!
   - Use `mul_secondDiffKernel_div_eq_cpow_neg_mul` (`T191.1`) and `‖∑ d ∈ 𝒟, (w d : ℂ) * (d : ℂ) ^ (-s)‖ ≤ ∑ d ∈ 𝒟, |w d|` on `0 ≤ s.re`!

3. **`T202.3` (`exists_global_dirichletPoly_joint_one_mod_four_gateway_of_solvedGRH`, Endgame Gateway `1I`)**:
   - Let `𝒟 := (Finset.Icc 1 D₀).filter Odd` (`where 1 ≤ D₀ ≤ nthPrime n`, `c 1 = 1`, `∀ d ≥ 2, c d ≤ 0`).
   - By `T183.4` (`twisted_fejerTent_one_mod_four_sum_eq`),
     `2 * ∑ m ∈ (Finset.Ioc ⌊p⌋₊ ⌊p + 2 * h⌋₊).filter (· % 4 = 1), W_c m * fejerTentWeight p h m`
     equals `∑ d ∈ 𝒟, c d * (d : ℝ) * (2 * ∑ k ∈ (Finset.Ioc ⌊p / d⌋₊ ⌊p / d + 2 * (h / d)⌋₊).filter (fun k ↦ (d * k) % 4 = 1), Λ k * fejerTentWeight (p / d) (h / d) k)`!
   - For EACH `d ∈ 𝒟` (`Odd d`, so `d % 4 = 1` gives `chiFourReal d = 1` and `d % 4 = 3` gives `chiFourReal d = -1`), use `T202.1`
     (`or fejerTent_one_mod_four_decomp` when `d % 4 = 1`, and the `d % 4 = 3` sign-flipped version!):
     `2 * ∑_{k, (d*k)%4=1} Λ k * W(p/d, h/d, k) = secondDiffPsiOne (p/d) (h/d) + chiFourReal d * (psiOneChar chiFourDirichletChar (p/d + 2*(h/d)) - 2 * psiOneChar chiFourDirichletChar (p/d + h/d) + psiOneChar chiFourDirichletChar (p/d)).re - ∑_{k ∈ Ioc ..., ¬ Odd k} Λ k * W(p/d, h/d, k)`!
   - Note the `¬ Odd k` (`2`-power) piece for `d = 1` (`c 1 = 1`) vs `d ≥ 3` (`c d ≤ 0`):
     Actually, look at the LHS (`2 * ∑_{m % 4 = 1} W_c m * fejerTentWeight p h m`) directly via **`T183.3` (`twisted_vonMangoldt_conv_prime_and_composite`)**!!
     Under `¬ AndricaAt n`, there are **NO primes in `Ioc ⌊p⌋₊ ⌊p + 2 * h⌋₊`** (`for p = nthPrime n, h = √p + 1/2`, since `⌊p + 2 * h⌋₊ = counterexampleUpper n` — check `JointModFourFactorizedResonantGateway.lean` lines `2220–2360`!)!
     And on non-prime-powers `W_c m ≤ 0` (`by T183.3.2`!), while on prime powers `W_c m ≤ Λ m` (`by T183.3.3`!), so
     `∑_{m % 4 = 1} W_c m * fejerTentWeight p h m ≤ ∑_{m ∈ Ioc ..., ¬ m.Prime} Λ m * fejerTentWeight p h m ≤ 2 * h * (Real.log ((Real.sqrt p + 1) ^ 2)) ^ 2`!!
   - Meanwhile on the `¬ Odd k` (`even k = 2^j`) error in the `(1 + χ_{-4})`-projection: for each `d ∈ 𝒟`,
     `0 ≤ ∑_{k ∈ Ioc ..., ¬ Odd k} Λ k * W(p/d, h/d, k) ≤ (h / d) * Real.log (p + 2 * h) * (Real.log (p + 2 * h) / Real.log 2)?`
     Even simpler: every `k` with `¬ Odd k` and `Λ k ≠ 0` is `k = 2 ^ j` (`1 ≤ j ≤ Nat.log 2 ⌊p + 2 * h⌋₊ ≤ 2 * Real.log p + 4`, each `Λ(2^j) = log 2 ≤ 1`, `W(p/d, h/d, k) ≤ h / d`, so `(d : ℝ) * ∑_{¬ Odd k} ... ≤ h * (3 * Real.log p + 5) ≤ p ^ (3 / 4) * Real.log p` for `10^6 ≤ p`!!)!
   - Combine `T191.2` (`for ζ`) + `T202.2` (`for χ = chiFourDirichletChar`, `w d := c d * chiFourReal d`) to close `T202.3`!

Do NOT edit any other file. Keep every `theorem` signature below byte-for-byte identical.
No `sorry`, no `axiom`, no `native_decide`.
-/

namespace Andrica

/-- **T202.1 (Exact Odd-Divisor `(d * k) % 4 = 1` Character Factorization)**:
For every odd `d` and every `k : ℕ`, `2 * 1_{(d * k) % 4 = 1} = 1_{Odd k} + χ_{-4}(d) * χ_{-4}(k)`. -/
theorem odd_mul_mod_four_indicator_eq_half_add_chiFourReal {d : ℕ} (hd : Odd d) (k : ℕ) :
    2 * (if (d * k) % 4 = 1 then (1 : ℝ) else 0) =
      (if Odd k then 1 else 0) + chiFourReal d * chiFourReal k := by
  have hd2 : d % 2 = 1 := Nat.odd_iff.mp hd
  have hd4 : d % 4 = 1 ∨ d % 4 = 3 := by omega
  have hk4 : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
  have hmul : (d * k) % 4 = ((d % 4) * (k % 4)) % 4 := Nat.mul_mod d k 4
  rcases hd4 with hdm | hdm <;> rcases hk4 with hkm | hkm | hkm | hkm
  · have hk_even : ¬ Odd k := by rw [Nat.odd_iff]; omega
    simp [hmul, hdm, hkm, hk_even, chiFourReal, show k % 2 = 0 by omega]
  · have hk_odd : Odd k := Nat.odd_iff.mpr (by omega)
    simp [hmul, hdm, hkm, hk_odd, chiFourReal, hd2, show k % 2 = 1 by omega]
    norm_num
  · have hk_even : ¬ Odd k := by rw [Nat.odd_iff]; omega
    simp [hmul, hdm, hkm, hk_even, chiFourReal, show k % 2 = 0 by omega]
  · have hk_odd : Odd k := Nat.odd_iff.mpr (by omega)
    simp [hmul, hdm, hkm, hk_odd, chiFourReal, hd2, show k % 2 = 1 by omega]
  · have hk_even : ¬ Odd k := by rw [Nat.odd_iff]; omega
    simp [hmul, hdm, hkm, hk_even, chiFourReal, show k % 2 = 0 by omega]
  · have hk_odd : Odd k := Nat.odd_iff.mpr (by omega)
    simp [hmul, hdm, hkm, hk_odd, chiFourReal, hd2, show k % 2 = 1 by omega]
  · have hk_even : ¬ Odd k := by rw [Nat.odd_iff]; omega
    simp [hmul, hdm, hkm, hk_even, chiFourReal, show k % 2 = 0 by omega]
  · have hk_odd : Odd k := Nat.odd_iff.mpr (by omega)
    simp [hmul, hdm, hkm, hk_odd, chiFourReal, hd2, show k % 2 = 1 by omega]
    norm_num

/-- **T202.2 (Shared-Factorization Global `D₀ ≤ ⌊p⌋₊` Non-Principal Character Twisted Critical-Line Zero-Sum Formula)**:
Pole-free character analogue of `T191.2` for any `χ ≠ 1` under `DirichletLNonvanishingRightOfHalf`. -/
theorem exists_char_dirichletPoly_twisted_secondDiff_zeroSum_of_grh
    {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1)
    (hGRH : DirichletLNonvanishingRightOfHalf) :
    ∃ C₀ B₁ : ℝ, 0 < C₀ ∧ 0 < B₁ ∧
      ∀ {p : ℝ} (𝒟 : Finset ℕ) (w : ℕ → ℝ),
        1000000 ≤ p →
        (∀ d ∈ 𝒟, 1 ≤ d ∧ (d : ℝ) ≤ p) →
        let h : ℝ := Real.sqrt p + 1 / 2
        ∃ (T' : ℝ) (L_full : List ℂ) (G : ℂ → ℂ),
          p ^ (4 : ℕ) ≤ T' ∧ T' ≤ p ^ (4 : ℕ) + 1 ∧
          (∀ ρ ∈ L_full, ρ.re = 1 / 2 ∧ |ρ.im| < T' ∧ entireL χ ρ = 0) ∧
          (∀ k : ℤ,
            ((L_full.filter (fun ρ ↦ (k : ℝ) ≤ ρ.im ∧ ρ.im < (k : ℝ) + 1)).length : ℝ) ≤
              C₀ * Real.log (5 + |(k : ℝ)|)) ∧
          DifferentiableOn ℂ G (Set.Icc (1 / 4 : ℝ) 2 ×ℂ Set.Icc (-T') T') ∧
          (∀ z ∈ Set.Icc (1 / 4 : ℝ) 2 ×ℂ Set.Icc (-T') T', G z ≠ 0) ∧
          (∀ z ∈ Set.Icc (1 / 4 : ℝ) 2 ×ℂ Set.Icc (-T') T',
            entireL χ z = G z * (L_full.map (fun ρ ↦ z - ρ)).prod) ∧
          |(∑ d ∈ 𝒟, w d * (d : ℝ) *
              (psiOneChar χ (p / (d : ℝ) + 2 * (h / (d : ℝ))) -
                2 * psiOneChar χ (p / (d : ℝ) + h / (d : ℝ)) +
                psiOneChar χ (p / (d : ℝ))).re) +
            ((L_full.map (fun ρ ↦
              (∑ d ∈ 𝒟, (w d : ℂ) * ((d : ℂ) ^ (-ρ))) * secondDiffKernel p h ρ)).sum).re| ≤
            B₁ * (∑ d ∈ 𝒟, |w d|) * (p ^ ((3 : ℝ) / 4) * Real.log p) := by
  sorry

/-- **T202.3 (Solved-GRH Global `D₀ ≤ p_n` Twisted Joint `(ζ, L(·, χ_{-4}))` `1 (mod 4)` Critical-Line Gateway `1I`)**:
Unifies `Gateway 1G` (`T174a`), `T183`, and `Gateway 1H` (`T191.3`): twists `ζ`-zeros by `∑ c_d d^{-ρ₁}` and
`L(·, χ_{-4})`-zeros by `∑ c_d χ_{-4}(d) d^{-ρ₄}` across odd `1 ≤ d ≤ D₀ ≤ p_n` (`c 1 = 1`, `c d ≤ 0` for `d ≥ 2`),
eliminating both `3 (mod 4)` primes AND composite `1 (mod 4)` contributions cleanly. -/
theorem exists_global_dirichletPoly_joint_one_mod_four_gateway_of_solvedGRH
    [Fact DirichletLNonvanishingRightOfHalf] :
    ∃ C₀ B₂ : ℝ, 0 < C₀ ∧ 0 < B₂ ∧
      ∀ {n D₀ : ℕ} (c : ℕ → ℝ),
        1000000 ≤ nthPrime n →
        1 ≤ D₀ →
        D₀ ≤ nthPrime n →
        c 1 = 1 →
        (∀ d : ℕ, 2 ≤ d → c d ≤ 0) →
        let 𝒟 : Finset ℕ := (Finset.Icc 1 D₀).filter Odd
        let p : ℝ := (nthPrime n : ℝ)
        let h : ℝ := Real.sqrt p + 1 / 2
        (∀ (T₁ T₄ : ℝ) (L₁ L₄ : List ℂ) (G₁ G₄ : ℂ → ℂ),
          p ^ (4 : ℕ) ≤ T₁ → T₁ ≤ p ^ (4 : ℕ) + 1 →
          p ^ (4 : ℕ) ≤ T₄ → T₄ ≤ p ^ (4 : ℕ) + 1 →
          (∀ ρ ∈ L₁, ρ.re = 1 / 2 ∧ |ρ.im| < T₁ ∧
            entireL (1 : DirichletCharacter ℂ 1) ρ = 0) →
          (∀ ρ ∈ L₄, ρ.re = 1 / 2 ∧ |ρ.im| < T₄ ∧
            entireL chiFourDirichletChar ρ = 0) →
          (∀ k : ℤ,
            ((L₁.filter (fun ρ ↦ (k : ℝ) ≤ ρ.im ∧ ρ.im < (k : ℝ) + 1)).length : ℝ) ≤
              C₀ * Real.log (5 + |(k : ℝ)|)) →
          (∀ k : ℤ,
            ((L₄.filter (fun ρ ↦ (k : ℝ) ≤ ρ.im ∧ ρ.im < (k : ℝ) + 1)).length : ℝ) ≤
              C₀ * Real.log (5 + |(k : ℝ)|)) →
          DifferentiableOn ℂ G₁ (Set.Icc (1 / 4 : ℝ) 2 ×ℂ Set.Icc (-T₁) T₁) →
          DifferentiableOn ℂ G₄ (Set.Icc (1 / 4 : ℝ) 2 ×ℂ Set.Icc (-T₄) T₄) →
          (∀ w ∈ Set.Icc (1 / 4 : ℝ) 2 ×ℂ Set.Icc (-T₁) T₁, G₁ w ≠ 0) →
          (∀ w ∈ Set.Icc (1 / 4 : ℝ) 2 ×ℂ Set.Icc (-T₄) T₄, G₄ w ≠ 0) →
          (∀ w ∈ Set.Icc (1 / 4 : ℝ) 2 ×ℂ Set.Icc (-T₁) T₁,
            entireL (1 : DirichletCharacter ℂ 1) w =
              G₁ w * (L₁.map (fun ρ ↦ w - ρ)).prod) →
          (∀ w ∈ Set.Icc (1 / 4 : ℝ) 2 ×ℂ Set.Icc (-T₄) T₄,
            entireL chiFourDirichletChar w =
              G₄ w * (L₄.map (fun ρ ↦ w - ρ)).prod) →
          ((L₁.map (fun ρ ↦
              (∑ d ∈ 𝒟, (c d : ℂ) * ((d : ℂ) ^ (-ρ))) * secondDiffKernel p h ρ)).sum).re +
          ((L₄.map (fun ρ ↦
              (∑ d ∈ 𝒟, ((c d * chiFourReal d : ℝ) : ℂ) * ((d : ℂ) ^ (-ρ))) *
                secondDiffKernel p h ρ)).sum).re <
            (∑ d ∈ 𝒟, c d / (d : ℝ)) * h ^ 2 -
              4 * h * (Real.log ((Real.sqrt p + 1) ^ 2)) ^ 2 -
              B₂ * (∑ d ∈ 𝒟, |c d|) * (p ^ ((3 : ℝ) / 4) * Real.log p)) →
        AndricaAt n := by
  sorry

end Andrica
