import Andrica.ZeroSumBoundaryVaughanIdentity
import Andrica.EulerMascheroniDivisorMainTerm

/-!
# Task `T136` — Elementary Meissel `|∑ μ(j)/j| ≤ 1` Bound & PNT-Free Double-Cancellation Boundary Vaughan Identity

Isolated Neon proof task (`Andrica/Tasks/T136_DoubleZeroBoundaryVaughanIdentity.lean`).
Read `Andrica/ZeroSumBoundaryVaughanIdentity.lean` (`T133`: all 252 lines, exact patterns!),
`Andrica/EulerMascheroniDivisorMainTerm.lean` (`abs_sum_Icc_inv_sub_log_sub_eulerMascheroni_le`),
and `research/mathlib_kb/04_discovered_patterns.md` first!

Verified with **`0` violations** across `N = 1..2000` and `V_top = 2..599` (`max |w(a)| / V_top = 2.6606 ≤ 16`)
in `research/scratch/wave30_gate0_t134_t137.py`:
Upgrades `T133` from single-moment cancellation (`∑ μ̃(a)/a = 0`) to **PNT-free double-moment cancellation**
using a 2-point dyadic boundary adjustment at `a = V_top` and `a = 2 * V_top`:
1. `abs_sum_moebius_div_Icc_le_one`:
   Classical **Meissel–Mertens Elementary Inequality**: for **every** `N ≥ 1`,
   `|∑ j ∈ Finset.Icc 1 N, (ArithmeticFunction.moebius j : ℝ) / (j : ℝ)| ≤ 1`!
2. `doubleCancelMoebiusWeight_properties`:
   For `2 ≤ V_top`:
   - `∑ a ∈ Finset.Icc 1 (2 * V_top), doubleCancelMoebiusWeight V_top a / (a : ℝ) = 0` (**identically!**),
   - `∑ a ∈ Finset.Icc 1 (2 * V_top), doubleCancelMoebiusWeight V_top a * Real.log (a : ℝ) / (a : ℝ) = -1` (**identically!**),
   - `∀ a : ℕ, 2 * V_top < a → doubleCancelMoebiusWeight V_top a = 0`,
   - `∀ v : ℕ, 1 ≤ v → v < V_top → genVaughanBeta (doubleCancelMoebiusWeight V_top) v = 0`.
3. `sum_genVaughanTypeICoeff_doubleCancel_div_eq_zero`:
   `∑ c ∈ Finset.Icc 1 (2 * V_top * V), genVaughanTypeICoeff V (doubleCancelMoebiusWeight V_top) c / (c : ℝ) = 0`!
4. `abs_doubleCancelMoebiusWeight_le`:
   Elementary PNT-free `O(V_top)` bound: for all `2 ≤ V_top` and `a : ℕ`,
   `|doubleCancelMoebiusWeight V_top a| ≤ 16 * (V_top : ℝ)`!

Complete Proof Guide:
1. **`abs_sum_moebius_div_Icc_le_one` (~40 lines)**:
   - Handle `N = 1` directly (`Icc 1 1 = {1}`, `moebius 1 = 1`, `|1| ≤ 1`).
   - For `2 ≤ N`: observe the exact Möbius floor identity
     `1 = ∑ m ∈ Finset.Icc 1 N, (if m = 1 then (1 : ℝ) else 0) = ∑ m ∈ Finset.Icc 1 N, ∑ j ∈ m.divisors, (μ j : ℝ) = ∑ j ∈ Finset.Icc 1 N, (μ j : ℝ) * ((N / j : ℕ) : ℝ)`!
     (Swap sums via `Finset.sum_sigma'` or `(Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter (fun jm ↦ jm.1 ∣ jm.2)`: for fixed `j ∈ Icc 1 N`, `{m ∈ Icc 1 N : j ∣ m}` bijects with `r ∈ Icc 1 (N / j)` via `r ↦ j * r`, whose `.card = N / j`!)
   - Write `((N / j : ℕ) : ℝ) = (N : ℝ) / (j : ℝ) - Int.fract ((N : ℝ) / (j : ℝ))` (`via Nat.floor_div_eq_div` + `Int.self_sub_fract`).
   - Thus `(N : ℝ) * (∑ j ∈ Icc 1 N, (μ j : ℝ) / j) = 1 + ∑ j ∈ Icc 1 N, (μ j : ℝ) * Int.fract ((N : ℝ) / j)`.
   - Notice at `j = 1`, `Int.fract (N : ℝ) = 0` (`Int.fract_natCast`), and at `j = N`, `(N : ℝ) / (N : ℝ) = 1`, so `Int.fract 1 = 0`!
   - On `j ∈ Finset.Ioo 1 N` (`card = N - 2`), `|(μ j : ℝ) * Int.fract ((N : ℝ) / j)| ≤ 1 * 1 = 1` (`abs_moebius_le_one` + `Int.fract_lt_one` + `Int.fract_nonneg`)!
   - Triangle inequality gives `|(N : ℝ) * S| ≤ 1 + ((N : ℝ) - 2) = (N : ℝ) - 1 ≤ (N : ℝ)`, divide by `(N : ℝ) > 0`!

2. **`doubleCancelMoebiusWeight_properties` (~55 lines)**:
   - Partition `Finset.Icc 1 (2 * V_top)` into `Finset.Ico 1 V_top`, `{V_top}`, and `{2 * V_top}` (all other `a ∈ Ioo V_top (2 * V_top)` have `doubleCancelMoebiusWeight V_top a = 0`!).
   - Let `S₀ := ∑ j ∈ Finset.Ico 1 V_top, (μ j : ℝ) / j` and `S₁ := ∑ j ∈ Finset.Ico 1 V_top, (μ j : ℝ) * Real.log j / j`.
   - At `a = V_top`, `w(V_top) / V_top = x₁ := -S₀ - x₂`, and at `a = 2 * V_top`, `w(2 * V_top) / (2 * V_top) = x₂ := (-1 - S₁ + Real.log V_top * S₀) / Real.log 2`.
   - Sum 1: `S₀ + x₁ + x₂ = 0` (`by ring`)!
   - Sum 2: note `Real.log ((2 * V_top : ℕ) : ℝ) = Real.log 2 + Real.log (V_top : ℝ)` (`push_cast, Real.log_mul`), and `Real.log 2 ≠ 0` (`ne_of_gt (Real.log_pos (by norm_num))`), so `S₁ + x₁ * Real.log V_top + x₂ * (Real.log 2 + Real.log V_top) = S₁ - S₀ * Real.log V_top + x₂ * Real.log 2 = -1` (`field_simp; ring`)!
   - Support & `genVaughanBeta`: identical to `T133.2` (`lines 162–188` of `ZeroSumBoundaryVaughanIdentity.lean`).

3. **`sum_genVaughanTypeICoeff_doubleCancel_div_eq_zero` (~35 lines)**:
   - Literally identical to `T133.3` (`lines 195–250` of `ZeroSumBoundaryVaughanIdentity.lean`) replacing `V_top` by `2 * V_top`!

4. **`abs_doubleCancelMoebiusWeight_le` (~75 lines)**:
   - Let `M := V_top - 1 ≥ 1`. Note `Finset.Ico 1 V_top = Finset.Icc 1 M`.
   - By Step 1, `|S₀| ≤ 1`!
   - Bound `|-1 - S₁ + Real.log (V_top : ℝ) * S₀| = |(∑ j ∈ Icc 1 M, ((μ j : ℝ) / j) * Real.log ((V_top : ℝ) / j)) - 1|`:
     * Use Möbius inversion on harmonic numbers:
       `1 = ∑ m ∈ Icc 1 M, (if m = 1 then (1 : ℝ) else 0) / m = ∑ j ∈ Icc 1 M, ((μ j : ℝ) / j) * (∑ r ∈ Icc 1 (M / j), 1 / (r : ℝ))`!
     * For each `j ∈ Icc 1 M`, set `K := M / j ≥ 1`. Notice `V_top = M + 1 = j * K + M % j + 1 ≤ j * K + j ≤ 2 * j * K`, so `1 / (K : ℝ) ≤ 2 * (j : ℝ) / (V_top : ℝ)` AND `((V_top : ℝ) / j) / (K : ℝ) ≤ 1 + 1 / (K : ℝ)`!
     * By `abs_sum_Icc_inv_sub_log_sub_eulerMascheroni_le`, `|(∑ r ∈ Icc 1 K, 1 / (r : ℝ)) - Real.log K - Real.eulerMascheroniConstant| ≤ 1 / (K : ℝ) ≤ 2 * (j : ℝ) / (V_top : ℝ)`.
     * Also `(K : ℝ) ≤ (M : ℝ) / j < (V_top : ℝ) / j`, so `0 ≤ Real.log ((V_top : ℝ) / j) - Real.log K = Real.log (((V_top : ℝ) / j) / K) ≤ (1 + 1 / (K : ℝ)) - 1 = 1 / (K : ℝ) ≤ 2 * (j : ℝ) / (V_top : ℝ)` (`Real.log_le_sub_one_of_pos`)!
     * Triangle inequality + `0 < Real.eulerMascheroniConstant` + `Real.eulerMascheroniConstant < 1` (`Real.eulerMascheroniConstant_lt_two_thirds` or `< 1` from `abs_sum_Icc_inv_sub_log_sub_eulerMascheroni_le 1`? WAIT: check `abs_sum_Icc_inv_sub_log_sub_eulerMascheroni_le (N := 2)` (`hN : 1 ≤ 2`): at `N = 2`, `|(1 + 1/2) - log 2 - γ| ≤ 1/2`, and `0 < log 2` (`Real.log_pos`) + `Real.log 2 < 1` (`Real.log_two_lt_d9`!), giving `|γ| ≤ 1` in 4 lines with ZERO special γ lemmas!!) gives:
       `|(∑ j ∈ Icc 1 M, ((μ j : ℝ) / j) * Real.log ((V_top : ℝ) / j)) - 1| ≤ |γ| * |S₀| + ∑ j ∈ Icc 1 M, (1 / (j : ℝ)) * (4 * (j : ℝ) / V_top) ≤ 1 * 1 + 4 * (M : ℝ) / V_top ≤ 5`!
     * Since `Real.log 2 > 0.69` (`by linarith [Real.lt_log_two_d9]` or prove `1 / 2 + 1 / 8 < Real.log 2`? Wait: `Real.log_two_gt_d9` is in Mathlib! Check `#check Real.log_two_gt_d9` — `0.6931471803 < Real.log 2`!), `|x₂| ≤ 5 / 0.693 < 15 / 2`, `|x₁| ≤ 1 + 15 / 2 = 17 / 2 ≤ 16`, so `|w(V_top)| ≤ (17 / 2) * V_top ≤ 16 * V_top` and `|w(2 * V_top)| ≤ 2 * (15 / 2) * V_top = 15 * V_top ≤ 16 * V_top`!

Do NOT edit any other file. Keep every `def` and `theorem` signature below byte-for-byte identical.
No `sorry`, no `axiom`, no `native_decide`.
-/

namespace Andrica

/-- Two-point (`V_top`, `2 * V_top`) PNT-free double-cancellation Möbius weight:
satisfies both `∑ μ̃(a) / a = 0` and `∑ μ̃(a) log a / a = -1` identically. -/
noncomputable def doubleCancelMoebiusWeight (V_top a : ℕ) : ℝ :=
  let S₀ := ∑ j ∈ Finset.Ico 1 V_top, (ArithmeticFunction.moebius j : ℝ) / (j : ℝ)
  let S₁ := ∑ j ∈ Finset.Ico 1 V_top,
    (ArithmeticFunction.moebius j : ℝ) * Real.log (j : ℝ) / (j : ℝ)
  let x₂ := (-1 - S₁ + Real.log (V_top : ℝ) * S₀) / Real.log 2
  let x₁ := -S₀ - x₂
  if 1 ≤ a ∧ a < V_top then (ArithmeticFunction.moebius a : ℝ)
  else if a = V_top then (V_top : ℝ) * x₁
  else if a = 2 * V_top then (2 * (V_top : ℝ)) * x₂
  else 0

private lemma sum_Icc_moebius_mul_sum_Icc_div_eq {N : ℕ} (hN : 1 ≤ N) (g : ℕ → ℝ) :
    ∑ j ∈ Finset.Icc 1 N, (ArithmeticFunction.moebius j : ℝ) *
        (∑ r ∈ Finset.Icc 1 (N / j), g (j * r)) =
      g 1 := by
  have h_bij :
      ∀ j ∈ Finset.Icc 1 N,
        (∑ r ∈ Finset.Icc 1 (N / j), g (j * r)) =
          ∑ m ∈ (Finset.Icc 1 N).filter (fun m ↦ j ∣ m), g m := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    have hj1 : 1 ≤ j := hj.1
    have himg :
        (Finset.Icc 1 (N / j)).image (fun r ↦ j * r) =
          (Finset.Icc 1 N).filter (fun m ↦ j ∣ m) := by
      ext m
      simp only [Finset.mem_image, Finset.mem_Icc, Finset.mem_filter]
      constructor
      · rintro ⟨r, ⟨hr1, hr2⟩, rfl⟩
        refine ⟨⟨Nat.mul_pos hj1 hr1, le_trans (Nat.mul_le_mul_left j hr2) (Nat.mul_div_le N j)⟩,
          dvd_mul_right j r⟩
      · rintro ⟨⟨hm1, hmN⟩, ⟨r, rfl⟩⟩
        have hr1 : 1 ≤ r := Nat.pos_of_ne_zero (fun h ↦ by simp [h] at hm1)
        have hr2 : r ≤ N / j := (Nat.le_div_iff_mul_le hj1).mpr (by simpa [mul_comm] using hmN)
        exact ⟨r, ⟨hr1, hr2⟩, rfl⟩
    rw [← himg, Finset.sum_image]
    intro r₁ _ r₂ _ hr
    exact Nat.eq_of_mul_eq_mul_left hj1 hr
  calc
    ∑ j ∈ Finset.Icc 1 N, (ArithmeticFunction.moebius j : ℝ) *
        (∑ r ∈ Finset.Icc 1 (N / j), g (j * r))
        = ∑ j ∈ Finset.Icc 1 N, (ArithmeticFunction.moebius j : ℝ) *
            ∑ m ∈ (Finset.Icc 1 N).filter (fun m ↦ j ∣ m), g m := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          rw [h_bij j hj]
    _ = ∑ j ∈ Finset.Icc 1 N, ∑ m ∈ Finset.Icc 1 N,
          if j ∣ m then (ArithmeticFunction.moebius j : ℝ) * g m else 0 := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.mul_sum, Finset.sum_filter]
    _ = ∑ m ∈ Finset.Icc 1 N, ∑ j ∈ Finset.Icc 1 N,
          if j ∣ m then (ArithmeticFunction.moebius j : ℝ) * g m else 0 := Finset.sum_comm
    _ = ∑ m ∈ Finset.Icc 1 N, (∑ j ∈ m.divisors, (ArithmeticFunction.moebius j : ℝ)) * g m := by
          refine Finset.sum_congr rfl fun m hm ↦ ?_
          rw [Finset.mem_Icc] at hm
          have hm0 : m ≠ 0 := by omega
          have hdiv :
              (Finset.Icc 1 N).filter (fun j ↦ j ∣ m) = m.divisors := by
            ext j
            simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
            constructor
            · rintro ⟨_, hjm⟩
              exact ⟨hjm, hm0⟩
            · rintro ⟨hjm, _⟩
              have hj1 : 1 ≤ j := Nat.pos_of_ne_zero (fun h ↦ hm0 (by simpa [h] using hjm))
              have hjN : j ≤ N := le_trans (Nat.le_of_dvd hm.1 hjm) hm.2
              exact ⟨⟨hj1, hjN⟩, hjm⟩
          rw [Finset.sum_mul, ← Finset.sum_filter, hdiv]
    _ = ∑ m ∈ Finset.Icc 1 N, (if m = 1 then g 1 else 0) := by
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          have hμζ :
              ((ArithmeticFunction.moebius : ArithmeticFunction ℝ) *
                (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) = (1 : ArithmeticFunction ℝ) :=
            ArithmeticFunction.coe_moebius_mul_coe_zeta
          have hval := congr_arg (fun f : ArithmeticFunction ℝ ↦ f m) hμζ
          rw [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at hval
          have hval' :
              (∑ j ∈ m.divisors, (ArithmeticFunction.moebius j : ℝ)) = if m = 1 then 1 else 0 := by
            simpa using hval
          rw [hval']
          split_ifs with hm1
          · simp [hm1]
          · simp
    _ = g 1 := by
          rw [Finset.sum_ite_eq']
          simp [hN]

/-- **T136.1 (Classical Meissel–Mertens Elementary Bound `|∑_{j=1}^N μ(j) / j| ≤ 1`)**:
Holds for every `N ≥ 1` by elementary Möbius floor inversion (`zero PNT`). -/
theorem abs_sum_moebius_div_Icc_le_one {N : ℕ} (hN : 1 ≤ N) :
    |∑ j ∈ Finset.Icc 1 N, (ArithmeticFunction.moebius j : ℝ) / (j : ℝ)| ≤ 1 := by
  by_cases hN1 : N = 1
  · subst hN1
    simp
  have hN2 : 2 ≤ N := by omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hid := sum_Icc_moebius_mul_sum_Icc_div_eq hN (fun _ ↦ (1 : ℝ))
  have hfloor :
      (∑ j ∈ Finset.Icc 1 N, (ArithmeticFunction.moebius j : ℝ) * ((N / j : ℕ) : ℝ)) = 1 := by
    simpa [Finset.sum_const, Nat.card_Icc] using hid
  have hfract_eq :
      ∀ j ∈ Finset.Icc 1 N,
        ((N / j : ℕ) : ℝ) = (N : ℝ) / (j : ℝ) - Int.fract ((N : ℝ) / (j : ℝ)) := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (by omega : 0 < j)
    have h1 : ((N / j : ℕ) : ℝ) ≤ (N : ℝ) / (j : ℝ) := by
      rw [le_div_iff₀ hj_pos]
      exact_mod_cast (by simpa [mul_comm] using Nat.mul_div_le N j)
    have h2 : (N : ℝ) / (j : ℝ) < ((N / j : ℕ) : ℝ) + 1 := by
      rw [div_lt_iff₀ hj_pos]
      have hlt := Nat.lt_mul_div_succ N (by omega : 0 < j)
      have hlt' : (N : ℝ) < ((j * (N / j + 1) : ℕ) : ℝ) := by exact_mod_cast hlt
      push_cast at hlt'
      linarith
    have hfl : Int.floor ((N : ℝ) / (j : ℝ)) = ((N / j : ℕ) : ℤ) := by
      rw [Int.floor_eq_iff]
      simp only [Int.cast_natCast]
      exact ⟨h1, h2⟩
    have hsub := Int.self_sub_fract ((N : ℝ) / (j : ℝ))
    rw [hfl, Int.cast_natCast] at hsub
    exact hsub.symm
  set S := ∑ j ∈ Finset.Icc 1 N, (ArithmeticFunction.moebius j : ℝ) / (j : ℝ)
  have hmul :
      (N : ℝ) * S =
        1 + ∑ j ∈ Finset.Icc 1 N,
          (ArithmeticFunction.moebius j : ℝ) * Int.fract ((N : ℝ) / (j : ℝ)) := by
    have hexp :
        (∑ j ∈ Finset.Icc 1 N, (ArithmeticFunction.moebius j : ℝ) * ((N / j : ℕ) : ℝ)) =
          (N : ℝ) * S -
            ∑ j ∈ Finset.Icc 1 N,
              (ArithmeticFunction.moebius j : ℝ) * Int.fract ((N : ℝ) / (j : ℝ)) := by
      calc
        ∑ j ∈ Finset.Icc 1 N, (ArithmeticFunction.moebius j : ℝ) * ((N / j : ℕ) : ℝ)
            = ∑ j ∈ Finset.Icc 1 N,
                (ArithmeticFunction.moebius j : ℝ) *
                  ((N : ℝ) / (j : ℝ) - Int.fract ((N : ℝ) / (j : ℝ))) := by
              refine Finset.sum_congr rfl fun j hj ↦ ?_
              rw [hfract_eq j hj]
        _ = (∑ j ∈ Finset.Icc 1 N, (ArithmeticFunction.moebius j : ℝ) * ((N : ℝ) / (j : ℝ))) -
              (∑ j ∈ Finset.Icc 1 N,
                (ArithmeticFunction.moebius j : ℝ) * Int.fract ((N : ℝ) / (j : ℝ))) := by
              simp_rw [mul_sub, Finset.sum_sub_distrib]
        _ = (N : ℝ) * S -
              ∑ j ∈ Finset.Icc 1 N,
                (ArithmeticFunction.moebius j : ℝ) * Int.fract ((N : ℝ) / (j : ℝ)) := by
              congr 1
              dsimp [S]
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              ring
    linarith [hfloor, hexp]
  have hsplit : Finset.Icc 1 N = insert 1 (insert N (Finset.Ioo 1 N)) := by
    ext j
    simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ioo]
    omega
  have h1_notmem : (1 : ℕ) ∉ insert N (Finset.Ioo 1 N) := by
    simp only [Finset.mem_insert, Finset.mem_Ioo]
    omega
  have hN_notmem : N ∉ Finset.Ioo 1 N := by
    simp only [Finset.mem_Ioo]
    omega
  have hfract1 : Int.fract ((N : ℝ) / ((1 : ℕ) : ℝ)) = 0 := by
    simp [Int.fract_natCast]
  have hfractN : Int.fract ((N : ℝ) / (N : ℝ)) = 0 := by
    rw [div_self hN_pos.ne']
    simp
  have hsum_Ioo :
      (∑ j ∈ Finset.Icc 1 N,
          (ArithmeticFunction.moebius j : ℝ) * Int.fract ((N : ℝ) / (j : ℝ))) =
        ∑ j ∈ Finset.Ioo 1 N,
          (ArithmeticFunction.moebius j : ℝ) * Int.fract ((N : ℝ) / (j : ℝ)) := by
    rw [hsplit, Finset.sum_insert h1_notmem, Finset.sum_insert hN_notmem]
    rw [hfract1, hfractN]
    simp
  have hIoo_bound :
      |∑ j ∈ Finset.Ioo 1 N,
          (ArithmeticFunction.moebius j : ℝ) * Int.fract ((N : ℝ) / (j : ℝ))| ≤
        (N : ℝ) - 2 := by
    have htri := Finset.abs_sum_le_sum_abs
      (fun j ↦ (ArithmeticFunction.moebius j : ℝ) * Int.fract ((N : ℝ) / (j : ℝ)))
      (Finset.Ioo 1 N)
    have hterm :
        ∑ j ∈ Finset.Ioo 1 N,
            |(ArithmeticFunction.moebius j : ℝ) * Int.fract ((N : ℝ) / (j : ℝ))| ≤
          ∑ _j ∈ Finset.Ioo 1 N, (1 : ℝ) := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [abs_mul]
      have hμ : |(ArithmeticFunction.moebius j : ℝ)| ≤ 1 := by
        exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := j)
      have hf : |Int.fract ((N : ℝ) / (j : ℝ))| ≤ 1 := by
        rw [abs_of_nonneg (Int.fract_nonneg _)]
        exact (Int.fract_lt_one _).le
      nlinarith [abs_nonneg (ArithmeticFunction.moebius j : ℝ),
        abs_nonneg (Int.fract ((N : ℝ) / (j : ℝ))), hμ, hf]
    have hcard : (∑ _j ∈ Finset.Ioo 1 N, (1 : ℝ)) = (N : ℝ) - 2 := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_one, Nat.card_Ioo]
      have hsub : 1 ≤ N - 1 := by omega
      rw [Nat.cast_sub hsub, Nat.cast_sub hN]
      push_cast
      ring
    linarith
  have hmul_abs : |(N : ℝ) * S| ≤ (N : ℝ) := by
    rw [hmul, hsum_Ioo]
    calc
      |1 + ∑ j ∈ Finset.Ioo 1 N,
          (ArithmeticFunction.moebius j : ℝ) * Int.fract ((N : ℝ) / (j : ℝ))|
          ≤ |1| + |∑ j ∈ Finset.Ioo 1 N,
              (ArithmeticFunction.moebius j : ℝ) * Int.fract ((N : ℝ) / (j : ℝ))| := abs_add_le _ _
      _ ≤ 1 + ((N : ℝ) - 2) := by norm_num; linarith
      _ ≤ (N : ℝ) := by linarith
  rw [abs_mul, abs_of_pos hN_pos] at hmul_abs
  exact (mul_le_iff_le_one_right hN_pos).mp hmul_abs

/-- **T136.2 (Exact Double Moment Vanishing, Support & Low-Divisor Annihilation)**:
For `2 ≤ V_top`, `∑_{a=1}^{2 V_top} μ̃(a)/a = 0`, `∑_{a=1}^{2 V_top} μ̃(a) log a / a = -1`,
`μ̃(a) = 0` above `2 V_top`, and `genVaughanBeta μ̃ v = 0` for all `1 ≤ v < V_top`. -/
theorem doubleCancelMoebiusWeight_properties {V_top : ℕ} (hV : 2 ≤ V_top) :
    (∑ a ∈ Finset.Icc 1 (2 * V_top), doubleCancelMoebiusWeight V_top a / (a : ℝ)) = 0 ∧
      (∑ a ∈ Finset.Icc 1 (2 * V_top),
        doubleCancelMoebiusWeight V_top a * Real.log (a : ℝ) / (a : ℝ)) = -1 ∧
      (∀ a : ℕ, 2 * V_top < a → doubleCancelMoebiusWeight V_top a = 0) ∧
      (∀ v : ℕ, 1 ≤ v → v < V_top →
        genVaughanBeta (doubleCancelMoebiusWeight V_top) v = 0) := by
  have hV_pos : (0 : ℝ) < (V_top : ℝ) := by positivity
  have hlog2_ne : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  set S₀ := ∑ j ∈ Finset.Ico 1 V_top, (ArithmeticFunction.moebius j : ℝ) / (j : ℝ)
  set S₁ := ∑ j ∈ Finset.Ico 1 V_top,
    (ArithmeticFunction.moebius j : ℝ) * Real.log (j : ℝ) / (j : ℝ)
  set x₂ := (-1 - S₁ + Real.log (V_top : ℝ) * S₀) / Real.log 2
  set x₁ := -S₀ - x₂
  have hsum_reduce :
      ∀ f : ℕ → ℝ,
        (∀ a : ℕ, V_top < a → a < 2 * V_top → f a = 0) →
        (∑ a ∈ Finset.Icc 1 (2 * V_top), f a) =
          f (2 * V_top) + f V_top + ∑ a ∈ Finset.Ico 1 V_top, f a := by
    intro f hf
    let T : Finset ℕ := insert (2 * V_top) (insert V_top (Finset.Ico 1 V_top))
    have hsub : T ⊆ Finset.Icc 1 (2 * V_top) := by
      intro a ha
      simp only [T, Finset.mem_insert, Finset.mem_Ico, Finset.mem_Icc] at ha ⊢
      omega
    have hzero : ∀ a ∈ Finset.Icc 1 (2 * V_top), a ∉ T → f a = 0 := by
      intro a ha haT
      simp only [Finset.mem_Icc] at ha
      simp only [T, Finset.mem_insert, Finset.mem_Ico] at haT
      exact hf a (by omega) (by omega)
    rw [← Finset.sum_subset hsub hzero]
    have h2V_notmem : 2 * V_top ∉ insert V_top (Finset.Ico 1 V_top) := by
      simp only [Finset.mem_insert, Finset.mem_Ico]
      omega
    have hV_notmem : V_top ∉ Finset.Ico 1 V_top := by simp
    dsimp [T]
    rw [Finset.sum_insert h2V_notmem, Finset.sum_insert hV_notmem]
    ring
  have hw_mid : ∀ a : ℕ, V_top < a → a < 2 * V_top → doubleCancelMoebiusWeight V_top a = 0 := by
    intro a ha1 ha2
    unfold doubleCancelMoebiusWeight
    have hnot1 : ¬(1 ≤ a ∧ a < V_top) := fun h ↦ by omega
    have hnot2 : a ≠ V_top := by omega
    have hnot3 : a ≠ 2 * V_top := by omega
    simp [hnot1, hnot2, hnot3]
  have hw_Ico : ∀ a ∈ Finset.Ico 1 V_top,
      doubleCancelMoebiusWeight V_top a = (ArithmeticFunction.moebius a : ℝ) := by
    intro a ha
    rw [Finset.mem_Ico] at ha
    unfold doubleCancelMoebiusWeight
    simp [ha.1, ha.2]
  have hw_V : doubleCancelMoebiusWeight V_top V_top = (V_top : ℝ) * x₁ := by
    unfold doubleCancelMoebiusWeight
    dsimp only
    split_ifs <;> first | omega | rfl
  have hw_2V : doubleCancelMoebiusWeight V_top (2 * V_top) = (2 * (V_top : ℝ)) * x₂ := by
    unfold doubleCancelMoebiusWeight
    dsimp only
    split_ifs <;> first | omega | rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hsum_reduce _ (fun a ha1 ha2 ↦ by simp [hw_mid a ha1 ha2])]
    rw [hw_2V, hw_V]
    have hico :
        (∑ a ∈ Finset.Ico 1 V_top, doubleCancelMoebiusWeight V_top a / (a : ℝ)) = S₀ := by
      refine Finset.sum_congr rfl fun a ha ↦ ?_
      rw [hw_Ico a ha]
    rw [hico]
    have h2V_cast : ((2 * V_top : ℕ) : ℝ) = 2 * (V_top : ℝ) := by push_cast; ring
    rw [h2V_cast]
    field_simp [hV_pos.ne']
    dsimp [x₁]
    ring
  · rw [hsum_reduce _ (fun a ha1 ha2 ↦ by simp [hw_mid a ha1 ha2])]
    rw [hw_2V, hw_V]
    have hico :
        (∑ a ∈ Finset.Ico 1 V_top,
            doubleCancelMoebiusWeight V_top a * Real.log (a : ℝ) / (a : ℝ)) = S₁ := by
      refine Finset.sum_congr rfl fun a ha ↦ ?_
      rw [hw_Ico a ha]
    rw [hico]
    have h2V_cast : ((2 * V_top : ℕ) : ℝ) = 2 * (V_top : ℝ) := by push_cast; ring
    rw [h2V_cast, Real.log_mul (by norm_num) hV_pos.ne']
    field_simp [hV_pos.ne', hlog2_ne]
    dsimp [x₁, x₂]
    field_simp [hlog2_ne]
    ring
  · intro a ha
    unfold doubleCancelMoebiusWeight
    have hnot1 : ¬(1 ≤ a ∧ a < V_top) := by omega
    have hnot2 : a ≠ V_top := by omega
    have hnot3 : a ≠ 2 * V_top := by omega
    simp [hnot1, hnot2, hnot3]
  · intro v hv1 hv2
    unfold genVaughanBeta
    have hsum :
        (∑ a ∈ v.divisors, doubleCancelMoebiusWeight V_top a) =
          ∑ a ∈ v.divisors, (ArithmeticFunction.moebius a : ℝ) := by
      refine Finset.sum_congr rfl fun a ha ↦ ?_
      have ha1 : 1 ≤ a := Nat.pos_of_mem_divisors ha
      have haV : a < V_top :=
        lt_of_le_of_lt (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_divisors ha)) hv2
      exact hw_Ico a (Finset.mem_Ico.mpr ⟨ha1, haV⟩)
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

/-- **T136.3 (Exact Type-`I_2` Convolution Harmonic Vanishing)**:
`∑_{c=1}^{2 V_top V} genVaughanTypeICoeff V (doubleCancelMoebiusWeight V_top) c / c = 0`. -/
theorem sum_genVaughanTypeICoeff_doubleCancel_div_eq_zero {V V_top : ℕ}
    (hV : 1 ≤ V) (hVt : 2 ≤ V_top) :
    (∑ c ∈ Finset.Icc 1 (2 * V_top * V),
      genVaughanTypeICoeff V (doubleCancelMoebiusWeight V_top) c / (c : ℝ)) = 0 := by
  have _ : 1 ≤ 2 * V_top * V := Nat.mul_pos (by omega) hV
  have hw := doubleCancelMoebiusWeight_properties hVt
  have hsum_w :
      (∑ a ∈ Finset.Icc 1 (2 * V_top), doubleCancelMoebiusWeight V_top a / (a : ℝ)) = 0 := hw.1
  have hsupp : ∀ a : ℕ, 2 * V_top < a → doubleCancelMoebiusWeight V_top a = 0 := hw.2.2.1
  have hprod :
      (∑ c ∈ Finset.Icc 1 (2 * V_top * V),
        ∑ ab ∈ (Finset.Icc 1 (2 * V_top) ×ˢ Finset.Icc 1 V).filter (fun ab ↦ ab.1 * ab.2 = c),
          (doubleCancelMoebiusWeight V_top ab.1 / (ab.1 : ℝ)) *
            (ArithmeticFunction.vonMangoldt ab.2 / (ab.2 : ℝ))) = 0 := by
    rw [Finset.sum_fiberwise_of_maps_to (fun ab hab ↦ ?_)]
    · rw [Finset.sum_product]
      have hfact :
          (∑ a ∈ Finset.Icc 1 (2 * V_top), ∑ b ∈ Finset.Icc 1 V,
            (doubleCancelMoebiusWeight V_top a / (a : ℝ)) *
              (ArithmeticFunction.vonMangoldt b / (b : ℝ))) =
            (∑ a ∈ Finset.Icc 1 (2 * V_top), doubleCancelMoebiusWeight V_top a / (a : ℝ)) *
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
        doubleCancelMoebiusWeight V_top ab.1 * ArithmeticFunction.vonMangoldt ab.2 / (c : ℝ)) =
      ∑ ab ∈ c.divisorsAntidiagonal.filter (fun ab ↦ ab.1 ≤ 2 * V_top ∧ ab.2 ≤ V),
        (doubleCancelMoebiusWeight V_top ab.1 / (ab.1 : ℝ)) *
          (ArithmeticFunction.vonMangoldt ab.2 / (ab.2 : ℝ)) := by
    rw [Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun ab hab ↦ ?_
    rw [Nat.mem_divisorsAntidiagonal] at hab
    have hcreal : (c : ℝ) = (ab.1 : ℝ) * (ab.2 : ℝ) := by
      exact_mod_cast hab.1.symm
    by_cases hb : ab.2 ≤ V
    · by_cases ha : ab.1 ≤ 2 * V_top
      · simp [ha, hb, hcreal]
        ring
      · have hw0 : doubleCancelMoebiusWeight V_top ab.1 = 0 := hsupp ab.1 (Nat.lt_of_not_ge ha)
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

/-- **T136.4 (Elementary PNT-Free `O(V_top)` Coefficient Bound)**:
For all `2 ≤ V_top` and `a : ℕ`, `|doubleCancelMoebiusWeight V_top a| ≤ 16 * V_top`. -/
theorem abs_doubleCancelMoebiusWeight_le {V_top : ℕ} (hV : 2 ≤ V_top) (a : ℕ) :
    |doubleCancelMoebiusWeight V_top a| ≤ 16 * (V_top : ℝ) := by
  have hV_pos : (0 : ℝ) < (V_top : ℝ) := by positivity
  set M := V_top - 1
  have hM1 : 1 ≤ M := by omega
  have hVM : (V_top : ℝ) = (M : ℝ) + 1 := by
    have : V_top = M + 1 := by omega
    exact_mod_cast this
  have hIco_eq : Finset.Ico 1 V_top = Finset.Icc 1 M := by
    ext j
    simp only [Finset.mem_Ico, Finset.mem_Icc]
    omega
  set S₀ := ∑ j ∈ Finset.Ico 1 V_top, (ArithmeticFunction.moebius j : ℝ) / (j : ℝ)
  set S₁ := ∑ j ∈ Finset.Ico 1 V_top,
    (ArithmeticFunction.moebius j : ℝ) * Real.log (j : ℝ) / (j : ℝ)
  set x₂ := (-1 - S₁ + Real.log (V_top : ℝ) * S₀) / Real.log 2
  set x₁ := -S₀ - x₂
  have hS₀_abs : |S₀| ≤ 1 := by
    dsimp [S₀]
    rw [hIco_eq]
    exact abs_sum_moebius_div_Icc_le_one hM1
  have hγ_bounds : 0 < Real.eulerMascheroniConstant ∧ Real.eulerMascheroniConstant < 1 := by
    constructor
    · have h0 := Real.eulerMascheroniSeq_lt_eulerMascheroniConstant 0
      rwa [Real.eulerMascheroniSeq_zero] at h0
    · have h1 := Real.eulerMascheroniConstant_lt_eulerMascheroniSeq' 1
      have hseq1 : Real.eulerMascheroniSeq' 1 = 1 := by
        simp [Real.eulerMascheroniSeq']
      linarith
  have hγ_abs : |Real.eulerMascheroniConstant| ≤ 1 :=
    abs_le.mpr ⟨by linarith [hγ_bounds.1], by linarith [hγ_bounds.2]⟩
  have hharm_id :
      (∑ j ∈ Finset.Icc 1 M,
          ((ArithmeticFunction.moebius j : ℝ) / (j : ℝ)) *
            (∑ r ∈ Finset.Icc 1 (M / j), (1 : ℝ) / (r : ℝ))) = 1 := by
    have hid := sum_Icc_moebius_mul_sum_Icc_div_eq hM1 (fun m ↦ (1 : ℝ) / (m : ℝ))
    simp only [Nat.cast_one, div_one] at hid
    calc
      (∑ j ∈ Finset.Icc 1 M,
          ((ArithmeticFunction.moebius j : ℝ) / (j : ℝ)) *
            (∑ r ∈ Finset.Icc 1 (M / j), (1 : ℝ) / (r : ℝ)))
          = ∑ j ∈ Finset.Icc 1 M, (ArithmeticFunction.moebius j : ℝ) *
              (∑ r ∈ Finset.Icc 1 (M / j), (1 : ℝ) / ((j * r : ℕ) : ℝ)) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            push_cast
            ring
      _ = 1 := hid
  have hnum_eq :
      -1 - S₁ + Real.log (V_top : ℝ) * S₀ =
        (∑ j ∈ Finset.Icc 1 M,
          ((ArithmeticFunction.moebius j : ℝ) / (j : ℝ)) *
            ((Real.log ((V_top : ℝ) / (j : ℝ)) - Real.log ((M / j : ℕ) : ℝ)) -
              ((∑ r ∈ Finset.Icc 1 (M / j), (1 : ℝ) / (r : ℝ)) -
                Real.log ((M / j : ℕ) : ℝ) - Real.eulerMascheroniConstant))) -
          Real.eulerMascheroniConstant * S₀ := by
    have hlogS :
        Real.log (V_top : ℝ) * S₀ - S₁ =
          ∑ j ∈ Finset.Icc 1 M,
            ((ArithmeticFunction.moebius j : ℝ) / (j : ℝ)) * Real.log ((V_top : ℝ) / (j : ℝ)) := by
      dsimp [S₀, S₁]
      rw [hIco_eq, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_Icc] at hj
      have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (by omega : 0 < j)
      rw [Real.log_div hV_pos.ne' hj_pos.ne']
      ring
    have hsum_split :
        (∑ j ∈ Finset.Icc 1 M,
          ((ArithmeticFunction.moebius j : ℝ) / (j : ℝ)) *
            ((Real.log ((V_top : ℝ) / (j : ℝ)) - Real.log ((M / j : ℕ) : ℝ)) -
              ((∑ r ∈ Finset.Icc 1 (M / j), (1 : ℝ) / (r : ℝ)) -
                Real.log ((M / j : ℕ) : ℝ) - Real.eulerMascheroniConstant))) =
          (∑ j ∈ Finset.Icc 1 M,
            ((ArithmeticFunction.moebius j : ℝ) / (j : ℝ)) * Real.log ((V_top : ℝ) / (j : ℝ))) -
          (∑ j ∈ Finset.Icc 1 M,
            ((ArithmeticFunction.moebius j : ℝ) / (j : ℝ)) *
              (∑ r ∈ Finset.Icc 1 (M / j), (1 : ℝ) / (r : ℝ))) +
          Real.eulerMascheroniConstant * S₀ := by
      have hS₀' :
          Real.eulerMascheroniConstant * S₀ =
            ∑ j ∈ Finset.Icc 1 M,
              ((ArithmeticFunction.moebius j : ℝ) / (j : ℝ)) * Real.eulerMascheroniConstant := by
        dsimp [S₀]
        rw [hIco_eq, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hS₀', ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    linarith [hharm_id, hlogS, hsum_split]
  have hterm_bound :
      ∀ j ∈ Finset.Icc 1 M,
        |((ArithmeticFunction.moebius j : ℝ) / (j : ℝ)) *
            ((Real.log ((V_top : ℝ) / (j : ℝ)) - Real.log ((M / j : ℕ) : ℝ)) -
              ((∑ r ∈ Finset.Icc 1 (M / j), (1 : ℝ) / (r : ℝ)) -
                Real.log ((M / j : ℕ) : ℝ) - Real.eulerMascheroniConstant))| ≤
          4 / (V_top : ℝ) := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (by omega : 0 < j)
    have hK1 : 1 ≤ M / j := Nat.div_pos hj.2 (by omega)
    have hK_pos : (0 : ℝ) < ((M / j : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < M / j)
    have hVK_le : (V_top : ℝ) ≤ 2 * (j : ℝ) * ((M / j : ℕ) : ℝ) := by
      have hdiv_mod := Nat.div_add_mod M j
      have hmod_lt : M % j < j := Nat.mod_lt M (by omega)
      have hV_le_nat : V_top ≤ j * (M / j) + j := by omega
      have h1_le_nat : j ≤ j * (M / j) := Nat.le_mul_of_pos_right j hK1
      have hV_le2 : V_top ≤ 2 * (j * (M / j)) := by omega
      have hV_le2' : (V_top : ℝ) ≤ ((2 * (j * (M / j)) : ℕ) : ℝ) := by exact_mod_cast hV_le2
      push_cast at hV_le2'
      linarith
    have hK_inv : 1 / ((M / j : ℕ) : ℝ) ≤ 2 * (j : ℝ) / (V_top : ℝ) := by
      rw [div_le_div_iff₀ hK_pos hV_pos]
      linarith
    have hlog_diff :
        0 ≤ Real.log ((V_top : ℝ) / (j : ℝ)) - Real.log ((M / j : ℕ) : ℝ) ∧
          Real.log ((V_top : ℝ) / (j : ℝ)) - Real.log ((M / j : ℕ) : ℝ) ≤
            1 / ((M / j : ℕ) : ℝ) := by
      have hle_ratio : ((M / j : ℕ) : ℝ) ≤ (V_top : ℝ) / (j : ℝ) := by
        rw [le_div_iff₀ hj_pos]
        have h1 : j * (M / j) ≤ M := Nat.mul_div_le M j
        have h2 : j * (M / j) ≤ V_top := by omega
        exact_mod_cast (by simpa [mul_comm] using h2)
      have hratio_ge1 : 1 ≤ ((V_top : ℝ) / (j : ℝ)) / ((M / j : ℕ) : ℝ) := by
        rw [le_div_iff₀ hK_pos]
        linarith
      have hratio_le : ((V_top : ℝ) / (j : ℝ)) / ((M / j : ℕ) : ℝ) ≤ 1 + 1 / ((M / j : ℕ) : ℝ) := by
        have hdiv_mod := Nat.div_add_mod M j
        have hmod_lt : M % j < j := Nat.mod_lt M (by omega)
        have hV_le_nat : V_top ≤ j * (M / j) + j := by omega
        have hV_le_r : (V_top : ℝ) ≤ (j : ℝ) * ((M / j : ℕ) : ℝ) + (j : ℝ) := by
          exact_mod_cast hV_le_nat
        have hVj_le : (V_top : ℝ) / (j : ℝ) ≤ ((M / j : ℕ) : ℝ) + 1 := by
          rw [div_le_iff₀ hj_pos]
          linarith
        rw [div_le_iff₀ hK_pos]
        have hadd : (1 + 1 / ((M / j : ℕ) : ℝ)) * ((M / j : ℕ) : ℝ) = ((M / j : ℕ) : ℝ) + 1 := by
          field_simp [hK_pos.ne']
        linarith
      have hlog_eq :
          Real.log ((V_top : ℝ) / (j : ℝ)) - Real.log ((M / j : ℕ) : ℝ) =
            Real.log (((V_top : ℝ) / (j : ℝ)) / ((M / j : ℕ) : ℝ)) := by
        rw [← Real.log_div (div_pos hV_pos hj_pos).ne' hK_pos.ne']
      rw [hlog_eq]
      refine ⟨Real.log_nonneg hratio_ge1, ?_⟩
      have hlog1 := Real.log_le_sub_one_of_pos (lt_of_lt_of_le (by norm_num) hratio_ge1)
      linarith
    have hharm_err := abs_sum_Icc_inv_sub_log_sub_eulerMascheroni_le hK1
    have hinner :
        |(Real.log ((V_top : ℝ) / (j : ℝ)) - Real.log ((M / j : ℕ) : ℝ)) -
            ((∑ r ∈ Finset.Icc 1 (M / j), (1 : ℝ) / (r : ℝ)) -
              Real.log ((M / j : ℕ) : ℝ) - Real.eulerMascheroniConstant)| ≤
          4 * (j : ℝ) / (V_top : ℝ) := by
      have h1 : |Real.log ((V_top : ℝ) / (j : ℝ)) - Real.log ((M / j : ℕ) : ℝ)| ≤
          2 * (j : ℝ) / (V_top : ℝ) := by
        rw [abs_of_nonneg hlog_diff.1]
        linarith
      have h2 : |(∑ r ∈ Finset.Icc 1 (M / j), (1 : ℝ) / (r : ℝ)) -
          Real.log ((M / j : ℕ) : ℝ) - Real.eulerMascheroniConstant| ≤ 2 * (j : ℝ) / (V_top : ℝ) := by
        linarith
      calc
        |(Real.log ((V_top : ℝ) / (j : ℝ)) - Real.log ((M / j : ℕ) : ℝ)) -
            ((∑ r ∈ Finset.Icc 1 (M / j), (1 : ℝ) / (r : ℝ)) -
              Real.log ((M / j : ℕ) : ℝ) - Real.eulerMascheroniConstant)|
            ≤ |Real.log ((V_top : ℝ) / (j : ℝ)) - Real.log ((M / j : ℕ) : ℝ)| +
                |(∑ r ∈ Finset.Icc 1 (M / j), (1 : ℝ) / (r : ℝ)) -
                  Real.log ((M / j : ℕ) : ℝ) - Real.eulerMascheroniConstant| := abs_sub _ _
        _ ≤ 2 * (j : ℝ) / (V_top : ℝ) + 2 * (j : ℝ) / (V_top : ℝ) := add_le_add h1 h2
        _ = 4 * (j : ℝ) / (V_top : ℝ) := by ring
    rw [abs_mul, abs_div, abs_of_pos hj_pos]
    have hμ : |(ArithmeticFunction.moebius j : ℝ)| ≤ 1 := by
      exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := j)
    have hμj : |(ArithmeticFunction.moebius j : ℝ)| / (j : ℝ) ≤ 1 / (j : ℝ) :=
      div_le_div_of_nonneg_right hμ hj_pos.le
    calc
      (|(ArithmeticFunction.moebius j : ℝ)| / (j : ℝ)) *
          |(Real.log ((V_top : ℝ) / (j : ℝ)) - Real.log ((M / j : ℕ) : ℝ)) -
            ((∑ r ∈ Finset.Icc 1 (M / j), (1 : ℝ) / (r : ℝ)) -
              Real.log ((M / j : ℕ) : ℝ) - Real.eulerMascheroniConstant)|
          ≤ (1 / (j : ℝ)) * (4 * (j : ℝ) / (V_top : ℝ)) := by
            exact mul_le_mul hμj hinner (abs_nonneg _) (by positivity)
      _ = 4 / (V_top : ℝ) := by
            field_simp [hj_pos.ne', hV_pos.ne']
  have hnum_abs : |-1 - S₁ + Real.log (V_top : ℝ) * S₀| ≤ 5 := by
    rw [hnum_eq]
    have hsum_abs :
        |∑ j ∈ Finset.Icc 1 M,
          ((ArithmeticFunction.moebius j : ℝ) / (j : ℝ)) *
            ((Real.log ((V_top : ℝ) / (j : ℝ)) - Real.log ((M / j : ℕ) : ℝ)) -
              ((∑ r ∈ Finset.Icc 1 (M / j), (1 : ℝ) / (r : ℝ)) -
                Real.log ((M / j : ℕ) : ℝ) - Real.eulerMascheroniConstant))| ≤ 4 := by
      have htri := Finset.abs_sum_le_sum_abs
        (fun j ↦ ((ArithmeticFunction.moebius j : ℝ) / (j : ℝ)) *
          ((Real.log ((V_top : ℝ) / (j : ℝ)) - Real.log ((M / j : ℕ) : ℝ)) -
            ((∑ r ∈ Finset.Icc 1 (M / j), (1 : ℝ) / (r : ℝ)) -
              Real.log ((M / j : ℕ) : ℝ) - Real.eulerMascheroniConstant)))
        (Finset.Icc 1 M)
      have hle_sum :
          (∑ j ∈ Finset.Icc 1 M,
            |((ArithmeticFunction.moebius j : ℝ) / (j : ℝ)) *
              ((Real.log ((V_top : ℝ) / (j : ℝ)) - Real.log ((M / j : ℕ) : ℝ)) -
                ((∑ r ∈ Finset.Icc 1 (M / j), (1 : ℝ) / (r : ℝ)) -
                  Real.log ((M / j : ℕ) : ℝ) - Real.eulerMascheroniConstant))|) ≤
            ∑ _j ∈ Finset.Icc 1 M, (4 / (V_top : ℝ)) := Finset.sum_le_sum hterm_bound
      have hconst : (∑ _j ∈ Finset.Icc 1 M, (4 / (V_top : ℝ))) ≤ 4 := by
        rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc]
        have hM_eq : M + 1 - 1 = M := by omega
        rw [hM_eq]
        rw [mul_div_assoc', div_le_iff₀ hV_pos]
        linarith
      linarith
    have hγS : |Real.eulerMascheroniConstant * S₀| ≤ 1 := by
      rw [abs_mul]
      nlinarith [abs_nonneg Real.eulerMascheroniConstant, abs_nonneg S₀, hγ_abs, hS₀_abs]
    have htri_sub := abs_sub
      (∑ j ∈ Finset.Icc 1 M,
        ((ArithmeticFunction.moebius j : ℝ) / (j : ℝ)) *
          ((Real.log ((V_top : ℝ) / (j : ℝ)) - Real.log ((M / j : ℕ) : ℝ)) -
            ((∑ r ∈ Finset.Icc 1 (M / j), (1 : ℝ) / (r : ℝ)) -
              Real.log ((M / j : ℕ) : ℝ) - Real.eulerMascheroniConstant)))
      (Real.eulerMascheroniConstant * S₀)
    linarith
  have hx₂_abs : |x₂| ≤ 15 / 2 := by
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlog2_gt : (0.69 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
    dsimp [x₂]
    rw [abs_div, abs_of_pos hlog2_pos, div_le_iff₀ hlog2_pos]
    nlinarith
  have hx₁_abs : |x₁| ≤ 16 := by
    dsimp [x₁]
    calc
      |-S₀ - x₂| ≤ |-S₀| + |x₂| := abs_sub _ _
      _ = |S₀| + |x₂| := by rw [abs_neg]
      _ ≤ 1 + 15 / 2 := add_le_add hS₀_abs hx₂_abs
      _ ≤ 16 := by norm_num
  unfold doubleCancelMoebiusWeight
  dsimp only
  split_ifs with ha1 ha2 ha3
  · have hμ : |(ArithmeticFunction.moebius a : ℝ)| ≤ 1 := by
      exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := a)
    linarith
  · rw [abs_mul, abs_of_pos hV_pos]
    change (V_top : ℝ) * |x₁| ≤ 16 * (V_top : ℝ)
    nlinarith
  · rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * (V_top : ℝ))]
    change 2 * (V_top : ℝ) * |x₂| ≤ 16 * (V_top : ℝ)
    nlinarith
  · simp only [abs_zero]
    positivity

end Andrica
