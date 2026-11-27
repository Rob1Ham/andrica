import Andrica.SharpCenteredFractionalGateway
import Andrica.EulerMascheroniDivisorMainTerm
import Mathlib.NumberTheory.LSeries.WeakPNT

/-!
# Task `T91` — Unconditional Mertens First Theorem (`-γ`) & 100%-GRH-Free `(9 / 10) * H` Centered Cofactor Gateway (`3P`)

Isolated Neon proof task (`Andrica/Tasks/T91_UnconditionalMertensGateway.lean`).
Read `Andrica/SharpCenteredFractionalGateway.lean` (`T85`: `andricaVonMangoldtFracSum`,
`counterexample_dirichlet_hyperbola_exact_frac_psi`, `exists_sharp_centered_cofactor_gateway_of_rh`),
`Andrica/CenteredCofactorGateway.lean` (`sum_Ioc_one_log_bounds`),
`Andrica/EulerMascheroniDivisorMainTerm.lean` (`T89.1`: `abs_sum_Icc_inv_sub_log_sub_eulerMascheroni_le`),
and `.lake/packages/mathlib/Mathlib/NumberTheory/LSeries/WeakPNT.lean` (`Chebyshev.tendsto_psi_div_atTop`) first!

Eliminates `RiemannHypothesis` AND `[Fact DirichletLNonvanishingRightOfHalf]` from **Endgame Gateway 3P** (`T85`)
via Landau's asymmetric `B * D` Dirichlet hyperbola identity (`0 / 1,500` Gate-0 violations in `wave21_gate0_t91_t92_t93.py`):
1. `sum_log_Ioc_mul_asymmetric_hyperbola`: Exact discrete identity for `∑_{m ∈ Ioc 1 (B * D)} log m` splitting
   `d * k ≤ B * D` at `d ≤ B` (`k ≤ (B * D) / d`) vs. `B < d` (`k ≤ D`, contributing `Λ(k) * ((B * D) / k - B)`).
2. `tendsto_sum_vonMangoldt_div_sub_log_neg_eulerMascheroni`: **Unconditional Mertens First Theorem with Exact
   Euler–Mascheroni Constant `-γ`**: `(∑_{k=2}^D Λ(k)/k) - log D → -γ` as `D → ∞`!
3. `exists_unconditional_sharp_centered_cofactor_gateway`: **100% GRH-Free Endgame Gateway 3P (`0.90 * H`)**,
   upgrading `exists_sharp_centered_cofactor_gateway_of_rh` / `..._of_solvedGRH` to zero unproven hypotheses!

Proof Guide for `T91.1`:
- Follow `sum_log_Ioc_one_sq_hyperbola` in `Andrica/CenteredCofactorGateway.lean` (`lines 45-200`):
  write `∑ m ∈ Ioc 1 (B * D), log m = ∑ dk ∈ Pairs, Λ(dk.2)` where
  `Pairs := ((Icc 1 (B * D)) ×ˢ (Icc 2 (B * D))).filter (fun dk ↦ dk.1 * dk.2 ≤ B * D)`.
- Split `Pairs` into `P_d := Pairs.filter (fun dk ↦ dk.1 ≤ B)` and `P_k := Pairs.filter (fun dk ↦ B < dk.1)`.
- On `P_d`: fiber over `d ∈ Icc 1 B` gives `k ∈ Ioc 1 ((B * D) / d)`, whose `Λ`-sum is `Chebyshev.psi (((B * D) / d : ℕ) : ℝ)`
  (since `Λ 1 = 0`).
- On `P_k`: if `B < dk.1` and `dk.1 * dk.2 ≤ B * D`, then `(B + 1) * dk.2 ≤ B * D < (B + 1) * D`? Careful: if `D < dk.2`,
  then `dk.2 ≥ D + 1` and `dk.1 ≥ B + 1`, so `dk.1 * dk.2 ≥ (B + 1)*(D + 1) > B * D`, contradiction! Hence `dk.2 ≤ D`!
  And for each `k ∈ Icc 2 D`, `B ≤ (B * D) / k` (since `B * k ≤ B * D`), so `{d ∈ Icc 1 (B * D) : B < d ∧ d * k ≤ B * D}`
  is `Ioc B ((B * D) / k)`, which has cardinality `(B * D) / k - B`!

Proof Guide for `T91.2`:
- Use `Metric.tendsto_atTop`: given `ε > 0`, choose `B : ℕ` with `2 ≤ B` and `16 / (B : ℝ) < ε / 2` (e.g. `B = Nat.ceil (32 / ε) + 2`).
- Divide `T91.1` by `((B * D : ℕ) : ℝ)` for `D ≥ 2`:
  * `(∑ m ∈ Ioc 1 (B * D), log m) / (B * D) → log B + log D - 1` up to `o_D(1)` via `sum_Ioc_one_log_bounds` (`B * D ≥ 2`).
  * For fixed `B`, each `d ∈ Icc 1 B` has `Chebyshev.psi (((B * D) / d : ℕ) : ℝ) / ((B * D : ℕ) : ℝ) → 1 / (d : ℝ)` as `D → ∞`
    via `Chebyshev.tendsto_psi_div_atTop` (`((B * D) / d : ℝ) / ((B * D : ℝ) / d) → 1`), so the finite sum over `d ∈ Icc 1 B`
    tends to `∑ d ∈ Icc 1 B, 1 / (d : ℝ)`, which is within `1 / (B : ℝ)` of `log B + γ` by `T89.1`!
  * Rewrite `(((B * D) / k - B : ℕ) : ℝ) = ((B * D : ℝ) / k) - ((((B * D) % k : ℕ) : ℝ) / k) - B` (`B ≤ (B * D) / k` for `k ≤ D`).
    Dividing `∑_{k=2}^D Λ(k) * (...)` by `B * D` gives `(∑_{k=2}^D Λ(k)/k) - Frac(B, D) - Chebyshev.psi (D : ℝ) / (D : ℝ)`, where
    `0 ≤ Frac(B, D) ≤ Chebyshev.psi (D : ℝ) / ((B * D : ℕ) : ℝ) ≤ 6 / (B : ℝ)` (`Chebyshev.psi_le_const_mul_self`, `log 4 + 4 ≤ 6`),
    and `Chebyshev.psi (D : ℝ) / (D : ℝ) → 1` (`Chebyshev.tendsto_psi_div_atTop`)!
  * Notice `log B` and `-1` cancel identically!

Proof Guide for `T91.3`:
- Combine `T91.2` with `T89.1` (`abs_sum_Icc_inv_sub_log_sub_eulerMascheroni_le`) to get `∃ D₀, ∀ D ≥ D₀,
  (∑ k ∈ Icc 2 D, Λ(k)/k) + (∑ d ∈ Icc 2 D, 1/d) ≤ 2 * log D - 1 + 1 / 100` (since `(∑_{d=2}^D 1/d) = (∑_{d=1}^D 1/d) - 1`).
- Then adapt lines `1094–1326` of `Andrica/SharpCenteredFractionalGateway.lean` (`psi_sub_psi_le_three_log_sq_of_not_andricaAt`
  is unconditionally true!) using `D₀` instead of `(200 * C_M) ^ 16`!

Do NOT edit any other file. Keep every `theorem` signature below byte-for-byte identical.
No `sorry`, no `axiom`, no `native_decide`.
-/

namespace Andrica

/-- **T91.1 (Landau Asymmetric `B * D` Dirichlet Hyperbola Identity)**:
For all `B, D ≥ 1`, `∑_{m ∈ Ioc 1 (B * D)} log m` decomposes into `∑_{d=1}^B ψ((B * D) / d)` plus
`∑_{k=2}^D Λ(k) * ((B * D) / k - B)`. -/
theorem sum_log_Ioc_mul_asymmetric_hyperbola {B D : ℕ} (hB : 1 ≤ B) (hD : 1 ≤ D) :
    (∑ m ∈ Finset.Ioc 1 (B * D), Real.log (m : ℝ)) =
      (∑ d ∈ Finset.Icc 1 B, Chebyshev.psi (((B * D) / d : ℕ) : ℝ)) +
      (∑ k ∈ Finset.Icc 2 D,
        ArithmeticFunction.vonMangoldt k * (((B * D) / k - B : ℕ) : ℝ)) := by
  set U := B * D
  have hB_le_U : B ≤ U := Nat.le_mul_of_pos_right B hD
  have hD_le_U : D ≤ U := Nat.le_mul_of_pos_left D hB
  have hlog_eq :
      (∑ m ∈ Finset.Ioc 1 U, Real.log (m : ℝ)) =
        ∑ m ∈ Finset.Ioc 1 U, ∑ k ∈ m.divisors.filter (fun k ↦ 2 ≤ k),
          ArithmeticFunction.vonMangoldt k := by
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [← ArithmeticFunction.vonMangoldt_sum]
    have hsplit := Finset.sum_filter_add_sum_filter_not m.divisors (fun k ↦ 2 ≤ k)
      (fun k ↦ ArithmeticFunction.vonMangoldt k)
    have hzero :
        (∑ k ∈ m.divisors.filter (fun k ↦ ¬ 2 ≤ k), ArithmeticFunction.vonMangoldt k) = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      rw [Finset.mem_filter, Nat.mem_divisors] at hk
      have hk_pos : 0 < k :=
        Nat.pos_of_dvd_of_pos hk.1.1 (lt_of_le_of_lt (by omega) (Finset.mem_Ioc.mp hm).1)
      have hk1 : k = 1 := by omega
      rw [hk1, ArithmeticFunction.vonMangoldt_apply_one]
    linarith
  rw [hlog_eq, Finset.sum_sigma']
  set S0 := (Finset.Ioc 1 U).sigma (fun m ↦ m.divisors.filter (fun k ↦ 2 ≤ k))
  set Pairs := ((Finset.Icc 1 U) ×ˢ (Finset.Icc 2 U)).filter
    (fun dk : ℕ × ℕ ↦ dk.1 * dk.2 ≤ U)
  have hbij_pairs : (∑ x ∈ S0, ArithmeticFunction.vonMangoldt x.2) =
      ∑ dk ∈ Pairs, ArithmeticFunction.vonMangoldt dk.2 := by
    refine Finset.sum_bij'
      (fun x _ ↦ (x.1 / x.2, x.2))
      (fun dk _ ↦ ⟨dk.1 * dk.2, dk.2⟩)
      (fun x hx ↦ ?_)
      (fun dk hdk ↦ ?_)
      (fun x hx ↦ ?_)
      (fun dk hdk ↦ ?_)
      (fun _ _ ↦ rfl)
    · simp only [S0, Finset.mem_sigma, Finset.mem_Ioc, Finset.mem_filter, Nat.mem_divisors] at hx
      rcases hx with ⟨⟨hm1, hmU⟩, ⟨hk_dvd, _⟩, hk2⟩
      have hk_pos : 0 < x.2 := by omega
      have hmul : (x.1 / x.2) * x.2 = x.1 := Nat.div_mul_cancel hk_dvd
      have hk_le_m : x.2 ≤ x.1 := Nat.le_of_dvd (by omega) hk_dvd
      have hd_pos : 0 < x.1 / x.2 := Nat.div_pos hk_le_m hk_pos
      have hd_le_m : x.1 / x.2 ≤ x.1 := Nat.div_le_self x.1 x.2
      simp only [Pairs, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
      refine ⟨⟨⟨by omega, by omega⟩, ⟨hk2, by omega⟩⟩, ?_⟩
      rw [hmul]
      exact hmU
    · simp only [Pairs, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hdk
      rcases hdk with ⟨⟨⟨hd1, _⟩, ⟨hk2, _⟩⟩, hmU⟩
      simp only [S0, Finset.mem_sigma, Finset.mem_Ioc, Finset.mem_filter, Nat.mem_divisors]
      have hgt1 : 1 < dk.1 * dk.2 := by nlinarith
      refine ⟨⟨hgt1, hmU⟩, ⟨dvd_mul_left dk.2 dk.1, by omega⟩, hk2⟩
    · simp only [S0, Finset.mem_sigma, Finset.mem_filter, Nat.mem_divisors] at hx
      ext <;> simp [Nat.div_mul_cancel hx.2.1.1]
    · simp only [Pairs, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hdk
      ext <;> simp [Nat.mul_div_cancel _ (by omega : 0 < dk.2)]
  rw [hbij_pairs]
  set P_d := Pairs.filter (fun dk : ℕ × ℕ ↦ dk.1 ≤ B)
  set P_k := Pairs.filter (fun dk : ℕ × ℕ ↦ B < dk.1)
  have hP_union : Pairs = P_d ∪ P_k := by
    ext dk
    simp only [Finset.mem_union, P_d, P_k, Finset.mem_filter]
    constructor
    · intro h
      rcases le_or_gt dk.1 B with hdB | hdB
      · exact Or.inl ⟨h, hdB⟩
      · exact Or.inr ⟨h, hdB⟩
    · rintro (h | h) <;> exact h.1
  have hdisj : Disjoint P_d P_k := by
    rw [Finset.disjoint_left]
    intro dk h1 h2
    simp only [P_d, P_k, Finset.mem_filter] at h1 h2
    omega
  rw [hP_union, Finset.sum_union hdisj]
  have hsum_d : (∑ dk ∈ P_d, ArithmeticFunction.vonMangoldt dk.2) =
      ∑ d ∈ Finset.Icc 1 B, Chebyshev.psi ((U / d : ℕ) : ℝ) := by
    set S_d := (Finset.Icc 1 B).sigma (fun d ↦ Finset.Ioc 1 (U / d))
    have hbij_d : (∑ dk ∈ P_d, ArithmeticFunction.vonMangoldt dk.2) =
        ∑ x ∈ S_d, ArithmeticFunction.vonMangoldt x.2 := by
      refine Finset.sum_bij'
        (fun dk _ ↦ ⟨dk.1, dk.2⟩)
        (fun x _ ↦ (x.1, x.2))
        (fun dk hdk ↦ ?_)
        (fun x hx ↦ ?_)
        (fun _ _ ↦ rfl)
        (fun _ _ ↦ rfl)
        (fun _ _ ↦ rfl)
      · simp only [P_d, Finset.mem_filter, Pairs, Finset.mem_product, Finset.mem_Icc] at hdk
        rcases hdk with ⟨⟨⟨⟨hd1, _⟩, ⟨hk2, _⟩⟩, hmU⟩, hdB⟩
        have hkU : dk.2 ≤ U / dk.1 := by
          refine (Nat.le_div_iff_mul_le (by omega : 0 < dk.1)).mpr ?_
          rw [mul_comm]
          exact hmU
        simp only [S_d, Finset.mem_sigma, Finset.mem_Icc, Finset.mem_Ioc]
        exact ⟨⟨hd1, hdB⟩, ⟨by omega, hkU⟩⟩
      · simp only [S_d, Finset.mem_sigma, Finset.mem_Icc, Finset.mem_Ioc] at hx
        rcases hx with ⟨⟨hd1, hdB⟩, ⟨hk1, hkU⟩⟩
        have hmU : x.1 * x.2 ≤ U := by
          rw [mul_comm]
          exact (Nat.le_div_iff_mul_le (by omega : 0 < x.1)).mp hkU
        have hkU' : x.2 ≤ U := le_trans hkU (Nat.div_le_self U x.1)
        simp only [P_d, Finset.mem_filter, Pairs, Finset.mem_product, Finset.mem_Icc]
        exact ⟨⟨⟨⟨hd1, hdB.trans hB_le_U⟩, ⟨by omega, hkU'⟩⟩, hmU⟩, hdB⟩
    rw [hbij_d]
    dsimp only [S_d]
    rw [← Finset.sum_sigma' (f := fun _ k ↦ ArithmeticFunction.vonMangoldt k)]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    simp only [Finset.mem_Icc] at hd
    have h1_div : 1 ≤ U / d := Nat.div_pos (hd.2.trans hB_le_U) (by omega)
    rw [Chebyshev.psi, Nat.floor_natCast]
    have hIoc : Finset.Ioc 0 (U / d) = insert 1 (Finset.Ioc 1 (U / d)) := by
      ext k
      simp only [Finset.mem_Ioc, Finset.mem_insert]
      omega
    have hnot : (1 : ℕ) ∉ Finset.Ioc 1 (U / d) := by simp
    rw [hIoc, Finset.sum_insert hnot, ArithmeticFunction.vonMangoldt_apply_one, zero_add]
  have hsum_k : (∑ dk ∈ P_k, ArithmeticFunction.vonMangoldt dk.2) =
      ∑ k ∈ Finset.Icc 2 D, ArithmeticFunction.vonMangoldt k * ((U / k - B : ℕ) : ℝ) := by
    set S_k := (Finset.Icc 2 D).sigma (fun k ↦ Finset.Ioc B (U / k))
    have hbij_k : (∑ dk ∈ P_k, ArithmeticFunction.vonMangoldt dk.2) =
        ∑ x ∈ S_k, ArithmeticFunction.vonMangoldt x.1 := by
      refine Finset.sum_bij'
        (fun dk _ ↦ ⟨dk.2, dk.1⟩)
        (fun x _ ↦ (x.2, x.1))
        (fun dk hdk ↦ ?_)
        (fun x hx ↦ ?_)
        (fun _ _ ↦ rfl)
        (fun _ _ ↦ rfl)
        (fun _ _ ↦ rfl)
      · simp only [P_k, Finset.mem_filter, Pairs, Finset.mem_product, Finset.mem_Icc] at hdk
        rcases hdk with ⟨⟨⟨⟨_, _⟩, ⟨hk2, _⟩⟩, hmU⟩, hdB⟩
        have hkD : dk.2 ≤ D := by
          by_contra hgt
          have h1 : B + 1 ≤ dk.1 := by omega
          have h2 : D + 1 ≤ dk.2 := by omega
          have hmul : (B + 1) * (D + 1) ≤ dk.1 * dk.2 := Nat.mul_le_mul h1 h2
          have hU_lt : U < (B + 1) * (D + 1) := by
            dsimp [U]
            nlinarith
          omega
        have hdU : dk.1 ≤ U / dk.2 := (Nat.le_div_iff_mul_le (by omega : 0 < dk.2)).mpr hmU
        simp only [S_k, Finset.mem_sigma, Finset.mem_Icc, Finset.mem_Ioc]
        exact ⟨⟨hk2, hkD⟩, ⟨hdB, hdU⟩⟩
      · simp only [S_k, Finset.mem_sigma, Finset.mem_Icc, Finset.mem_Ioc] at hx
        rcases hx with ⟨⟨hk2, hkD⟩, ⟨hdB, hdU⟩⟩
        have hmU : x.2 * x.1 ≤ U := (Nat.le_div_iff_mul_le (by omega : 0 < x.1)).mp hdU
        have hdU' : x.2 ≤ U := le_trans hdU (Nat.div_le_self U x.1)
        simp only [P_k, Finset.mem_filter, Pairs, Finset.mem_product, Finset.mem_Icc]
        exact ⟨⟨⟨⟨by omega, hdU'⟩, ⟨hk2, hkD.trans hD_le_U⟩⟩, hmU⟩, hdB⟩
    rw [hbij_k]
    dsimp only [S_k]
    rw [← Finset.sum_sigma' (f := fun k _ ↦ ArithmeticFunction.vonMangoldt k)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Ioc, mul_comm]
  rw [hsum_d, hsum_k]

private lemma psi_Ioc_two_eq (D : ℕ) :
    (∑ k ∈ Finset.Icc 2 D, ArithmeticFunction.vonMangoldt k) = Chebyshev.psi (D : ℝ) := by
  rw [Chebyshev.psi, Nat.floor_natCast]
  rcases eq_or_ne D 0 with rfl | hD
  · simp
  · have hIoc : Finset.Ioc 0 D = insert 1 (Finset.Icc 2 D) := by
      ext k
      simp only [Finset.mem_Ioc, Finset.mem_insert, Finset.mem_Icc]
      omega
    have hnot : (1 : ℕ) ∉ Finset.Icc 2 D := by simp
    rw [hIoc, Finset.sum_insert hnot, ArithmeticFunction.vonMangoldt_apply_one, zero_add]

/-- **T91.2 (Unconditional Mertens First Theorem with Exact Euler–Mascheroni Constant `-γ`)**:
As `D → ∞`, `(∑_{k=2}^D Λ(k) / k) - log D` converges unconditionally to `-Real.eulerMascheroniConstant`. -/
theorem tendsto_sum_vonMangoldt_div_sub_log_neg_eulerMascheroni :
    Filter.Tendsto
      (fun D : ℕ ↦
        (∑ k ∈ Finset.Icc 2 D, ArithmeticFunction.vonMangoldt k / (k : ℝ)) - Real.log (D : ℝ))
      Filter.atTop (nhds (-Real.eulerMascheroniConstant)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  set B : ℕ := Nat.ceil (16 / ε) + 2
  have hB2 : 2 ≤ B := by omega
  have hB1 : 1 ≤ B := by omega
  have hB_pos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast (by omega : 0 < B)
  have hB_gt : 16 / ε < (B : ℝ) := by
    have h1 : 16 / ε ≤ (Nat.ceil (16 / ε) : ℝ) := Nat.le_ceil _
    have h2 : (B : ℝ) = (Nat.ceil (16 / ε) : ℝ) + 2 := by
      dsimp [B]; push_cast; ring
    linarith
  have h7B : 7 / (B : ℝ) < ε / 2 := by
    have h16B : 16 / (B : ℝ) < ε :=
      (div_lt_iff₀ hB_pos).mpr (by linarith [(div_lt_iff₀ hε).mp hB_gt])
    have h7_le_8 : 7 / (B : ℝ) ≤ 8 / (B : ℝ) := by gcongr; norm_num
    linarith [show 8 / (B : ℝ) = (16 / (B : ℝ)) / 2 by ring]
  have hL_B :
      |(∑ d ∈ Finset.Icc 1 B, (1 : ℝ) / (d : ℝ)) - Real.log (B : ℝ) -
          Real.eulerMascheroniConstant| ≤ 1 / (B : ℝ) :=
    abs_sum_Icc_inv_sub_log_sub_eulerMascheroni_le hB1
  set L_B : ℝ := ∑ d ∈ Finset.Icc 1 B, (1 : ℝ) / (d : ℝ)
  have h_Ioc_tend : Filter.Tendsto
      (fun D : ℕ ↦
        (∑ m ∈ Finset.Ioc 1 (B * D), Real.log (m : ℝ)) / ((B : ℝ) * (D : ℝ)) -
          (Real.log (B : ℝ) + Real.log (D : ℝ) - 1))
      Filter.atTop (nhds 0) := by
    have h_upper_tend : Filter.Tendsto
        (fun D : ℕ ↦ (3 + Real.log (B : ℝ)) / Real.sqrt (D : ℝ))
        Filter.atTop (nhds 0) := by
      have hsqrt_atTop : Filter.Tendsto (fun D : ℕ ↦ Real.sqrt (D : ℝ)) Filter.atTop Filter.atTop :=
        Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
      exact tendsto_const_nhds.div_atTop hsqrt_atTop
    refine squeeze_zero' (f := fun D : ℕ ↦
        (∑ m ∈ Finset.Ioc 1 (B * D), Real.log (m : ℝ)) / ((B : ℝ) * (D : ℝ)) -
          (Real.log (B : ℝ) + Real.log (D : ℝ) - 1))
      ?_ ?_ h_upper_tend
    · refine Filter.eventually_atTop.mpr ⟨1, fun D hD ↦ ?_⟩
      have hBD2 : 2 ≤ B * D := by nlinarith
      have hBD_pos : (0 : ℝ) < ((B * D : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < B * D)
      have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (by omega : 0 < D)
      have hbnd := (sum_Ioc_one_log_bounds hBD2).1
      have hlogBD : Real.log ((B * D : ℕ) : ℝ) = Real.log (B : ℝ) + Real.log (D : ℝ) := by
        rw [Nat.cast_mul, Real.log_mul hB_pos.ne' hD_pos.ne']
      have hdiv := div_le_div_of_nonneg_right hbnd hBD_pos.le
      have hBD_cast : ((B * D : ℕ) : ℝ) = (B : ℝ) * (D : ℝ) := by push_cast; ring
      rw [hlogBD, hBD_cast] at hdiv
      have hdiv' : Real.log (B : ℝ) + Real.log (D : ℝ) - 1 + 1 / ((B : ℝ) * (D : ℝ)) =
          ((B : ℝ) * (D : ℝ) * (Real.log (B : ℝ) + Real.log (D : ℝ)) -
            (B : ℝ) * (D : ℝ) + 1) / ((B : ℝ) * (D : ℝ)) := by
        field_simp [hB_pos.ne', hD_pos.ne']
      have hinv_nn : 0 ≤ 1 / ((B : ℝ) * (D : ℝ)) := by positivity
      linarith
    · refine Filter.eventually_atTop.mpr ⟨1, fun D hD ↦ ?_⟩
      have hBD2 : 2 ≤ B * D := by nlinarith
      have hBD_pos : (0 : ℝ) < ((B * D : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < B * D)
      have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (by omega : 0 < D)
      have hD_ge1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
      have hbnd := (sum_Ioc_one_log_bounds hBD2).2
      have hlogBD : Real.log ((B * D : ℕ) : ℝ) = Real.log (B : ℝ) + Real.log (D : ℝ) := by
        rw [Nat.cast_mul, Real.log_mul hB_pos.ne' hD_pos.ne']
      have hdiv := div_le_div_of_nonneg_right hbnd hBD_pos.le
      have hBD_cast : ((B * D : ℕ) : ℝ) = (B : ℝ) * (D : ℝ) := by push_cast; ring
      rw [hlogBD, hBD_cast] at hdiv
      have hdiv' : Real.log (B : ℝ) + Real.log (D : ℝ) - 1 +
            (1 + Real.log (B : ℝ) + Real.log (D : ℝ)) / ((B : ℝ) * (D : ℝ)) =
          ((B : ℝ) * (D : ℝ) * (Real.log (B : ℝ) + Real.log (D : ℝ)) -
            (B : ℝ) * (D : ℝ) + 1 + (Real.log (B : ℝ) + Real.log (D : ℝ))) /
              ((B : ℝ) * (D : ℝ)) := by
        field_simp [hB_pos.ne', hD_pos.ne']
        ring
      have hsqrt_pos : 0 < Real.sqrt (D : ℝ) := Real.sqrt_pos.mpr hD_pos
      have hsqrt_ge1 : 1 ≤ Real.sqrt (D : ℝ) := Real.one_le_sqrt.mpr hD_ge1
      have hlogD_le : Real.log (D : ℝ) ≤ 2 * Real.sqrt (D : ℝ) := by
        have h1 : Real.log (D : ℝ) = 2 * Real.log (Real.sqrt (D : ℝ)) := by
          rw [Real.log_sqrt hD_pos.le]; ring
        have h2 : Real.log (Real.sqrt (D : ℝ)) ≤ Real.sqrt (D : ℝ) - 1 :=
          Real.log_le_sub_one_of_pos hsqrt_pos
        linarith
      have hlogB_nn : 0 ≤ Real.log (B : ℝ) := Real.log_nonneg (by exact_mod_cast hB1)
      have hnum_le : 1 + Real.log (B : ℝ) + Real.log (D : ℝ) ≤
          (3 + Real.log (B : ℝ)) * Real.sqrt (D : ℝ) := by
        have h1 : 1 + Real.log (B : ℝ) ≤ (1 + Real.log (B : ℝ)) * Real.sqrt (D : ℝ) :=
          le_mul_of_one_le_right (by linarith) hsqrt_ge1
        linarith
      have h_le_sqrt : (1 + Real.log (B : ℝ) + Real.log (D : ℝ)) / ((B : ℝ) * (D : ℝ)) ≤
          (3 + Real.log (B : ℝ)) / Real.sqrt (D : ℝ) := by
        have hD_sq : (D : ℝ) = Real.sqrt (D : ℝ) * Real.sqrt (D : ℝ) :=
          (Real.mul_self_sqrt hD_pos.le).symm
        have hB_ge1 : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB1
        calc (1 + Real.log (B : ℝ) + Real.log (D : ℝ)) / ((B : ℝ) * (D : ℝ))
            ≤ (1 + Real.log (B : ℝ) + Real.log (D : ℝ)) / (1 * (D : ℝ)) := by
              refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
              exact mul_le_mul_of_nonneg_right hB_ge1 hD_pos.le
          _ = (1 + Real.log (B : ℝ) + Real.log (D : ℝ)) / (Real.sqrt (D : ℝ) * Real.sqrt (D : ℝ)) := by
              rw [one_mul]
              conv_lhs => rhs; rw [hD_sq]
          _ ≤ ((3 + Real.log (B : ℝ)) * Real.sqrt (D : ℝ)) / (Real.sqrt (D : ℝ) * Real.sqrt (D : ℝ)) := by
              gcongr
          _ = (3 + Real.log (B : ℝ)) / Real.sqrt (D : ℝ) := by
              field_simp [hsqrt_pos.ne']
      linarith
  have h_T1_tend : Filter.Tendsto
      (fun D : ℕ ↦
        (∑ d ∈ Finset.Icc 1 B, Chebyshev.psi (((B * D) / d : ℕ) : ℝ)) / ((B : ℝ) * (D : ℝ)))
      Filter.atTop (nhds L_B) := by
    simp_rw [Finset.sum_div]
    refine tendsto_finsetSum (Finset.Icc 1 B) fun d hd ↦ ?_
    simp only [Finset.mem_Icc] at hd
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
    have hq_atTop : Filter.Tendsto (fun D : ℕ ↦ (((B * D) / d : ℕ) : ℝ)) Filter.atTop Filter.atTop := by
      refine Filter.tendsto_atTop_atTop.mpr fun M ↦ ⟨Nat.ceil M + 1, fun D hD ↦ ?_⟩
      have hD_le_q : D ≤ (B * D) / d :=
        (Nat.le_div_iff_mul_le (by omega : 0 < d)).mpr
          (by rw [mul_comm]; exact Nat.mul_le_mul_right D hd.2)
      have hM_le_D : M ≤ (D : ℝ) := by
        have hceil : M ≤ (Nat.ceil M : ℝ) := Nat.le_ceil M
        have hnat : Nat.ceil M ≤ D := by omega
        exact hceil.trans (by exact_mod_cast hnat)
      exact hM_le_D.trans (by exact_mod_cast hD_le_q)
    have hpsi_q : Filter.Tendsto
        (fun D : ℕ ↦ Chebyshev.psi (((B * D) / d : ℕ) : ℝ) / (((B * D) / d : ℕ) : ℝ))
        Filter.atTop (nhds 1) :=
      Chebyshev.tendsto_psi_div_atTop.comp hq_atTop
    have hratio : Filter.Tendsto
        (fun D : ℕ ↦ (((B * D) / d : ℕ) : ℝ) / ((B : ℝ) * (D : ℝ)))
        Filter.atTop (nhds ((1 : ℝ) / (d : ℝ))) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have h_zero : Filter.Tendsto (fun D : ℕ ↦ (1 : ℝ) / ((B : ℝ) * (D : ℝ)))
          Filter.atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_const_nhds.pos_mul_atTop hB_pos tendsto_natCast_atTop_atTop)
      refine squeeze_zero' (f := fun D : ℕ ↦
          ‖(((B * D) / d : ℕ) : ℝ) / ((B : ℝ) * (D : ℝ)) - (1 : ℝ) / (d : ℝ)‖)
        (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ h_zero
      refine Filter.eventually_atTop.mpr ⟨1, fun D hD ↦ ?_⟩
      have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (by omega : 0 < D)
      have hdm : (d : ℝ) * (((B * D) / d : ℕ) : ℝ) + (((B * D) % d : ℕ) : ℝ) =
          (B : ℝ) * (D : ℝ) := by
        have h := Nat.div_add_mod (B * D) d
        have hr : ((d * ((B * D) / d) + (B * D) % d : ℕ) : ℝ) = ((B * D : ℕ) : ℝ) := by
          exact_mod_cast h
        push_cast at hr
        linarith
      have hsub : (((B * D) / d : ℕ) : ℝ) / ((B : ℝ) * (D : ℝ)) - (1 : ℝ) / (d : ℝ) =
          -((((B * D) % d : ℕ) : ℝ) / ((d : ℝ) * ((B : ℝ) * (D : ℝ)))) := by
        field_simp [hd_pos.ne', hB_pos.ne', hD_pos.ne']
        linarith
      rw [hsub, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by positivity)]
      have hmod_le : (((B * D) % d : ℕ) : ℝ) ≤ (d : ℝ) := by
        exact_mod_cast (Nat.mod_lt (B * D) (by omega : 0 < d)).le
      calc (((B * D) % d : ℕ) : ℝ) / ((d : ℝ) * ((B : ℝ) * (D : ℝ)))
          ≤ (d : ℝ) / ((d : ℝ) * ((B : ℝ) * (D : ℝ))) := by gcongr
        _ = 1 / ((B : ℝ) * (D : ℝ)) := by field_simp [hd_pos.ne']
    have hmul := hpsi_q.mul hratio
    rw [one_mul] at hmul
    refine hmul.congr' ?_
    refine Filter.eventually_atTop.mpr ⟨1, fun D hD ↦ ?_⟩
    have hD_le_q : D ≤ (B * D) / d :=
      (Nat.le_div_iff_mul_le (by omega : 0 < d)).mpr
        (by rw [mul_comm]; exact Nat.mul_le_mul_right D hd.2)
    have hq_ne : (((B * D) / d : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : (B * D) / d ≠ 0)
    field_simp [hq_ne]
  have h_psiD_tend : Filter.Tendsto
      (fun D : ℕ ↦ Chebyshev.psi (D : ℝ) / (D : ℝ) - 1) Filter.atTop (nhds 0) := by
    have h1 := Chebyshev.tendsto_psi_div_atTop.comp tendsto_natCast_atTop_atTop
    simpa using h1.sub_const 1
  rw [Metric.tendsto_atTop] at h_Ioc_tend h_T1_tend h_psiD_tend
  obtain ⟨D1, hD1⟩ := h_Ioc_tend (ε / 6) (by linarith)
  obtain ⟨D2, hD2⟩ := h_T1_tend (ε / 6) (by linarith)
  obtain ⟨D3, hD3⟩ := h_psiD_tend (ε / 6) (by linarith)
  refine ⟨max 1 (max D1 (max D2 D3)), fun D hD ↦ ?_⟩
  have hD_ge1 : 1 ≤ D := le_trans (le_max_left _ _) hD
  have hD_geD1 : D1 ≤ D := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hD)
  have hD_geD2 : D2 ≤ D :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hD))
  have hD_geD3 : D3 ≤ D :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hD))
  have h1 := hD1 D hD_geD1
  have h2 := hD2 D hD_geD2
  have h3 := hD3 D hD_geD3
  simp only [Real.dist_eq, sub_zero] at h1 h2 h3
  have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (by omega : 0 < D)
  have hhyp := sum_log_Ioc_mul_asymmetric_hyperbola hB1 hD_ge1
  set Frac : ℝ :=
    (∑ k ∈ Finset.Icc 2 D,
      ArithmeticFunction.vonMangoldt k * ((((B * D) % k : ℕ) : ℝ) / (k : ℝ))) /
        ((B : ℝ) * (D : ℝ))
  have hFrac_nn : 0 ≤ Frac := by
    dsimp [Frac]
    refine div_nonneg (Finset.sum_nonneg fun k _ ↦ ?_) (by positivity)
    exact mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity)
  have hFrac_le : Frac ≤ 6 / (B : ℝ) := by
    have hsum_le :
        (∑ k ∈ Finset.Icc 2 D,
          ArithmeticFunction.vonMangoldt k * ((((B * D) % k : ℕ) : ℝ) / (k : ℝ))) ≤
          Chebyshev.psi (D : ℝ) := by
      rw [← psi_Ioc_two_eq D]
      refine Finset.sum_le_sum fun k hk ↦ ?_
      have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
      have hmod_le : (((B * D) % k : ℕ) : ℝ) / (k : ℝ) ≤ 1 := by
        rw [div_le_one hk_pos]
        exact_mod_cast (Nat.mod_lt (B * D) (by omega : 0 < k)).le
      calc ArithmeticFunction.vonMangoldt k * ((((B * D) % k : ℕ) : ℝ) / (k : ℝ))
          ≤ ArithmeticFunction.vonMangoldt k * 1 :=
            mul_le_mul_of_nonneg_left hmod_le ArithmeticFunction.vonMangoldt_nonneg
        _ = ArithmeticFunction.vonMangoldt k := mul_one _
    have hpsi_le : Chebyshev.psi (D : ℝ) ≤ 6 * (D : ℝ) := by
      have h := Chebyshev.psi_le_const_mul_self hD_pos.le
      have hlog4 : Real.log 4 ≤ 2 := by
        have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
        rw [h4, Real.log_pow]; norm_num
        linarith [Real.log_two_lt_d9]
      nlinarith
    calc Frac ≤ Chebyshev.psi (D : ℝ) / ((B : ℝ) * (D : ℝ)) := by
          dsimp [Frac]
          exact div_le_div_of_nonneg_right hsum_le (by positivity)
      _ ≤ (6 * (D : ℝ)) / ((B : ℝ) * (D : ℝ)) :=
          div_le_div_of_nonneg_right hpsi_le (by positivity)
      _ = 6 / (B : ℝ) := by field_simp [hD_pos.ne']
  have hsum_k_eq :
      (∑ k ∈ Finset.Icc 2 D,
          ArithmeticFunction.vonMangoldt k * (((B * D) / k - B : ℕ) : ℝ)) /
            ((B : ℝ) * (D : ℝ)) =
        (∑ k ∈ Finset.Icc 2 D, ArithmeticFunction.vonMangoldt k / (k : ℝ)) -
          Chebyshev.psi (D : ℝ) / (D : ℝ) - Frac := by
    have hterm : ∀ k ∈ Finset.Icc 2 D,
        ArithmeticFunction.vonMangoldt k * (((B * D) / k - B : ℕ) : ℝ) =
          (B : ℝ) * (D : ℝ) * (ArithmeticFunction.vonMangoldt k / (k : ℝ)) -
            (B : ℝ) * ArithmeticFunction.vonMangoldt k -
            ArithmeticFunction.vonMangoldt k * ((((B * D) % k : ℕ) : ℝ) / (k : ℝ)) := by
      intro k hk
      have hk_mem := Finset.mem_Icc.mp hk
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
      have hB_le_div : B ≤ (B * D) / k :=
        (Nat.le_div_iff_mul_le (by omega : 0 < k)).mpr (Nat.mul_le_mul_left B hk_mem.2)
      have hcast_sub : (((B * D) / k - B : ℕ) : ℝ) = (((B * D) / k : ℕ) : ℝ) - (B : ℝ) :=
        Nat.cast_sub hB_le_div
      have hdm : (k : ℝ) * (((B * D) / k : ℕ) : ℝ) + (((B * D) % k : ℕ) : ℝ) =
          (B : ℝ) * (D : ℝ) := by
        have h := Nat.div_add_mod (B * D) k
        have hr : ((k * ((B * D) / k) + (B * D) % k : ℕ) : ℝ) = ((B * D : ℕ) : ℝ) := by
          exact_mod_cast h
        push_cast at hr
        linarith
      have hdiv_eq : (((B * D) / k : ℕ) : ℝ) =
          ((B : ℝ) * (D : ℝ) - (((B * D) % k : ℕ) : ℝ)) / (k : ℝ) :=
        eq_div_of_mul_eq hk_pos.ne' (by linarith)
      rw [hcast_sub, hdiv_eq]
      ring
    have hsum :
        (∑ k ∈ Finset.Icc 2 D,
          ArithmeticFunction.vonMangoldt k * (((B * D) / k - B : ℕ) : ℝ)) =
          (B : ℝ) * (D : ℝ) *
              (∑ k ∈ Finset.Icc 2 D, ArithmeticFunction.vonMangoldt k / (k : ℝ)) -
            (B : ℝ) * Chebyshev.psi (D : ℝ) -
            (∑ k ∈ Finset.Icc 2 D,
              ArithmeticFunction.vonMangoldt k * ((((B * D) % k : ℕ) : ℝ) / (k : ℝ))) := by
      rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum, psi_Ioc_two_eq D]
    rw [hsum]
    dsimp [Frac]
    field_simp [hB_pos.ne', hD_pos.ne']
  have hid_div :
      (∑ m ∈ Finset.Ioc 1 (B * D), Real.log (m : ℝ)) / ((B : ℝ) * (D : ℝ)) =
        (∑ d ∈ Finset.Icc 1 B, Chebyshev.psi (((B * D) / d : ℕ) : ℝ)) / ((B : ℝ) * (D : ℝ)) +
          ((∑ k ∈ Finset.Icc 2 D, ArithmeticFunction.vonMangoldt k / (k : ℝ)) -
            Chebyshev.psi (D : ℝ) / (D : ℝ) - Frac) := by
    rw [hhyp, add_div, hsum_k_eq]
  have hmain_id :
      ((∑ k ∈ Finset.Icc 2 D, ArithmeticFunction.vonMangoldt k / (k : ℝ)) - Real.log (D : ℝ)) -
          (-Real.eulerMascheroniConstant) =
        ((∑ m ∈ Finset.Ioc 1 (B * D), Real.log (m : ℝ)) / ((B : ℝ) * (D : ℝ)) -
            (Real.log (B : ℝ) + Real.log (D : ℝ) - 1)) -
          ((∑ d ∈ Finset.Icc 1 B, Chebyshev.psi (((B * D) / d : ℕ) : ℝ)) / ((B : ℝ) * (D : ℝ)) -
            L_B) -
          (L_B - Real.log (B : ℝ) - Real.eulerMascheroniConstant) +
          (Chebyshev.psi (D : ℝ) / (D : ℝ) - 1) + Frac := by
    linarith
  rw [Real.dist_eq, hmain_id]
  have h1' := abs_lt.mp h1
  have h2' := abs_lt.mp h2
  have h3' := abs_lt.mp h3
  have hL_B' := abs_le.mp hL_B
  have hadd_inv : 1 / (B : ℝ) + 6 / (B : ℝ) = 7 / (B : ℝ) := by ring
  have h1_le_7 : 1 / (B : ℝ) ≤ 7 / (B : ℝ) := by gcongr; norm_num
  rw [abs_lt]
  constructor <;> linarith

private lemma psi_sub_psi_le_three_log_sq_of_not_andricaAt' {n : ℕ} (hnot : ¬ AndricaAt n) :
    Chebyshev.psi (counterexampleUpper n : ℝ) - Chebyshev.psi (nthPrime n : ℝ) ≤
      3 * (Real.log (counterexampleUpper n : ℝ)) ^ 2 := by
  set p := nthPrime n
  set U := counterexampleUpper n
  set H := andricaSpan n
  have hp2 : 2 ≤ p := two_le_nthPrime n
  have hU_eq : U = p + H := by
    dsimp [U, p, H]
    rw [counterexampleUpper_eq]
    unfold andricaSpan
    omega
  have hH_pos : 1 ≤ H := by
    unfold H andricaSpan
    omega
  have hp_le_U1 : p ≤ U - 1 := by omega
  have hU1_le_U : U - 1 ≤ U := Nat.sub_le U 1
  have hU_ge3 : 3 ≤ U := by omega
  have hno_primes_U : Chebyshev.theta (U : ℝ) = Chebyshev.theta (p : ℝ) := by
    have hnot_lt : ¬ Chebyshev.theta (p : ℝ) <
        Chebyshev.theta ((Real.sqrt (p : ℝ) + 1) ^ 2) :=
      fun hlt ↦ hnot ((andricaAt_iff_theta_lt_sq n).mpr hlt)
    have hfloor : Chebyshev.theta ((Real.sqrt (p : ℝ) + 1) ^ 2) = Chebyshev.theta (U : ℝ) := by
      rw [Chebyshev.theta_eq_theta_coe_floor]
      rfl
    have hle1 : Chebyshev.theta (U : ℝ) ≤ Chebyshev.theta (p : ℝ) := by
      rw [← hfloor]
      exact not_lt.mp hnot_lt
    have hle2 : Chebyshev.theta (p : ℝ) ≤ Chebyshev.theta (U : ℝ) :=
      Chebyshev.theta_mono (by exact_mod_cast (by omega : p ≤ U))
    linarith
  have hno_primes_U1 : Chebyshev.theta ((U - 1 : ℕ) : ℝ) = Chebyshev.theta (p : ℝ) := by
    have hle1 : Chebyshev.theta ((U - 1 : ℕ) : ℝ) ≤ Chebyshev.theta (U : ℝ) :=
      Chebyshev.theta_mono (by exact_mod_cast hU1_le_U)
    have hle2 : Chebyshev.theta (p : ℝ) ≤ Chebyshev.theta ((U - 1 : ℕ) : ℝ) :=
      Chebyshev.theta_mono (by exact_mod_cast hp_le_U1)
    linarith
  have hgap : ((U - 1 : ℕ) : ℝ) - (p : ℝ) ≤ 2 * Real.sqrt (p : ℝ) := by
    have hU1_sub : ((U - 1 : ℕ) : ℝ) - (p : ℝ) = (⌊2 * Real.sqrt (p : ℝ)⌋₊ : ℝ) := by
      have hnat : U - 1 = p + ⌊2 * Real.sqrt (p : ℝ)⌋₊ := by
        have hH_def : H = 1 + ⌊2 * Real.sqrt (p : ℝ)⌋₊ := rfl
        omega
      have hreal : ((U - 1 : ℕ) : ℝ) = (p : ℝ) + (⌊2 * Real.sqrt (p : ℝ)⌋₊ : ℝ) := by
        exact_mod_cast hnat
      linarith
    rw [hU1_sub]
    exact Nat.floor_le (by positivity)
  have hpsi_U1 :
      Chebyshev.psi ((U - 1 : ℕ) : ℝ) - Chebyshev.psi (p : ℝ) ≤
        2 * (Real.log ((U - 1 : ℕ) : ℝ)) ^ 2 :=
    (psi_sub_psi_le_two_log_sq_of_primeFree
      (by exact_mod_cast hp2) (by exact_mod_cast hp_le_U1) hgap hno_primes_U1).2
  have hlog_U1_le : Real.log ((U - 1 : ℕ) : ℝ) ≤ Real.log (U : ℝ) := by
    have hU1_pos : (0 : ℝ) < ((U - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < U - 1)
    exact Real.log_le_log hU1_pos (by exact_mod_cast hU1_le_U)
  have hlog_U1_nn : 0 ≤ Real.log ((U - 1 : ℕ) : ℝ) := by
    have hU1_ge1 : (1 : ℝ) ≤ ((U - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ U - 1)
    exact Real.log_nonneg hU1_ge1
  have hlog_sq_mono : (Real.log ((U - 1 : ℕ) : ℝ)) ^ 2 ≤ (Real.log (U : ℝ)) ^ 2 := by
    gcongr
  have hpsi_step :
      Chebyshev.psi (U : ℝ) - Chebyshev.psi ((U - 1 : ℕ) : ℝ) =
        ArithmeticFunction.vonMangoldt U := by
    rw [Chebyshev.psi, Chebyshev.psi, Nat.floor_natCast, Nat.floor_natCast]
    have hsub : Finset.Ioc 0 (U - 1) ⊆ Finset.Ioc 0 U := Finset.Ioc_subset_Ioc_right hU1_le_U
    have hsdiff : Finset.Ioc 0 U \ Finset.Ioc 0 (U - 1) = {U} := by
      ext k
      simp only [Finset.mem_sdiff, Finset.mem_Ioc, Finset.mem_singleton]
      omega
    have hsum := Finset.sum_sdiff hsub (f := fun k ↦ ArithmeticFunction.vonMangoldt k)
    rw [hsdiff, Finset.sum_singleton] at hsum
    linarith
  have hΛ_le : ArithmeticFunction.vonMangoldt U ≤ Real.log (U : ℝ) :=
    ArithmeticFunction.vonMangoldt_le_log
  have h1_le_logU : 1 ≤ Real.log (U : ℝ) := by
    have he_le_3 : Real.exp 1 ≤ (3 : ℝ) := by
      linarith [Real.exp_one_lt_d9]
    have he_le_U : Real.exp 1 ≤ (U : ℝ) := le_trans he_le_3 (by exact_mod_cast hU_ge3)
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (U : ℝ) := Real.log_le_log (Real.exp_pos 1) he_le_U
  have hlogU_le_sq : Real.log (U : ℝ) ≤ (Real.log (U : ℝ)) ^ 2 := by
    nlinarith
  linarith

/-- **T91.3 (100%-GRH-Free Endgame Gateway 3P — Unconditional `(9 / 10) * H` Centered Cofactor Gateway)**:
Eliminates `RiemannHypothesis` from `exists_sharp_centered_cofactor_gateway_of_rh` (`T85.2`): unconditionally,
there exists `N₀ : ℕ` such that for all `n ≥ N₀`, if `andricaVonMangoldtFracSum n ≥ -(1 / 20) * H` and the
centered cofactor sum is at most `(9 / 10) * H`, then `AndricaAt n` holds! -/
theorem exists_unconditional_sharp_centered_cofactor_gateway :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      -(1 / 20 : ℝ) * (andricaSpan n : ℝ) ≤ andricaVonMangoldtFracSum n →
      (∑ d ∈ Finset.Icc 2 (Nat.sqrt (counterexampleUpper n)),
        ((Chebyshev.psi ((counterexampleUpper n / d : ℕ) : ℝ) -
            Chebyshev.psi ((max (Nat.sqrt (counterexampleUpper n)) (nthPrime n / d) : ℕ) : ℝ)) -
          (andricaSpan n : ℝ) / (d : ℝ))) ≤
        (9 / 10 : ℝ) * (andricaSpan n : ℝ) →
      AndricaAt n := by
  have hmert_tend :=
    Metric.tendsto_atTop.mp tendsto_sum_vonMangoldt_div_sub_log_neg_eulerMascheroni
      (1 / 200 : ℝ) (by norm_num)
  obtain ⟨D₁, hD₁⟩ := hmert_tend
  set D₀ : ℕ := max D₁ 200
  have hMert_uncond : ∀ D : ℕ, D₀ ≤ D →
      (∑ k ∈ Finset.Icc 2 D, ArithmeticFunction.vonMangoldt k / (k : ℝ)) +
          (∑ d ∈ Finset.Icc 2 D, (1 : ℝ) / (d : ℝ)) ≤
        2 * Real.log (D : ℝ) - 1 + 1 / 100 := by
    intro D hD
    have hD_ge_D1 : D₁ ≤ D := le_trans (le_max_left _ _) hD
    have hD_ge_200 : 200 ≤ D := le_trans (le_max_right _ _) hD
    have hD_ge1 : 1 ≤ D := by omega
    have h1 := hD₁ D hD_ge_D1
    rw [Real.dist_eq] at h1
    have h1' := (abs_lt.mp h1).2
    have h2 := abs_sum_Icc_inv_sub_log_sub_eulerMascheroni_le hD_ge1
    have h2' := (abs_le.mp h2).2
    have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (by omega : 0 < D)
    have h200_le : (200 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD_ge_200
    have hinv_le : 1 / (D : ℝ) ≤ 1 / 200 := by
      rw [one_div_le_one_div hD_pos (by norm_num)]
      exact h200_le
    have hIcc_split : Finset.Icc 1 D = insert 1 (Finset.Icc 2 D) := by
      ext d
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot : (1 : ℕ) ∉ Finset.Icc 2 D := by simp
    have hharm : (∑ d ∈ Finset.Icc 1 D, (1 : ℝ) / (d : ℝ)) =
        1 + ∑ d ∈ Finset.Icc 2 D, (1 : ℝ) / (d : ℝ) := by
      rw [hIcc_split, Finset.sum_insert hnot]
      norm_num
    linarith
  have hp_atTop : Filter.Tendsto (fun n : ℕ ↦ (nthPrime n : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop.comp
      (Nat.nth_strictMono Nat.infinite_setOfPred_prime).tendsto_atTop
  set P₀ : ℝ := max 100000 (max ((38400 : ℝ) ^ 4) ((2 * (D₀ : ℝ)) ^ 2))
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (hp_atTop.eventually_ge_atTop P₀)
  refine ⟨N₀, fun n hn hfrac hcentered ↦ ?_⟩
  by_contra hnot
  set p := nthPrime n
  set U := counterexampleUpper n
  set H := andricaSpan n
  set D := Nat.sqrt U
  have hp_ge_P₀ : P₀ ≤ (p : ℝ) := hN₀ n hn
  have hp_ge_100k : (100000 : ℝ) ≤ (p : ℝ) := (le_max_left _ _).trans hp_ge_P₀
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have hsqrt_p_pos : 0 < Real.sqrt (p : ℝ) := Real.sqrt_pos.mpr hp_pos
  have hsqrt_p_ge316 : 316 ≤ Real.sqrt (p : ℝ) := by
    have : (316 : ℝ) ^ 2 ≤ (p : ℝ) := by linarith
    simpa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 316)] using Real.sqrt_le_sqrt this
  have hU_eq : U = p + H := by
    dsimp [U, p, H]
    rw [counterexampleUpper_eq]
    unfold andricaSpan
    omega
  have hH_bounds : 2 * Real.sqrt (p : ℝ) < (H : ℝ) ∧ (H : ℝ) ≤ 2 * Real.sqrt (p : ℝ) + 1 := by
    have hH_def : H = 1 + ⌊2 * Real.sqrt (p : ℝ)⌋₊ := rfl
    rw [hH_def]
    push_cast
    exact ⟨by linarith [Nat.lt_floor_add_one (2 * Real.sqrt (p : ℝ))],
      by linarith [Nat.floor_le (by positivity : 0 ≤ 2 * Real.sqrt (p : ℝ))]⟩
  have hH_pos : (0 : ℝ) < (H : ℝ) := by linarith
  have hU_le_sq : (U : ℝ) ≤ (Real.sqrt (p : ℝ) + 1) ^ 2 := by
    have hU_le_nat : U ≤ ⌊(Real.sqrt (p : ℝ) + 1) ^ 2⌋₊ := le_rfl
    exact (Nat.le_floor_iff (by positivity)).mp hU_le_nat
  have hU_le_2p : (U : ℝ) ≤ 2 * (p : ℝ) := by
    have hsq : (Real.sqrt (p : ℝ) + 1) ^ 2 = (p : ℝ) + 2 * Real.sqrt (p : ℝ) + 1 := by
      rw [add_sq, Real.sq_sqrt hp_pos.le]
      ring
    nlinarith
  have hp_le_U : (p : ℝ) ≤ (U : ℝ) := by
    have : p ≤ U := by rw [hU_eq]; omega
    exact_mod_cast this
  have hU_pos : (0 : ℝ) < (U : ℝ) := by linarith
  have hD_ge_half_sqrt_p : Real.sqrt (p : ℝ) / 2 ≤ (D : ℝ) := by
    have h1 : p ≤ U := by rw [hU_eq]; omega
    have h2 : U < (D + 1) ^ 2 := Nat.lt_succ_sqrt' U
    have h3 : (p : ℝ) < ((D : ℝ) + 1) ^ 2 := by exact_mod_cast (lt_of_le_of_lt h1 h2)
    have h4 : Real.sqrt (p : ℝ) < (D : ℝ) + 1 := (Real.sqrt_lt' (by positivity)).mpr h3
    linarith
  have hD_ge_D₀ : D₀ ≤ D := by
    have hp_ge_2D₀ : (2 * (D₀ : ℝ)) ^ 2 ≤ (p : ℝ) :=
      le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hp_ge_P₀)
    have hsqrt_ge : 2 * (D₀ : ℝ) ≤ Real.sqrt (p : ℝ) := by
      simpa [Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 2 * (D₀ : ℝ))] using Real.sqrt_le_sqrt hp_ge_2D₀
    have hD_real : (D₀ : ℝ) ≤ (D : ℝ) := by linarith
    exact_mod_cast hD_real
  have hD_pos : (0 : ℝ) < (D : ℝ) := by
    have : 200 ≤ D := le_trans (le_max_right _ _) hD_ge_D₀
    exact_mod_cast (by omega : 0 < D)
  have h2logD_le_logU : 2 * Real.log (D : ℝ) ≤ Real.log (U : ℝ) := by
    have hD2 : (D : ℝ) ^ 2 ≤ (U : ℝ) := by exact_mod_cast Nat.sqrt_le' U
    have h1 : Real.log ((D : ℝ) ^ 2) ≤ Real.log (U : ℝ) := Real.log_le_log (sq_pos_of_pos hD_pos) hD2
    rwa [Real.log_pow, Nat.cast_ofNat] at h1
  have hlogU_le : Real.log (U : ℝ) ≤ Real.log (p : ℝ) + 2 / Real.sqrt (p : ℝ) := by
    have h1 : Real.log (U : ℝ) ≤ Real.log ((Real.sqrt (p : ℝ) + 1) ^ 2) :=
      Real.log_le_log hU_pos hU_le_sq
    have h2 : Real.log ((Real.sqrt (p : ℝ) + 1) ^ 2) = 2 * Real.log (Real.sqrt (p : ℝ) + 1) := by
      rw [Real.log_pow]; norm_num
    have h3 : Real.sqrt (p : ℝ) + 1 = Real.sqrt (p : ℝ) * (1 + 1 / Real.sqrt (p : ℝ)) := by
      field_simp [hsqrt_p_pos.ne']
    have h4 : Real.log (Real.sqrt (p : ℝ) + 1) =
        Real.log (Real.sqrt (p : ℝ)) + Real.log (1 + 1 / Real.sqrt (p : ℝ)) := by
      rw [h3, Real.log_mul hsqrt_p_pos.ne' (by positivity)]
    have h5 : Real.log (1 + 1 / Real.sqrt (p : ℝ)) ≤ 1 / Real.sqrt (p : ℝ) := by
      have hl := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + 1 / Real.sqrt (p : ℝ))
      linarith
    have h6 : 2 * Real.log (Real.sqrt (p : ℝ)) = Real.log (p : ℝ) := by
      rw [Real.log_sqrt hp_pos.le]; ring
    have h2div : 2 * (1 / Real.sqrt (p : ℝ)) = 2 / Real.sqrt (p : ℝ) := by ring
    linarith only [h1, h2, h4, h5, h6, h2div]
  have hH_log_diff : (H : ℝ) * (2 * Real.log (D : ℝ) - Real.log (p : ℝ)) ≤ 5 := by
    have hdiff : 2 * Real.log (D : ℝ) - Real.log (p : ℝ) ≤ 2 / Real.sqrt (p : ℝ) := by linarith
    calc (H : ℝ) * (2 * Real.log (D : ℝ) - Real.log (p : ℝ))
        ≤ (H : ℝ) * (2 / Real.sqrt (p : ℝ)) := mul_le_mul_of_nonneg_left hdiff hH_pos.le
      _ ≤ (2 * Real.sqrt (p : ℝ) + 1) * (2 / Real.sqrt (p : ℝ)) :=
          mul_le_mul_of_nonneg_right hH_bounds.2 (by positivity)
      _ = 4 + 2 / Real.sqrt (p : ℝ) := by field_simp [hsqrt_p_pos.ne']; ring
      _ ≤ 5 := by
          have : 2 / Real.sqrt (p : ℝ) ≤ 1 := by
            rw [div_le_one hsqrt_p_pos]; linarith
          linarith
  have hlog_sq_le_64_rpow : ∀ y : ℝ, 1 ≤ y → (Real.log y) ^ 2 ≤ 64 * y ^ (1 / 4 : ℝ) := by
    intro y hy1
    have hy_pos : 0 < y := by linarith
    have hy8_pos : 0 < y ^ (1 / 8 : ℝ) := Real.rpow_pos_of_pos hy_pos _
    have h1 : Real.log y = 8 * Real.log (y ^ (1 / 8 : ℝ)) := by
      rw [Real.log_rpow hy_pos]; ring
    have h2 : Real.log (y ^ (1 / 8 : ℝ)) ≤ y ^ (1 / 8 : ℝ) - 1 :=
      Real.log_le_sub_one_of_pos hy8_pos
    have h3 : Real.log y ≤ 8 * y ^ (1 / 8 : ℝ) := by linarith
    have hlog_nn : 0 ≤ Real.log y := Real.log_nonneg hy1
    calc (Real.log y) ^ 2 ≤ (8 * y ^ (1 / 8 : ℝ)) ^ 2 := by gcongr
      _ = 64 * (y ^ (1 / 8 : ℝ)) ^ 2 := by ring
      _ = 64 * y ^ (1 / 4 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hy_pos.le]
          norm_num
  have hp14_ge : (38400 : ℝ) ≤ (p : ℝ) ^ (1 / 4 : ℝ) := by
    have h1 : (38400 : ℝ) ^ 4 ≤ (p : ℝ) :=
      ((le_max_left _ _).trans (le_max_right _ _)).trans hp_ge_P₀
    have h2 : ((38400 : ℝ) ^ 4) ^ (1 / 4 : ℝ) ≤ (p : ℝ) ^ (1 / 4 : ℝ) :=
      Real.rpow_le_rpow (by positivity) h1 (by norm_num)
    have h3 : ((38400 : ℝ) ^ 4) ^ (1 / 4 : ℝ) = 38400 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    linarith
  have hp14_pos : 0 < (p : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hp_pos _
  have hpiece1 : 3 * (Real.log (U : ℝ)) ^ 2 ≤ (1 / 100 : ℝ) * (H : ℝ) := by
    have h2_14 : (2 : ℝ) ^ (1 / 4 : ℝ) ≤ 2 := by
      have hpow : ((2 : ℝ) ^ (1 / 4 : ℝ)) ^ 4 ≤ 2 ^ 4 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        norm_num
      exact (pow_le_pow_iff_left₀ (by positivity) (by norm_num) (by norm_num : 4 ≠ 0)).mp hpow
    have hU_14 : (U : ℝ) ^ (1 / 4 : ℝ) ≤ 2 * (p : ℝ) ^ (1 / 4 : ℝ) := by
      calc (U : ℝ) ^ (1 / 4 : ℝ) ≤ (2 * (p : ℝ)) ^ (1 / 4 : ℝ) :=
            Real.rpow_le_rpow hU_pos.le hU_le_2p (by norm_num)
        _ = (2 : ℝ) ^ (1 / 4 : ℝ) * (p : ℝ) ^ (1 / 4 : ℝ) := Real.mul_rpow (by norm_num) hp_pos.le
        _ ≤ 2 * (p : ℝ) ^ (1 / 4 : ℝ) := mul_le_mul_of_nonneg_right h2_14 hp14_pos.le
    have hlogU_sq := hlog_sq_le_64_rpow (U : ℝ) (by linarith)
    have hp12_eq : (p : ℝ) ^ (1 / 4 : ℝ) * (p : ℝ) ^ (1 / 4 : ℝ) = Real.sqrt (p : ℝ) := by
      rw [← Real.rpow_add hp_pos, show (1 / 4 : ℝ) + (1 / 4 : ℝ) = 1 / 2 by norm_num,
        ← Real.sqrt_eq_rpow]
    calc 3 * (Real.log (U : ℝ)) ^ 2 ≤ 3 * (64 * (U : ℝ) ^ (1 / 4 : ℝ)) := by gcongr
      _ ≤ 3 * (64 * (2 * (p : ℝ) ^ (1 / 4 : ℝ))) := by gcongr
      _ = 384 * (p : ℝ) ^ (1 / 4 : ℝ) := by ring
      _ ≤ (1 / 100 : ℝ) * (p : ℝ) ^ (1 / 4 : ℝ) * (p : ℝ) ^ (1 / 4 : ℝ) := by
          have : 384 ≤ (1 / 100 : ℝ) * (p : ℝ) ^ (1 / 4 : ℝ) := by linarith
          calc 384 * (p : ℝ) ^ (1 / 4 : ℝ) ≤ ((1 / 100 : ℝ) * (p : ℝ) ^ (1 / 4 : ℝ)) * (p : ℝ) ^ (1 / 4 : ℝ) :=
                mul_le_mul_of_nonneg_right this hp14_pos.le
            _ = _ := by ring
      _ = (1 / 100 : ℝ) * Real.sqrt (p : ℝ) := by rw [mul_assoc, hp12_eq]
      _ ≤ (1 / 100 : ℝ) * (H : ℝ) := by linarith [hH_bounds.1]
  have hpiece4 : (5 : ℝ) ≤ (1 / 100 : ℝ) * (H : ℝ) := by linarith [hH_bounds.1]
  have hMert_upper := hMert_uncond D hD_ge_D₀
  have hcof_split :
      (∑ d ∈ Finset.Icc 2 D,
          (Chebyshev.psi ((U / d : ℕ) : ℝ) -
            Chebyshev.psi ((max D (p / d) : ℕ) : ℝ))) =
        (∑ d ∈ Finset.Icc 2 D,
          ((Chebyshev.psi ((U / d : ℕ) : ℝ) -
              Chebyshev.psi ((max D (p / d) : ℕ) : ℝ)) -
            (H : ℝ) / (d : ℝ))) +
          (H : ℝ) * (∑ d ∈ Finset.Icc 2 D, (1 : ℝ) / (d : ℝ)) := by
    have hid :
        ∑ d ∈ Finset.Icc 2 D,
            ((Chebyshev.psi ((U / d : ℕ) : ℝ) -
                Chebyshev.psi ((max D (p / d) : ℕ) : ℝ)) -
              (H : ℝ) / (d : ℝ)) =
          (∑ d ∈ Finset.Icc 2 D,
              (Chebyshev.psi ((U / d : ℕ) : ℝ) -
                Chebyshev.psi ((max D (p / d) : ℕ) : ℝ))) -
            (H : ℝ) * (∑ d ∈ Finset.Icc 2 D, (1 : ℝ) / (d : ℝ)) := by
      rw [Finset.sum_sub_distrib, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun d _ ↦ by ring
    linarith
  have hcard : (counterexampleInterval n).card = H := by
    rw [card_counterexampleInterval]
    unfold H andricaSpan
    omega
  have hH_nat_pos : 0 < H := by
    unfold H andricaSpan
    omega
  have hne : (counterexampleInterval n).Nonempty := Finset.card_pos.mp (hcard ▸ hH_nat_pos)
  have hsum_gt : (H : ℝ) * Real.log (p : ℝ) <
      ∑ m ∈ counterexampleInterval n, Real.log (m : ℝ) := by
    have hconst : (H : ℝ) * Real.log (p : ℝ) =
        ∑ _m ∈ counterexampleInterval n, Real.log (p : ℝ) := by
      rw [Finset.sum_const, nsmul_eq_mul, hcard]
    rw [hconst]
    refine Finset.sum_lt_sum_of_nonempty hne fun m hm ↦ ?_
    rw [counterexampleInterval, Finset.mem_Ioc] at hm
    exact Real.log_lt_log hp_pos (by exact_mod_cast hm.1)
  have hpsi_jump : Chebyshev.psi (U : ℝ) - Chebyshev.psi (p : ℝ) ≤ 3 * (Real.log (U : ℝ)) ^ 2 :=
    psi_sub_psi_le_three_log_sq_of_not_andricaAt' hnot
  have hid := counterexample_dirichlet_hyperbola_exact_frac_psi n
  dsimp only at hid
  have hcomb_mert :
      (H : ℝ) * (∑ k ∈ Finset.Icc 2 D, ArithmeticFunction.vonMangoldt k / (k : ℝ)) +
          (H : ℝ) * (∑ d ∈ Finset.Icc 2 D, (1 : ℝ) / (d : ℝ)) ≤
        (H : ℝ) * (2 * Real.log (D : ℝ)) - (H : ℝ) +
          (1 / 100 : ℝ) * (H : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hMert_upper hH_pos.le
    linarith
  have hcomb_log : (H : ℝ) * (2 * Real.log (D : ℝ)) ≤ (H : ℝ) * Real.log (p : ℝ) + 5 := by
    linarith [hH_log_diff]
  linarith [hsum_gt, hid, hpsi_jump, hcof_split, hcentered, hcomb_mert, hcomb_log,
    hfrac, hpiece1, hpiece4]

end Andrica
