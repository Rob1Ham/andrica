import Andrica.Defs
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Task `T97` — Exact Finite Vaughan Convolution Identity & Elementary `gcd`-`lcm` Bilinear `L^2` Bounds

Isolated Neon proof task (`Andrica/Tasks/T97_VaughanIdentityAndL2.lean`).
Verified with `0` violations across `21,000` `(V, k)` pairs in `research/scratch/wave22_vaughan_and_endgame_gate0.py`.

Establishes:
1. `vaughanTypeICoeff`, `vaughanTypeIICoeff`: Truncated Dirichlet convolution weights for Vaughan's identity.
2. `vaughan_vonMangoldt_eq`: Exact finite Vaughan decomposition of `ArithmeticFunction.vonMangoldt k` for `1 ≤ V < k`.
3. `abs_vaughanTypeICoeff_le`: Pointwise bound `|vaughanTypeICoeff V m| ≤ Real.log (m : ℝ)` for all `V, m : ℕ`.
4. `sum_sq_vaughanTypeIICoeff_Ico_le`: Elementary `gcd`-`lcm` `L^2` bound
   `∑ m ∈ Ico M (2 * M), (vaughanTypeIICoeff V m)^2 ≤ 4 * M * (1 + log V)^3 + V^2` for `1 ≤ V`, `1 ≤ M`.

Proof Guide (`Mathlib v4.36` exact names scouted by `Scout W22-A`):
1. **`vaughan_vonMangoldt_eq`**:
   Work in the commutative ring `ArithmeticFunction ℝ`!
   - Define `μV : ArithmeticFunction ℝ := ⟨fun n ↦ if 1 ≤ n ∧ n ≤ V then (ArithmeticFunction.moebius n : ℝ) else 0, by simp⟩`
     and `ΛV : ArithmeticFunction ℝ := ⟨fun n ↦ if 1 ≤ n ∧ n ≤ V then ArithmeticFunction.vonMangoldt n else 0, by simp⟩`.
   - In `ArithmeticFunction ℝ`, `ring` proves:
     `((↑ArithmeticFunction.moebius - μV) * ↑ArithmeticFunction.zeta) * (ArithmeticFunction.vonMangoldt - ΛV) =
       ↑ArithmeticFunction.moebius * (↑ArithmeticFunction.zeta * ArithmeticFunction.vonMangoldt) -
       (↑ArithmeticFunction.moebius * ↑ArithmeticFunction.zeta) * ΛV -
       μV * (↑ArithmeticFunction.zeta * ArithmeticFunction.vonMangoldt) +
       (μV * ΛV) * ↑ArithmeticFunction.zeta`!
   - Simplify the right-hand side at `k` (`1 ≤ V < k`):
     * `↑ArithmeticFunction.zeta * ArithmeticFunction.vonMangoldt = ArithmeticFunction.log`
       (check `ArithmeticFunction.vonMangoldt_mul_zeta` + `mul_comm` in `ArithmeticFunction ℝ`!)
     * `↑ArithmeticFunction.moebius * ArithmeticFunction.log = ArithmeticFunction.vonMangoldt`
       (`ArithmeticFunction.moebius_mul_log_eq_vonMangoldt`)
     * `↑ArithmeticFunction.moebius * ↑ArithmeticFunction.zeta = 1` (`ArithmeticFunction.coe_moebius_mul_coe_zeta`),
       and `(1 * ΛV) k = ΛV k = 0` since `V < k`!
     * `(μV * ArithmeticFunction.log) k` expands via `ArithmeticFunction.mul_apply` + `ArithmeticFunction.log_apply`
       to `∑ ab ∈ k.divisorsAntidiagonal.filter (fun ab ↦ ab.1 ≤ V), (ArithmeticFunction.moebius ab.1 : ℝ) * Real.log (ab.2 : ℝ)`
       (since `ab ∈ k.divisorsAntidiagonal → 1 ≤ ab.1`).
     * `((μV * ΛV) * ↑ArithmeticFunction.zeta) k`: note `(f * ↑zeta) k = ∑ d ∈ k.divisors, f d` (`ArithmeticFunction.coe_mul_zeta_apply`)
       or via `mul_apply` `∑ mb ∈ k.divisorsAntidiagonal, (μV * ΛV) mb.1`. Notice `(μV * ΛV) m = vaughanTypeICoeff V m`,
       which vanishes when `V ^ 2 < m` (`if ac.1 * ac.2 = m > V^2, ¬(ac.1 ≤ V ∧ ac.2 ≤ V)` by `nlinarith`)!
   - Simplify the left-hand side at `k`:
     * Let `A := (↑ArithmeticFunction.moebius - μV) * ↑ArithmeticFunction.zeta = 1 - μV * ↑ArithmeticFunction.zeta`.
       For `m = 0`: `A 0 = 0`. For `1 ≤ m ≤ V`: every `a ∈ m.divisors` satisfies `a ≤ m ≤ V`, so `(μV * ↑zeta) m = (↑moebius * ↑zeta) m = (1 : ArithmeticFunction ℝ) m`, hence `A m = 0`!
       For `V < m`: `(1 : ArithmeticFunction ℝ) m = 0` (`since m > V ≥ 1 → m ≠ 1`), so `A m = -vaughanTypeIICoeff V m`!
     * And `(vonMangoldt - ΛV) r` is `0` for `r ≤ V` and `vonMangoldt r` for `V < r`!
     * Thus `(A * (vonMangoldt - ΛV)) k = -∑ mr ∈ k.divisorsAntidiagonal.filter (fun mr ↦ V < mr.1 ∧ V < mr.2), vaughanTypeIICoeff V mr.1 * vonMangoldt mr.2`!
     * Rearrange by `linarith`!
2. **`abs_vaughanTypeICoeff_le`**:
   - Handle `m = 0` (`simp`). For `1 ≤ m`, bound `|vaughanTypeICoeff V m| ≤ ∑ ac ∈ m.divisorsAntidiagonal, ArithmeticFunction.vonMangoldt ac.2`
     (using `|(ArithmeticFunction.moebius a : ℝ)| ≤ 1` — note `Int.cast_abs` + `ArithmeticFunction.moebius_apply_of_squarefree` / `split_ifs` on `Squarefree a`, and `ArithmeticFunction.vonMangoldt_nonneg`),
     then rewrite `∑ ac ∈ m.divisorsAntidiagonal, vonMangoldt ac.2 = ∑ c ∈ m.divisors, vonMangoldt c = Real.log (m : ℝ)`
     via `Nat.sum_divisorsAntidiagonal'` / swap `Nat.map_swap_divisorsAntidiagonal` + `ArithmeticFunction.vonMangoldt_sum`!
3. **`sum_sq_vaughanTypeIICoeff_Ico_le`**:
   - Bound `(vaughanTypeIICoeff V m)^2 ≤ (∑ a ∈ Finset.Icc 1 V, if a ∣ m then (1 : ℝ) else 0)^2`.
   - Expand square over `(a₁, a₂) ∈ Icc 1 V ×ˢ Icc 1 V` and swap `∑ m ∈ Ico M (2 * M)` inside:
     `if a₁ ∣ m ∧ a₂ ∣ m` ↔ `Nat.lcm a₁ a₂ ∣ m` (`Nat.lcm_dvd_iff`).
   - Show for any `L ≥ 1` and `M ≥ 1`, `((Finset.Ico M (2 * M)).filter (fun m ↦ L ∣ m)).card ≤ M / L + 1`
     (inject `m ↦ m / L` into `Finset.Icc (M / L) ((2 * M) / L)`, which has card `(2 * M) / L + 1 - M / L ≤ M / L + 2`? Careful:
     if `m ∈ Ico M (2 * M)` and `L ∣ m`, write `m = L * q`: then `M ≤ L * q < 2 * M`. If `M / L = 0` (`M < L`), how many `q ≥ 1` satisfy `L * q < 2 * M < 2 * L`? Only `q = 1`, so `card ≤ 1 = M / L + 1`! In general, `q ∈ Finset.Ioc ((M - 1) / L) ((2 * M - 1) / L)`, whose card is `(2 * M - 1) / L - (M - 1) / L ≤ M / L + 1` via `Nat.div_add_mod` + `omega`!).
   - Bound `((M / L : ℕ) : ℝ) + 1 ≤ (M : ℝ) / (L : ℝ) + 1`. Summing `1` over `(a₁, a₂) ∈ Icc 1 V ×ˢ Icc 1 V` gives `(V : ℝ)^2`.
   - For `∑ a₁ ∈ Icc 1 V, ∑ a₂ ∈ Icc 1 V, 1 / (Nat.lcm a₁ a₂ : ℝ)`:
     using `Nat.gcd_mul_lcm a₁ a₂`, `1 / (Nat.lcm a₁ a₂ : ℝ) = (Nat.gcd a₁ a₂ : ℝ) / ((a₁ : ℝ) * (a₂ : ℝ))`.
     Write `Nat.gcd a₁ a₂ ≤ ∑ g ∈ (Finset.Icc 1 V).filter (fun g ↦ g ∣ a₁ ∧ g ∣ a₂), (g : ℝ)`!
     WAIT — LOOK HOW SHORT THAT IS: for `g = Nat.gcd a₁ a₂`, `g ∈ Icc 1 V` and `g ∣ a₁ ∧ g ∣ a₂`, so
     `(Nat.gcd a₁ a₂ : ℝ) ≤ ∑ g ∈ Icc 1 V, if g ∣ a₁ ∧ g ∣ a₂ then (g : ℝ) else 0` (`single term ≤ nonnegative sum` via `Finset.single_le_sum`!!)!
     Then swap `∑ g ∈ Icc 1 V` outside: for fixed `g`, `{a ∈ Icc 1 V : g ∣ a}` embeds into `Icc 1 V` via `a ↦ a / g` (`a = g * b`), giving
     `∑ g ∈ Icc 1 V, (g : ℝ) * (∑ b₁ ∈ Icc 1 V, 1 / ((g : ℝ) * b₁)) * (∑ b₂ ∈ Icc 1 V, 1 / ((g : ℝ) * b₂)) = (∑ g ∈ Icc 1 V, 1 / (g : ℝ)) * (∑ b ∈ Icc 1 V, 1 / (b : ℝ))^2 = (∑ n ∈ Icc 1 V, 1 / (n : ℝ))^3 ≤ (1 + Real.log (V : ℝ))^3`!!

Do NOT edit any other file. Keep every `def` and `theorem` signature below byte-for-byte identical.
No `sorry`, no `axiom`, no `native_decide`.
-/

namespace Andrica

/-- Truncated Vaughan Type-`I_2` coefficient `∑_{a*c = m, a ≤ V, c ≤ V} μ(a) Λ(c)`. -/
noncomputable def vaughanTypeICoeff (V m : ℕ) : ℝ :=
  ∑ ac ∈ m.divisorsAntidiagonal.filter (fun ac ↦ ac.1 ≤ V ∧ ac.2 ≤ V),
    (ArithmeticFunction.moebius ac.1 : ℝ) * ArithmeticFunction.vonMangoldt ac.2

/-- Truncated Vaughan Type-`II` Möbius divisor sum `∑_{a ∣ m, a ≤ V} μ(a)`. -/
noncomputable def vaughanTypeIICoeff (V m : ℕ) : ℝ :=
  ∑ a ∈ m.divisors.filter (fun a ↦ a ≤ V), (ArithmeticFunction.moebius a : ℝ)

/-- **T97.1 (Exact Finite Vaughan Convolution Identity)**:
For every cutoff `1 ≤ V` and every `k > V`, `Λ(k)` decomposes exactly into two Type-I divisor sums
(`a ≤ V` and `m ≤ V^2`) and one bilinear Type-II sum (`m > V`, `r > V`). -/
theorem vaughan_vonMangoldt_eq {V k : ℕ} (hV : 1 ≤ V) (hk : V < k) :
    ArithmeticFunction.vonMangoldt k =
      (∑ ab ∈ k.divisorsAntidiagonal.filter (fun ab ↦ ab.1 ≤ V),
        (ArithmeticFunction.moebius ab.1 : ℝ) * Real.log (ab.2 : ℝ)) -
      (∑ mb ∈ k.divisorsAntidiagonal.filter (fun mb ↦ mb.1 ≤ V ^ 2),
        vaughanTypeICoeff V mb.1) -
      (∑ mr ∈ k.divisorsAntidiagonal.filter (fun mr ↦ V < mr.1 ∧ V < mr.2),
        vaughanTypeIICoeff V mr.1 * ArithmeticFunction.vonMangoldt mr.2) := by
  have hk0 : k ≠ 0 := by omega
  let μV : ArithmeticFunction ℝ :=
    ⟨fun n ↦ if 1 ≤ n ∧ n ≤ V then (ArithmeticFunction.moebius n : ℝ) else 0, by simp⟩
  let ΛV : ArithmeticFunction ℝ :=
    ⟨fun n ↦ if 1 ≤ n ∧ n ≤ V then ArithmeticFunction.vonMangoldt n else 0, by simp⟩
  let ζR : ArithmeticFunction ℝ := (ArithmeticFunction.zeta : ArithmeticFunction ℝ)
  let μR : ArithmeticFunction ℝ := (ArithmeticFunction.moebius : ArithmeticFunction ℝ)
  have halg :
      ((μR - μV) * ζR) * (ArithmeticFunction.vonMangoldt - ΛV) =
        μR * (ζR * ArithmeticFunction.vonMangoldt) -
        (μR * ζR) * ΛV -
        μV * (ζR * ArithmeticFunction.vonMangoldt) +
        (μV * ΛV) * ζR := by
    ring
  have hval := congr_arg (fun f : ArithmeticFunction ℝ ↦ f k) halg
  have hζΛ : ζR * ArithmeticFunction.vonMangoldt = ArithmeticFunction.log :=
    ArithmeticFunction.zeta_mul_vonMangoldt
  have hμlog : μR * ArithmeticFunction.log = ArithmeticFunction.vonMangoldt :=
    ArithmeticFunction.moebius_mul_log_eq_vonMangoldt
  have hμζ : μR * ζR = 1 := ArithmeticFunction.coe_moebius_mul_coe_zeta
  have hΛVk : ((μR * ζR) * ΛV) k = 0 := by
    rw [hμζ, one_mul]
    change (if 1 ≤ k ∧ k ≤ V then ArithmeticFunction.vonMangoldt k else 0) = 0
    simp [Nat.not_le.mpr hk]
  have hμVlog :
      (μV * (ζR * ArithmeticFunction.vonMangoldt)) k =
        ∑ ab ∈ k.divisorsAntidiagonal.filter (fun ab ↦ ab.1 ≤ V),
          (ArithmeticFunction.moebius ab.1 : ℝ) * Real.log (ab.2 : ℝ) := by
    rw [hζΛ, ArithmeticFunction.mul_apply, Finset.sum_filter]
    refine Finset.sum_congr rfl fun ab hab ↦ ?_
    rw [Nat.mem_divisorsAntidiagonal] at hab
    have hab1 : 1 ≤ ab.1 := Nat.pos_of_ne_zero (fun h ↦ hk0 (by simpa [h] using hab.1.symm))
    change (if 1 ≤ ab.1 ∧ ab.1 ≤ V then (ArithmeticFunction.moebius ab.1 : ℝ) else 0) *
        Real.log (ab.2 : ℝ) =
      if ab.1 ≤ V then (ArithmeticFunction.moebius ab.1 : ℝ) * Real.log (ab.2 : ℝ) else 0
    split_ifs with h1 h2 h2
    · rfl
    · exact False.elim (h2 h1.2)
    · exact False.elim (h1 ⟨hab1, h2⟩)
    · simp
  have hμVΛV : ∀ m : ℕ, (μV * ΛV) m = vaughanTypeICoeff V m := by
    intro m
    rw [ArithmeticFunction.mul_apply]
    unfold vaughanTypeICoeff
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun ac hac ↦ ?_
    rw [Nat.mem_divisorsAntidiagonal] at hac
    have hm0 : m ≠ 0 := hac.2
    have ha0 : 1 ≤ ac.1 := Nat.pos_of_ne_zero (fun h ↦ hm0 (by simpa [h] using hac.1.symm))
    have hc0 : 1 ≤ ac.2 := Nat.pos_of_ne_zero (fun h ↦ hm0 (by simpa [h] using hac.1.symm))
    change (if 1 ≤ ac.1 ∧ ac.1 ≤ V then (ArithmeticFunction.moebius ac.1 : ℝ) else 0) *
        (if 1 ≤ ac.2 ∧ ac.2 ≤ V then ArithmeticFunction.vonMangoldt ac.2 else 0) =
      if ac.1 ≤ V ∧ ac.2 ≤ V then
        (ArithmeticFunction.moebius ac.1 : ℝ) * ArithmeticFunction.vonMangoldt ac.2 else 0
    split_ifs <;> simp_all
  have hI_zero : ∀ {m : ℕ}, V ^ 2 < m → vaughanTypeICoeff V m = 0 := by
    intro m hm
    unfold vaughanTypeICoeff
    refine Finset.sum_eq_zero fun ac hac ↦ ?_
    rw [Finset.mem_filter, Nat.mem_divisorsAntidiagonal] at hac
    exfalso
    nlinarith [hac.1.1, hac.2.1, hac.2.2]
  have hI_term :
      ((μV * ΛV) * ζR) k =
        ∑ mb ∈ k.divisorsAntidiagonal.filter (fun mb ↦ mb.1 ≤ V ^ 2),
          vaughanTypeICoeff V mb.1 := by
    rw [ArithmeticFunction.mul_apply, Finset.sum_filter]
    refine Finset.sum_congr rfl fun mb hmb ↦ ?_
    rw [Nat.mem_divisorsAntidiagonal] at hmb
    have hb0 : mb.2 ≠ 0 := fun h ↦ hk0 (by simpa [h] using hmb.1.symm)
    have hζb : ζR mb.2 = 1 := by simp [ζR, hb0]
    rw [hζb, mul_one, hμVΛV]
    split_ifs with hle
    · rfl
    · exact hI_zero (Nat.lt_of_not_ge hle)
  have hA_eq : ∀ m : ℕ, ((μR - μV) * ζR) m =
      if V < m then -vaughanTypeIICoeff V m else 0 := by
    intro m
    have hsub : (μR - μV) * ζR = 1 - μV * ζR := by
      rw [sub_mul, hμζ]
    rw [hsub]
    change (1 : ArithmeticFunction ℝ) m - (μV * ζR) m = if V < m then -vaughanTypeIICoeff V m else 0
    rcases Nat.eq_zero_or_pos m with rfl | hmpos
    · simp [ArithmeticFunction.map_zero]
    · by_cases hmV : V < m
      · have hm1 : m ≠ 1 := by omega
        have h1m : (1 : ArithmeticFunction ℝ) m = 0 := by simp [hm1]
        have hμVζ : (μV * ζR) m = vaughanTypeIICoeff V m := by
          rw [ArithmeticFunction.coe_mul_zeta_apply]
          unfold vaughanTypeIICoeff
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun a ha ↦ ?_
          have ha1 : 1 ≤ a := Nat.pos_of_mem_divisors ha
          change (if 1 ≤ a ∧ a ≤ V then (ArithmeticFunction.moebius a : ℝ) else 0) =
            if a ≤ V then (ArithmeticFunction.moebius a : ℝ) else 0
          split_ifs <;> simp_all
        simp [hmV, h1m, hμVζ]
      · have hmle : m ≤ V := Nat.le_of_not_gt hmV
        have hμVζ : (μV * ζR) m = (μR * ζR) m := by
          rw [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.coe_mul_zeta_apply]
          refine Finset.sum_congr rfl fun a ha ↦ ?_
          have ha1 : 1 ≤ a := Nat.pos_of_mem_divisors ha
          have haV : a ≤ V := le_trans (Nat.le_of_dvd hmpos (Nat.dvd_of_mem_divisors ha)) hmle
          change (if 1 ≤ a ∧ a ≤ V then (ArithmeticFunction.moebius a : ℝ) else 0) =
            (ArithmeticFunction.moebius a : ℝ)
          simp [ha1, haV]
        simp [hmV, hμVζ, hμζ]
  have hLHS :
      (((μR - μV) * ζR) * (ArithmeticFunction.vonMangoldt - ΛV)) k =
        -(∑ mr ∈ k.divisorsAntidiagonal.filter (fun mr ↦ V < mr.1 ∧ V < mr.2),
            vaughanTypeIICoeff V mr.1 * ArithmeticFunction.vonMangoldt mr.2) := by
    rw [ArithmeticFunction.mul_apply, ← Finset.sum_neg_distrib, Finset.sum_filter]
    refine Finset.sum_congr rfl fun mr hmr ↦ ?_
    rw [Nat.mem_divisorsAntidiagonal] at hmr
    have hr1 : 1 ≤ mr.2 := Nat.pos_of_ne_zero (fun h ↦ hk0 (by simpa [h] using hmr.1.symm))
    change ((μR - μV) * ζR) mr.1 * (ArithmeticFunction.vonMangoldt mr.2 - ΛV mr.2) =
      if V < mr.1 ∧ V < mr.2 then
        -(vaughanTypeIICoeff V mr.1 * ArithmeticFunction.vonMangoldt mr.2) else 0
    rw [hA_eq mr.1]
    change (if V < mr.1 then -vaughanTypeIICoeff V mr.1 else 0) *
        (ArithmeticFunction.vonMangoldt mr.2 -
          if 1 ≤ mr.2 ∧ mr.2 ≤ V then ArithmeticFunction.vonMangoldt mr.2 else 0) =
      if V < mr.1 ∧ V < mr.2 then
        -(vaughanTypeIICoeff V mr.1 * ArithmeticFunction.vonMangoldt mr.2) else 0
    by_cases h1 : V < mr.1 <;> by_cases h2 : V < mr.2
    · have hnot : ¬(1 ≤ mr.2 ∧ mr.2 ≤ V) := fun h ↦ by omega
      simp [h1, h2, hnot]
    · have hle : mr.2 ≤ V := Nat.le_of_not_gt h2
      simp [h1, h2, hr1, hle]
    · simp [h1, h2]
    · simp [h1, h2]
  have hRHS_main : (μR * (ζR * ArithmeticFunction.vonMangoldt)) k = ArithmeticFunction.vonMangoldt k := by
    rw [hζΛ, hμlog]
  change (((μR - μV) * ζR) * (ArithmeticFunction.vonMangoldt - ΛV)) k =
    (μR * (ζR * ArithmeticFunction.vonMangoldt)) k -
      ((μR * ζR) * ΛV) k -
      (μV * (ζR * ArithmeticFunction.vonMangoldt)) k +
      ((μV * ΛV) * ζR) k at hval
  rw [hLHS, hRHS_main, hΛVk, hμVlog, hI_term] at hval
  linarith

/-- **T97.2 (Pointwise Bound on `vaughanTypeICoeff`)**:
For all `V, m : ℕ`, `|vaughanTypeICoeff V m| ≤ Real.log (m : ℝ)`. -/
theorem abs_vaughanTypeICoeff_le (V m : ℕ) :
    |vaughanTypeICoeff V m| ≤ Real.log (m : ℝ) := by
  rcases Nat.eq_zero_or_pos m with rfl | hmpos
  · unfold vaughanTypeICoeff
    simp
  · unfold vaughanTypeICoeff
    have h1 : |∑ ac ∈ m.divisorsAntidiagonal.filter (fun ac ↦ ac.1 ≤ V ∧ ac.2 ≤ V),
        (ArithmeticFunction.moebius ac.1 : ℝ) * ArithmeticFunction.vonMangoldt ac.2| ≤
        ∑ ac ∈ m.divisorsAntidiagonal.filter (fun ac ↦ ac.1 ≤ V ∧ ac.2 ≤ V),
          |(ArithmeticFunction.moebius ac.1 : ℝ) * ArithmeticFunction.vonMangoldt ac.2| :=
      Finset.abs_sum_le_sum_abs _ _
    have h2 : ∑ ac ∈ m.divisorsAntidiagonal.filter (fun ac ↦ ac.1 ≤ V ∧ ac.2 ≤ V),
        |(ArithmeticFunction.moebius ac.1 : ℝ) * ArithmeticFunction.vonMangoldt ac.2| ≤
        ∑ ac ∈ m.divisorsAntidiagonal.filter (fun ac ↦ ac.1 ≤ V ∧ ac.2 ≤ V),
          ArithmeticFunction.vonMangoldt ac.2 := by
      refine Finset.sum_le_sum fun ac _ ↦ ?_
      rw [abs_mul, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
      have hμ : |(ArithmeticFunction.moebius ac.1 : ℝ)| ≤ 1 := by
        rw [← Int.cast_abs]
        exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := ac.1))
      simpa using mul_le_mul_of_nonneg_right hμ ArithmeticFunction.vonMangoldt_nonneg
    have h3 : ∑ ac ∈ m.divisorsAntidiagonal.filter (fun ac ↦ ac.1 ≤ V ∧ ac.2 ≤ V),
        ArithmeticFunction.vonMangoldt ac.2 ≤
        ∑ ac ∈ m.divisorsAntidiagonal, ArithmeticFunction.vonMangoldt ac.2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        fun _ _ _ ↦ ArithmeticFunction.vonMangoldt_nonneg
    have h4 : ∑ ac ∈ m.divisorsAntidiagonal, ArithmeticFunction.vonMangoldt ac.2 =
        Real.log (m : ℝ) := by
      have hswap : ∑ ac ∈ m.divisorsAntidiagonal, ArithmeticFunction.vonMangoldt ac.2 =
          ∑ c ∈ m.divisors, ArithmeticFunction.vonMangoldt c :=
        Nat.sum_divisorsAntidiagonal' (f := fun _ c ↦ ArithmeticFunction.vonMangoldt c)
      exact hswap.trans ArithmeticFunction.vonMangoldt_sum
    exact h1.trans (h2.trans (h3.trans_eq h4))

/-- **T97.3 (Elementary `gcd`-`lcm` `L^2` Bound on `vaughanTypeIICoeff`)**:
For all `1 ≤ V` and `1 ≤ M`, the dyadic `L^2` norm of `vaughanTypeIICoeff V` on `[M, 2M)` is bounded by
`4 * M * (1 + log V)^3 + V^2`. -/
theorem sum_sq_vaughanTypeIICoeff_Ico_le {V M : ℕ} (hV : 1 ≤ V) (hM : 1 ≤ M) :
    ∑ m ∈ Finset.Ico M (2 * M), (vaughanTypeIICoeff V m) ^ 2 ≤
      4 * (M : ℝ) * (1 + Real.log (V : ℝ)) ^ 3 + (V : ℝ) ^ 2 := by
  have hpoint : ∀ m ∈ Finset.Ico M (2 * M),
      (vaughanTypeIICoeff V m) ^ 2 ≤
        (∑ a ∈ Finset.Icc 1 V, if a ∣ m then (1 : ℝ) else 0) ^ 2 := by
    intro m hm
    have hm0 : m ≠ 0 := by
      rw [Finset.mem_Ico] at hm
      omega
    have habs : |vaughanTypeIICoeff V m| ≤ ∑ a ∈ Finset.Icc 1 V, if a ∣ m then (1 : ℝ) else 0 := by
      unfold vaughanTypeIICoeff
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hμ1 : ∑ a ∈ m.divisors.filter (fun a ↦ a ≤ V), |(ArithmeticFunction.moebius a : ℝ)| ≤
          ∑ a ∈ m.divisors.filter (fun a ↦ a ≤ V), (1 : ℝ) := by
        refine Finset.sum_le_sum fun a _ ↦ ?_
        rw [← Int.cast_abs]
        exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := a))
      refine hμ1.trans ?_
      rw [← Finset.sum_filter]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ by positivity)
      intro a ha
      rw [Finset.mem_filter, Nat.mem_divisors] at ha
      rw [Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨Nat.pos_of_dvd_of_pos ha.1.1 (Nat.pos_of_ne_zero hm0), ha.2⟩, ha.1.1⟩
    rw [← sq_abs (vaughanTypeIICoeff V m)]
    exact pow_le_pow_left₀ (abs_nonneg _) habs 2
  have hstep1 : ∑ m ∈ Finset.Ico M (2 * M), (vaughanTypeIICoeff V m) ^ 2 ≤
      ∑ m ∈ Finset.Ico M (2 * M),
        (∑ a ∈ Finset.Icc 1 V, if a ∣ m then (1 : ℝ) else 0) ^ 2 :=
    Finset.sum_le_sum hpoint
  have hstep2 :
      (∑ m ∈ Finset.Ico M (2 * M),
        (∑ a ∈ Finset.Icc 1 V, if a ∣ m then (1 : ℝ) else 0) ^ 2) =
        ∑ a₁ ∈ Finset.Icc 1 V, ∑ a₂ ∈ Finset.Icc 1 V,
          (((Finset.Ico M (2 * M)).filter (fun m ↦ Nat.lcm a₁ a₂ ∣ m)).card : ℝ) := by
    have hexpand : ∀ m : ℕ,
        (∑ a ∈ Finset.Icc 1 V, if a ∣ m then (1 : ℝ) else 0) ^ 2 =
          ∑ a₁ ∈ Finset.Icc 1 V, ∑ a₂ ∈ Finset.Icc 1 V,
            if Nat.lcm a₁ a₂ ∣ m then (1 : ℝ) else 0 := by
      intro m
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a₁ _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a₂ _ ↦ ?_
      by_cases h1 : a₁ ∣ m <;> by_cases h2 : a₂ ∣ m <;> simp [Nat.lcm_dvd_iff, h1, h2]
    simp_rw [hexpand]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a₁ _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a₂ _ ↦ ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hcard_le : ∀ {L : ℕ}, 1 ≤ L →
      ((Finset.Ico M (2 * M)).filter (fun m ↦ L ∣ m)).card ≤ M / L + 1 := by
    intro L hL
    have hinj : ∀ m₁ ∈ (Finset.Ico M (2 * M)).filter (fun m ↦ L ∣ m),
        ∀ m₂ ∈ (Finset.Ico M (2 * M)).filter (fun m ↦ L ∣ m),
          m₁ / L = m₂ / L → m₁ = m₂ := by
      intro m₁ hm₁ m₂ hm₂ hq
      rw [Finset.mem_filter] at hm₁ hm₂
      calc
        m₁ = L * (m₁ / L) := (Nat.mul_div_cancel' hm₁.2).symm
        _ = L * (m₂ / L) := by rw [hq]
        _ = m₂ := Nat.mul_div_cancel' hm₂.2
    have hmaps : ∀ m ∈ (Finset.Ico M (2 * M)).filter (fun m ↦ L ∣ m),
        m / L ∈ Finset.Ioc ((M - 1) / L) ((2 * M - 1) / L) := by
      intro m hm
      rw [Finset.mem_filter, Finset.mem_Ico] at hm
      rw [Finset.mem_Ioc]
      have hm_eq : L * (m / L) = m := Nat.mul_div_cancel' hm.2
      have hlo : (M - 1) / L < m / L := by
        by_contra hnot
        have hle : m / L ≤ (M - 1) / L := Nat.le_of_not_gt hnot
        have h1 : L * (m / L) ≤ L * ((M - 1) / L) := Nat.mul_le_mul_left L hle
        have h2 : L * ((M - 1) / L) ≤ M - 1 := Nat.mul_div_le (M - 1) L
        omega
      have hhi : m / L ≤ (2 * M - 1) / L := by
        rw [Nat.le_div_iff_mul_le hL, mul_comm, hm_eq]
        omega
      exact ⟨hlo, hhi⟩
    have hcard1 : ((Finset.Ico M (2 * M)).filter (fun m ↦ L ∣ m)).card ≤
        (Finset.Ioc ((M - 1) / L) ((2 * M - 1) / L)).card :=
      Finset.card_le_card_of_injOn (fun m ↦ m / L) hmaps hinj
    rw [Nat.card_Ioc] at hcard1
    have hbound : (2 * M - 1) / L - (M - 1) / L ≤ M / L + 1 := by
      have h1 : L * ((2 * M - 1) / L) ≤ 2 * M - 1 := Nat.mul_div_le (2 * M - 1) L
      have h2 : M - 1 < L * ((M - 1) / L + 1) := Nat.lt_mul_div_succ (M - 1) hL
      have h3 : M < L * (M / L + 1) := Nat.lt_mul_div_succ M hL
      by_contra hnot
      have hge : M / L + 2 ≤ (2 * M - 1) / L - (M - 1) / L := by omega
      have h4 : L * (M / L + 2) ≤ L * ((2 * M - 1) / L - (M - 1) / L) :=
        Nat.mul_le_mul_left L hge
      rw [Nat.mul_sub_left_distrib] at h4
      have h5 : L * (M / L + 2) = L * (M / L + 1) + L := by ring
      have h6 : L * ((M - 1) / L + 1) = L * ((M - 1) / L) + L := by ring
      omega
    exact hcard1.trans hbound
  have hstep3 :
      (∑ a₁ ∈ Finset.Icc 1 V, ∑ a₂ ∈ Finset.Icc 1 V,
        (((Finset.Ico M (2 * M)).filter (fun m ↦ Nat.lcm a₁ a₂ ∣ m)).card : ℝ)) ≤
        (M : ℝ) * (∑ a₁ ∈ Finset.Icc 1 V, ∑ a₂ ∈ Finset.Icc 1 V,
          (1 : ℝ) / (Nat.lcm a₁ a₂ : ℝ)) + (V : ℝ) ^ 2 := by
    have hterm : ∀ a₁ ∈ Finset.Icc 1 V, ∀ a₂ ∈ Finset.Icc 1 V,
        (((Finset.Ico M (2 * M)).filter (fun m ↦ Nat.lcm a₁ a₂ ∣ m)).card : ℝ) ≤
          (M : ℝ) * ((1 : ℝ) / (Nat.lcm a₁ a₂ : ℝ)) + 1 := by
      intro a₁ ha₁ a₂ ha₂
      rw [Finset.mem_Icc] at ha₁ ha₂
      have hL : 1 ≤ Nat.lcm a₁ a₂ := Nat.pos_of_ne_zero (Nat.lcm_ne_zero (by omega) (by omega))
      have hc : (((Finset.Ico M (2 * M)).filter (fun m ↦ Nat.lcm a₁ a₂ ∣ m)).card : ℝ) ≤
          ((M / Nat.lcm a₁ a₂ : ℕ) : ℝ) + 1 := by
        exact_mod_cast hcard_le hL
      have hdiv : ((M / Nat.lcm a₁ a₂ : ℕ) : ℝ) ≤ (M : ℝ) / (Nat.lcm a₁ a₂ : ℝ) := by
        have hLpos : (0 : ℝ) < (Nat.lcm a₁ a₂ : ℝ) := by exact_mod_cast hL
        rw [le_div_iff₀ hLpos]
        exact_mod_cast Nat.div_mul_le_self M (Nat.lcm a₁ a₂)
      linarith [show (M : ℝ) * ((1 : ℝ) / (Nat.lcm a₁ a₂ : ℝ)) = (M : ℝ) / (Nat.lcm a₁ a₂ : ℝ) by ring]
    have hsum :
        (∑ a₁ ∈ Finset.Icc 1 V, ∑ a₂ ∈ Finset.Icc 1 V,
          (((Finset.Ico M (2 * M)).filter (fun m ↦ Nat.lcm a₁ a₂ ∣ m)).card : ℝ)) ≤
          ∑ a₁ ∈ Finset.Icc 1 V, ∑ a₂ ∈ Finset.Icc 1 V,
            ((M : ℝ) * ((1 : ℝ) / (Nat.lcm a₁ a₂ : ℝ)) + 1) :=
      Finset.sum_le_sum fun a₁ ha₁ ↦ Finset.sum_le_sum fun a₂ ha₂ ↦ hterm a₁ ha₁ a₂ ha₂
    refine hsum.trans_eq ?_
    simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Nat.card_Icc,
      nsmul_eq_mul, mul_one]
    have hV1 : ((V + 1 - 1 : ℕ) : ℝ) = (V : ℝ) := by simp
    rw [hV1]
    ring
  have hlcm_sum :
      (∑ a₁ ∈ Finset.Icc 1 V, ∑ a₂ ∈ Finset.Icc 1 V, (1 : ℝ) / (Nat.lcm a₁ a₂ : ℝ)) ≤
        (1 + Real.log (V : ℝ)) ^ 3 := by
    have hg_term : ∀ a₁ ∈ Finset.Icc 1 V, ∀ a₂ ∈ Finset.Icc 1 V,
        (1 : ℝ) / (Nat.lcm a₁ a₂ : ℝ) ≤
          ∑ g ∈ Finset.Icc 1 V,
            if g ∣ a₁ ∧ g ∣ a₂ then (g : ℝ) / ((a₁ : ℝ) * (a₂ : ℝ)) else 0 := by
      intro a₁ ha₁ a₂ ha₂
      rw [Finset.mem_Icc] at ha₁ ha₂
      have ha₁_pos : (0 : ℝ) < (a₁ : ℝ) := by exact_mod_cast ha₁.1
      have ha₂_pos : (0 : ℝ) < (a₂ : ℝ) := by exact_mod_cast ha₂.1
      have hL_pos : (0 : ℝ) < (Nat.lcm a₁ a₂ : ℝ) := by
        exact_mod_cast Nat.pos_of_ne_zero (Nat.lcm_ne_zero (by omega) (by omega))
      have hgcd_lcm : (Nat.gcd a₁ a₂ : ℝ) * (Nat.lcm a₁ a₂ : ℝ) = (a₁ : ℝ) * (a₂ : ℝ) := by
        exact_mod_cast Nat.gcd_mul_lcm a₁ a₂
      have heq : (1 : ℝ) / (Nat.lcm a₁ a₂ : ℝ) =
          (Nat.gcd a₁ a₂ : ℝ) / ((a₁ : ℝ) * (a₂ : ℝ)) := by
        rw [div_eq_div_iff hL_pos.ne' (mul_pos ha₁_pos ha₂_pos).ne']
        linarith
      rw [heq]
      have hg_mem : Nat.gcd a₁ a₂ ∈ Finset.Icc 1 V := by
        rw [Finset.mem_Icc]
        exact ⟨Nat.gcd_pos_of_pos_left a₂ (by omega), le_trans (Nat.gcd_le_left a₂ (by omega)) ha₁.2⟩
      have hg_dvd : Nat.gcd a₁ a₂ ∣ a₁ ∧ Nat.gcd a₁ a₂ ∣ a₂ :=
        ⟨Nat.gcd_dvd_left a₁ a₂, Nat.gcd_dvd_right a₁ a₂⟩
      have hsingle := Finset.single_le_sum
        (f := fun g ↦ if g ∣ a₁ ∧ g ∣ a₂ then (g : ℝ) / ((a₁ : ℝ) * (a₂ : ℝ)) else 0)
        (fun g _ ↦ by split_ifs <;> positivity) hg_mem
      simpa [hg_dvd] using hsingle
    have hswap :
        (∑ a₁ ∈ Finset.Icc 1 V, ∑ a₂ ∈ Finset.Icc 1 V, ∑ g ∈ Finset.Icc 1 V,
          if g ∣ a₁ ∧ g ∣ a₂ then (g : ℝ) / ((a₁ : ℝ) * (a₂ : ℝ)) else 0) =
          ∑ g ∈ Finset.Icc 1 V, (g : ℝ) *
            (∑ a₁ ∈ (Finset.Icc 1 V).filter (fun a ↦ g ∣ a), (1 : ℝ) / (a₁ : ℝ)) *
            (∑ a₂ ∈ (Finset.Icc 1 V).filter (fun a ↦ g ∣ a), (1 : ℝ) / (a₂ : ℝ)) := by
      have hinner : ∀ a₁ a₂ : ℕ,
          (∑ g ∈ Finset.Icc 1 V, if g ∣ a₁ ∧ g ∣ a₂ then (g : ℝ) / ((a₁ : ℝ) * (a₂ : ℝ)) else 0) =
            ∑ g ∈ Finset.Icc 1 V, (g : ℝ) * (if g ∣ a₁ then (1 : ℝ) / (a₁ : ℝ) else 0) *
              (if g ∣ a₂ then (1 : ℝ) / (a₂ : ℝ) else 0) := by
        intro a₁ a₂
        refine Finset.sum_congr rfl fun g _ ↦ ?_
        by_cases h1 : g ∣ a₁ <;> by_cases h2 : g ∣ a₂ <;> simp [h1, h2]
        ring
      simp_rw [hinner]
      calc
        (∑ a₁ ∈ Finset.Icc 1 V, ∑ a₂ ∈ Finset.Icc 1 V, ∑ g ∈ Finset.Icc 1 V,
            (g : ℝ) * (if g ∣ a₁ then 1 / (a₁ : ℝ) else 0) * (if g ∣ a₂ then 1 / (a₂ : ℝ) else 0))
          = ∑ a₁ ∈ Finset.Icc 1 V, ∑ g ∈ Finset.Icc 1 V, ∑ a₂ ∈ Finset.Icc 1 V,
              (g : ℝ) * (if g ∣ a₁ then 1 / (a₁ : ℝ) else 0) * (if g ∣ a₂ then 1 / (a₂ : ℝ) else 0) := by
            refine Finset.sum_congr rfl fun a₁ _ ↦ Finset.sum_comm
        _ = ∑ g ∈ Finset.Icc 1 V, ∑ a₁ ∈ Finset.Icc 1 V, ∑ a₂ ∈ Finset.Icc 1 V,
              (g : ℝ) * (if g ∣ a₁ then 1 / (a₁ : ℝ) else 0) * (if g ∣ a₂ then 1 / (a₂ : ℝ) else 0) :=
            Finset.sum_comm
        _ = ∑ g ∈ Finset.Icc 1 V, (g : ℝ) *
              (∑ a₁ ∈ (Finset.Icc 1 V).filter (fun a ↦ g ∣ a), 1 / (a₁ : ℝ)) *
              (∑ a₂ ∈ (Finset.Icc 1 V).filter (fun a ↦ g ∣ a), 1 / (a₂ : ℝ)) := by
            refine Finset.sum_congr rfl fun g _ ↦ ?_
            simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_filter]
    have hS_le : ∀ g ∈ Finset.Icc 1 V,
        (∑ a ∈ (Finset.Icc 1 V).filter (fun a ↦ g ∣ a), (1 : ℝ) / (a : ℝ)) ≤
          ((1 : ℝ) / (g : ℝ)) * (∑ b ∈ Finset.Icc 1 V, (1 : ℝ) / (b : ℝ)) := by
      intro g hg
      rw [Finset.mem_Icc] at hg
      have hg1 : 1 ≤ g := hg.1
      have hbij : (∑ a ∈ (Finset.Icc 1 V).filter (fun a ↦ g ∣ a), (1 : ℝ) / (a : ℝ)) =
          ∑ b ∈ Finset.Icc 1 (V / g), (1 : ℝ) / ((g : ℝ) * (b : ℝ)) := by
        refine (Finset.sum_bij (fun b _ ↦ g * b) ?_ ?_ ?_ ?_).symm
        · intro b hb
          rw [Finset.mem_Icc] at hb
          rw [Finset.mem_filter, Finset.mem_Icc]
          refine ⟨⟨by nlinarith, le_trans (Nat.mul_le_mul_left g hb.2) (Nat.mul_div_le V g)⟩,
            dvd_mul_right g b⟩
        · intro b₁ _ b₂ _ heq
          exact Nat.eq_of_mul_eq_mul_left hg1 heq
        · intro a ha
          rw [Finset.mem_filter, Finset.mem_Icc] at ha
          refine ⟨a / g, Finset.mem_Icc.mpr ⟨?_, ?_⟩, Nat.mul_div_cancel' ha.2⟩
          · exact Nat.div_pos (Nat.le_of_dvd (by omega) ha.2) hg1
          · rw [Nat.le_div_iff_mul_le hg1, mul_comm, Nat.mul_div_cancel' ha.2]
            exact ha.1.2
        · intro b _
          rw [Nat.cast_mul]
      rw [hbij]
      have hsub : Finset.Icc 1 (V / g) ⊆ Finset.Icc 1 V :=
        Finset.Icc_subset_Icc_right (Nat.div_le_self V g)
      have hle1 : (∑ b ∈ Finset.Icc 1 (V / g), (1 : ℝ) / ((g : ℝ) * (b : ℝ))) ≤
          ∑ b ∈ Finset.Icc 1 V, (1 : ℝ) / ((g : ℝ) * (b : ℝ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ by positivity)
      refine hle1.trans_eq ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      ring
    have hH_nonneg : 0 ≤ ∑ n ∈ Finset.Icc 1 V, (1 : ℝ) / (n : ℝ) :=
      Finset.sum_nonneg fun _ _ ↦ by positivity
    have hsum1 :
        (∑ a₁ ∈ Finset.Icc 1 V, ∑ a₂ ∈ Finset.Icc 1 V, (1 : ℝ) / (Nat.lcm a₁ a₂ : ℝ)) ≤
          ∑ a₁ ∈ Finset.Icc 1 V, ∑ a₂ ∈ Finset.Icc 1 V, ∑ g ∈ Finset.Icc 1 V,
            if g ∣ a₁ ∧ g ∣ a₂ then (g : ℝ) / ((a₁ : ℝ) * (a₂ : ℝ)) else 0 :=
      Finset.sum_le_sum fun a₁ ha₁ ↦ Finset.sum_le_sum fun a₂ ha₂ ↦ hg_term a₁ ha₁ a₂ ha₂
    rw [hswap] at hsum1
    have hsum2 :
        (∑ g ∈ Finset.Icc 1 V, (g : ℝ) *
          (∑ a₁ ∈ (Finset.Icc 1 V).filter (fun a ↦ g ∣ a), (1 : ℝ) / (a₁ : ℝ)) *
          (∑ a₂ ∈ (Finset.Icc 1 V).filter (fun a ↦ g ∣ a), (1 : ℝ) / (a₂ : ℝ))) ≤
          (∑ n ∈ Finset.Icc 1 V, (1 : ℝ) / (n : ℝ)) ^ 3 := by
      have hterm_g : ∀ g ∈ Finset.Icc 1 V,
          (g : ℝ) *
            (∑ a₁ ∈ (Finset.Icc 1 V).filter (fun a ↦ g ∣ a), (1 : ℝ) / (a₁ : ℝ)) *
            (∑ a₂ ∈ (Finset.Icc 1 V).filter (fun a ↦ g ∣ a), (1 : ℝ) / (a₂ : ℝ)) ≤
            ((1 : ℝ) / (g : ℝ)) * (∑ n ∈ Finset.Icc 1 V, (1 : ℝ) / (n : ℝ)) ^ 2 := by
        intro g hg
        have hg_pos : (0 : ℝ) < (g : ℝ) := by
          rw [Finset.mem_Icc] at hg
          exact_mod_cast hg.1
        have hSg := hS_le g hg
        have hSg_nonneg : 0 ≤ ∑ a ∈ (Finset.Icc 1 V).filter (fun a ↦ g ∣ a), (1 : ℝ) / (a : ℝ) :=
          Finset.sum_nonneg fun _ _ ↦ by positivity
        have hmul := mul_le_mul hSg hSg hSg_nonneg (by positivity)
        have hmul2 := mul_le_mul_of_nonneg_left hmul hg_pos.le
        rw [mul_assoc]
        refine hmul2.trans_eq ?_
        field_simp
      refine (Finset.sum_le_sum hterm_g).trans_eq ?_
      rw [← Finset.sum_mul]
      ring
    have hH_le : (∑ n ∈ Finset.Icc 1 V, (1 : ℝ) / (n : ℝ)) ≤ 1 + Real.log (V : ℝ) := by
      have heq : (∑ n ∈ Finset.Icc 1 V, (1 : ℝ) / (n : ℝ)) = (harmonic V : ℝ) := by
        rw [harmonic_eq_sum_Icc]
        push_cast
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        rw [one_div]
      rw [heq]
      exact harmonic_le_one_add_log V
    exact hsum1.trans (hsum2.trans (pow_le_pow_left₀ hH_nonneg hH_le 3))
  have hlog_nonneg : 0 ≤ Real.log (V : ℝ) :=
    Real.log_nonneg (by exact_mod_cast hV)
  have hpow_ge : 1 ≤ (1 + Real.log (V : ℝ)) ^ 3 := by
    have : (1 : ℝ) ≤ 1 + Real.log (V : ℝ) := by linarith
    exact one_le_pow₀ this
  have hM_nonneg : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
  calc
    ∑ m ∈ Finset.Ico M (2 * M), (vaughanTypeIICoeff V m) ^ 2
      ≤ ∑ m ∈ Finset.Ico M (2 * M),
          (∑ a ∈ Finset.Icc 1 V, if a ∣ m then (1 : ℝ) else 0) ^ 2 := hstep1
    _ = ∑ a₁ ∈ Finset.Icc 1 V, ∑ a₂ ∈ Finset.Icc 1 V,
          (((Finset.Ico M (2 * M)).filter (fun m ↦ Nat.lcm a₁ a₂ ∣ m)).card : ℝ) := hstep2
    _ ≤ (M : ℝ) * (∑ a₁ ∈ Finset.Icc 1 V, ∑ a₂ ∈ Finset.Icc 1 V,
          (1 : ℝ) / (Nat.lcm a₁ a₂ : ℝ)) + (V : ℝ) ^ 2 := hstep3
    _ ≤ (M : ℝ) * (1 + Real.log (V : ℝ)) ^ 3 + (V : ℝ) ^ 2 := by
        gcongr
    _ ≤ 4 * (M : ℝ) * (1 + Real.log (V : ℝ)) ^ 3 + (V : ℝ) ^ 2 := by
        nlinarith

end Andrica
