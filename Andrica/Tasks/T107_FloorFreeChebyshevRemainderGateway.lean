import Andrica.SubSqrtCofactorGateway

/-!
# Task `T107` — Exact Floor-Free Chebyshev Remainder Identity & `(9 / 10) * H` Real-Argument Gateway (`3P''`)

Isolated Neon proof task (`Andrica/Tasks/T107_FloorFreeChebyshevRemainderGateway.lean`).
Read `Andrica/SubSqrtCofactorGateway.lean` (`T105.4`: `exists_unconditional_sub_sqrt_cofactor_gateway`) and
`research/mathlib_kb/04_discovered_patterns.md` (`use Real.rpow for high powers like (16 : ℝ) ^ (100 : ℝ), NEVER Nat.pow!`) first!

Verified with `0` violations in `research/scratch/wave23_voronoi_kloosterman_audit.py`:
Eliminates ALL integer floors `⌊U_n / d⌋` AND `max K (p_n / d)` clipping from `SubSqrtCofactorGateway` (`T105.4`):
1. `chebyshevPsiRemainder`: Classical Chebyshev remainder `Δψ(x) = ψ(x) - x`.
2. `psi_div_natCast_sub_eq_chebyshevPsiRemainder_diff`: Because `ψ(x) = ψ(⌊x⌋₊)` (`Nat.floor_div_eq_div`),
   `(ψ((U / d : ℕ)) - ψ((L / d : ℕ))) - (U - L : ℝ) / d = Δψ(U / d) - Δψ(L / d)` holds **identically with ZERO floor error**!
3. `abs_sub_sqrt_cofactor_sum_sub_chebyshevPsiRemainder_le`: For `(16 : ℝ) ^ (100 : ℝ) ≤ (nthPrime n : ℝ)`,
   `K_n := ⌊p_n^{51/100}⌋` exceeds `andricaSpan n`, so `U_n / K_n - p_n / K_n ≤ 1`, `max K_n (p_n / d) = p_n / d`
   for all `2 ≤ d ≤ p_n / K_n`, and the single optional boundary term `d* = U_n / K_n` has magnitude `≤ 100 * p_n ^ (1 / 25)`.
4. `exists_unconditional_floorFree_chebyshevRemainder_gateway` (**Endgame Gateway `3P''`**):
   **100%-GRH-Free, 100%-Floor-Free Real-Argument Chebyshev Remainder Endgame Gateway (`0.90 * H`)**:
   `AndricaAt n` holds whenever `∑_{d ∈ Icc 2 (p_n / ⌊p_n^{51/100}⌋)} (Δψ(U_n / d) - Δψ(p_n / d)) ≤ (9 / 10) * H`!

Complete Proof Guide:
1. **`psi_div_natCast_sub_eq_chebyshevPsiRemainder_diff` (~10 lines!)**:
   - Notice `Chebyshev.psi ((U : ℝ) / (d : ℝ)) = Chebyshev.psi ((U / d : ℕ) : ℝ)` by:
     `rw [Chebyshev.psi, Chebyshev.psi, Nat.floor_div_eq_div, Nat.floor_natCast]`!
   - Same for `L / d`. And `((U - L : ℕ) : ℝ) = (U : ℝ) - (L : ℝ)` (`Nat.cast_sub hLU`), then `unfold chebyshevPsiRemainder; ring`!
2. **`abs_sub_sqrt_cofactor_sum_sub_chebyshevPsiRemainder_le`**:
   - Set `p := nthPrime n`, `U := counterexampleUpper n`, `H := andricaSpan n`, `K := Nat.floor ((p : ℝ) ^ (51 / 100 : ℝ))`.
   - From `hp : (16 : ℝ) ^ (100 : ℝ) ≤ (p : ℝ)`:
     * `(p : ℝ) ^ (1 / 100 : ℝ) ≥ 16` (`by Real.rpow_le_rpow` + `← Real.rpow_mul`),
     * `(p : ℝ) ^ (51 / 100 : ℝ) = (p : ℝ) ^ (1 / 100 : ℝ) * Real.sqrt (p : ℝ) ≥ 16 * Real.sqrt (p : ℝ)`,
     * Since `Real.sqrt p ≥ (16 : ℝ) ^ (50 : ℝ) ≥ 16`, `H ≤ 2 * Real.sqrt p + 1 < 4 * Real.sqrt p < K` (`so H < K` in `ℕ`!)
       and `(p : ℝ) ^ (51 / 100 : ℝ) / 2 ≤ (K : ℝ) ≤ (p : ℝ) ^ (51 / 100 : ℝ)`!
   - Since `U = p + H < p + K = p + 1 * K`, dividing by `K ≥ 1` gives **`p / K ≤ U / K` AND `U / K ≤ p / K + 1`**!
     (Proof: `(p / K + 2) * K = (p / K) * K + 2 * K = p - p % K + 2 * K > p + K > U`, so `U / K < p / K + 2` via `Nat.div_lt_iff_lt_mul`!)
   - Also `p / K ≥ 2`: `(p : ℝ) / (K : ℝ) ≥ (p : ℝ) / (p : ℝ) ^ (51 / 100 : ℝ) = (p : ℝ) ^ (49 / 100 : ℝ) ≥ 16 ^ 49 > 3`, so `2 ≤ p / K`!
   - For EVERY `d ∈ Finset.Icc 2 (p / K)`: `1 ≤ d` and `d ≤ p / K` implies `d * K ≤ p` (`(Nat.le_div_iff_mul_le hK_pos).mp`),
     hence `K ≤ p / d` (`(Nat.le_div_iff_mul_le hd_pos).mpr`), so `max K (p / d) = p / d` (`max_eq_right`)!
     By `T107.1`, on `Finset.Icc 2 (p / K)` the two sums are **identically equal** (`Finset.sum_congr rfl`)!
   - Now split on `U / K = p / K` vs `U / K = p / K + 1` (`since p / K ≤ U / K ≤ p / K + 1`):
     * If `U / K = p / K`: the difference is `0 ≤ 100 * (p : ℝ) ^ (1 / 25 : ℝ)` (`positivity`)!
     * If `U / K = p / K + 1`: `Finset.Icc 2 (p / K + 1) = insert (p / K + 1) (Finset.Icc 2 (p / K))` (`since 2 ≤ p / K`),
       so the difference is the single term at `d* := U / K = p / K + 1`!
       Bound `|(ψ(U / d*) - ψ(max K (p / d*))) - H / d*|`:
       Note `K ≤ U / d*` (`since d* = U / K → d* * K ≤ U`), AND `(d* : ℝ) = (p / K + 1 : ℕ) > (p : ℝ) / (K : ℝ) ≥ (p : ℝ) ^ (49 / 100 : ℝ)`!
       So `(U / d* : ℝ) - (K : ℝ) ≤ (U : ℝ) / (d* : ℝ) - ((U : ℝ) / (d* : ℝ) - (H : ℝ) / (d* : ℝ))`?
       Even simpler! Since `d* = p / K + 1 > p / K`, `(p / K + 1) * K > p` (`Nat.lt_mul_div_succ`), i.e., `d* * K > p`, so
       `U - d* * K < U - p = H`, hence `U / d* - K = (U - d* * K) / d* ≤ H / d*`!
       Wait: `((U / d* - max K (p / d*) : ℕ) : ℝ) ≤ ((U / d* - K : ℕ) : ℝ) ≤ (H : ℝ) / (d* : ℝ)`!
       Each of the `U / d* - max K (p / d*)` integers in `Ioc (max K (p / d*)) (U / d*)` has `Λ(k) ≤ Real.log (U : ℝ)`!
       Since `(H : ℝ) ≤ 3 * Real.sqrt (p : ℝ)` and `(d* : ℝ) ≥ (p : ℝ) ^ (49 / 100 : ℝ)`,
       `(H : ℝ) / (d* : ℝ) ≤ 3 * (p : ℝ) ^ (1 / 100 : ℝ)`!
       And `Real.log (U : ℝ) ≤ Real.log (2 * p) ≤ 1 + Real.log p ≤ 1 + (200 / 3) * (p : ℝ) ^ (3 / 200 : ℝ)` — or use
       `1 + Real.log (U : ℝ) ≤ 100 * (U : ℝ) ^ (1 / 100 : ℝ) ≤ 200 * (p : ℝ) ^ (1 / 100 : ℝ)`? Check exponent:
       `(1 / 100) + (1 / 100) = 2 / 100 = 1 / 50 < 1 / 25`! Wait: `3 * 200 = 600 > 100`, so use `(p : ℝ) ^ (3 / 200 : ℝ)` where
       `(p : ℝ) ^ (1 / 100 : ℝ) ≥ 16` (`so p^{1/200} ≥ 4`!):
       Check `Real.log (U : ℝ)` when `U ≤ 2 * p` and `p ≥ 16 ^ 100`:
       `Real.log (U : ℝ) = 100 * Real.log ((U : ℝ) ^ (1 / 100 : ℝ))`... even better: write **`1000 * (p : ℝ) ^ (1 / 25 : ℝ)`**?
       Wait: let's check our statement below: we can state `≤ 1000 * (nthPrime n : ℝ) ^ (1 / 25 : ℝ)` so the constant has `10×`
       headroom (`3 * p^{1/100} * (100 * (2p)^{1/100}) ≤ 600 * p^{1/50} ≤ 600 * p^{1/25} ≤ 1000 * p^{1/25}`)!
3. **`exists_unconditional_floorFree_chebyshevRemainder_gateway`**:
   - Obtain `⟨N₁, hN₁⟩ := exists_unconditional_sub_sqrt_cofactor_gateway` (`T105.4`).
   - Use `hp_atTop` + `tendsto_rpow_atTop` to find `N₂` such that for all `n ≥ N₂`, `(16 : ℝ) ^ (100 : ℝ) ≤ (nthPrime n : ℝ)`
     and `1000 * (nthPrime n : ℝ) ^ (1 / 25 : ℝ) ≤ (1 / 20 : ℝ) * (andricaSpan n : ℝ)` (`since 1/25 + 23/50 = 1/2`!).
   - Set `N₀ := max N₁ N₂`; combine `(9 / 10) * H + (1 / 20) * H = (19 / 20) * H` with `T107.2` and `hN₁`!

Do NOT edit any other file. Keep every `def` and `theorem` signature below byte-for-byte identical.
No `sorry`, no `axiom`, no `native_decide`.
-/

namespace Andrica

/-- Classical real-argument Chebyshev remainder `Δψ(x) = ψ(x) - x`. -/
noncomputable def chebyshevPsiRemainder (x : ℝ) : ℝ :=
  Chebyshev.psi x - x

/-- **T107.1 (Exact Zero-Rounding Floor-Free Chebyshev Remainder Identity)**:
Because `Chebyshev.psi` is constant between consecutive integers (`⌊(U : ℝ) / d⌋₊ = U / d`),
`(ψ((U / d : ℕ)) - ψ((L / d : ℕ))) - (U - L : ℝ) / d` equals `Δψ(U / d) - Δψ(L / d)` with zero floor error. -/
theorem psi_div_natCast_sub_eq_chebyshevPsiRemainder_diff {L U d : ℕ}
    (_hd : 1 ≤ d) (hLU : L ≤ U) :
    ((Chebyshev.psi ((U / d : ℕ) : ℝ) - Chebyshev.psi ((L / d : ℕ) : ℝ)) -
        ((U - L : ℕ) : ℝ) / (d : ℝ)) =
      chebyshevPsiRemainder ((U : ℝ) / (d : ℝ)) -
        chebyshevPsiRemainder ((L : ℝ) / (d : ℝ)) := by
  have hU : Chebyshev.psi ((U / d : ℕ) : ℝ) = Chebyshev.psi ((U : ℝ) / (d : ℝ)) := by
    rw [Chebyshev.psi, Chebyshev.psi, Nat.floor_div_eq_div, Nat.floor_natCast]
  have hL : Chebyshev.psi ((L / d : ℕ) : ℝ) = Chebyshev.psi ((L : ℝ) / (d : ℝ)) := by
    rw [Chebyshev.psi, Chebyshev.psi, Nat.floor_div_eq_div, Nat.floor_natCast]
  rw [hU, hL, Nat.cast_sub hLU]
  unfold chebyshevPsiRemainder
  ring

private lemma psi_Ioc_sub {a b : ℕ} (hab : a ≤ b) :
    (∑ k ∈ Finset.Ioc a b, ArithmeticFunction.vonMangoldt k) =
      Chebyshev.psi (b : ℝ) - Chebyshev.psi (a : ℝ) := by
  have hsub : Finset.Ioc 0 a ⊆ Finset.Ioc 0 b := Finset.Ioc_subset_Ioc_right hab
  have hsdiff : Finset.Ioc 0 b \ Finset.Ioc 0 a = Finset.Ioc a b := by
    ext k
    simp only [Finset.mem_sdiff, Finset.mem_Ioc]
    omega
  have h := Finset.sum_sdiff hsub (f := fun k ↦ ArithmeticFunction.vonMangoldt k)
  rw [hsdiff] at h
  rw [Chebyshev.psi, Chebyshev.psi, Nat.floor_natCast, Nat.floor_natCast]
  linarith

/-- **T107.2 (Boundary-Term Equivalence Between `SubSqrtCofactorGateway` & Pure `Δψ(U_n/d) - Δψ(p_n/d)` Sum)**:
For `(16 : ℝ) ^ (100 : ℝ) ≤ p_n`, `max K_n (p_n / d) = p_n / d` holds across all `2 ≤ d ≤ p_n / K_n` and
at most one boundary divisor `d* = U_n / K_n` (`width O(p_n^{1/100})`) separates the two sums. -/
theorem abs_sub_sqrt_cofactor_sum_sub_chebyshevPsiRemainder_le {n : ℕ}
    (hp : (16 : ℝ) ^ (100 : ℝ) ≤ (nthPrime n : ℝ)) :
    |(∑ d ∈ Finset.Icc 2
          (counterexampleUpper n / Nat.floor ((nthPrime n : ℝ) ^ (51 / 100 : ℝ))),
        ((Chebyshev.psi ((counterexampleUpper n / d : ℕ) : ℝ) -
            Chebyshev.psi
              ((max (Nat.floor ((nthPrime n : ℝ) ^ (51 / 100 : ℝ))) (nthPrime n / d) : ℕ) : ℝ)) -
          (andricaSpan n : ℝ) / (d : ℝ))) -
      (∑ d ∈ Finset.Icc 2
          (nthPrime n / Nat.floor ((nthPrime n : ℝ) ^ (51 / 100 : ℝ))),
        (chebyshevPsiRemainder ((counterexampleUpper n : ℝ) / (d : ℝ)) -
          chebyshevPsiRemainder ((nthPrime n : ℝ) / (d : ℝ))))| ≤
      1000 * (nthPrime n : ℝ) ^ (1 / 25 : ℝ) := by
  set p := nthPrime n
  set U := counterexampleUpper n
  set H := andricaSpan n
  set K := Nat.floor ((p : ℝ) ^ (51 / 100 : ℝ))
  have hp_pos : (0 : ℝ) < (p : ℝ) := lt_of_lt_of_le (by positivity) hp
  have hp1_le : (1 : ℝ) ≤ (p : ℝ) := by
    have h16 : (1 : ℝ) ≤ (16 : ℝ) ^ (100 : ℝ) := Real.one_le_rpow (by norm_num) (by norm_num)
    linarith
  have hp_100 : (16 : ℝ) ≤ (p : ℝ) ^ (1 / 100 : ℝ) := by
    have h1 := Real.rpow_le_rpow (by positivity) hp (by norm_num : (0 : ℝ) ≤ 1 / 100)
    rw [← Real.rpow_mul (by norm_num)] at h1
    norm_num at h1
    exact h1
  have hp_sqrt_ge16 : (16 : ℝ) ≤ Real.sqrt (p : ℝ) := by
    rw [Real.sqrt_eq_rpow]
    have h1 := Real.rpow_le_rpow (by positivity) hp (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rw [← Real.rpow_mul (by norm_num)] at h1
    norm_num at h1
    have h2 : (16 : ℝ) ≤ (16 : ℝ) ^ (50 : ℝ) := by
      simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 16) (by norm_num : (1 : ℝ) ≤ 50)
    linarith
  have hp_51_eq : (p : ℝ) ^ (51 / 100 : ℝ) = (p : ℝ) ^ (1 / 100 : ℝ) * Real.sqrt (p : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hp_pos]
    norm_num
  have hp_51_ge : 16 * Real.sqrt (p : ℝ) ≤ (p : ℝ) ^ (51 / 100 : ℝ) := by
    rw [hp_51_eq]
    exact mul_le_mul_of_nonneg_right hp_100 (Real.sqrt_nonneg _)
  have hH_le_R : (H : ℝ) ≤ 3 * Real.sqrt (p : ℝ) := by
    have hfl : (⌊2 * Real.sqrt (p : ℝ)⌋₊ : ℝ) ≤ 2 * Real.sqrt (p : ℝ) :=
      Nat.floor_le (by positivity)
    have hH_def : (H : ℝ) = 1 + (⌊2 * Real.sqrt (p : ℝ)⌋₊ : ℝ) := by
      unfold H andricaSpan
      push_cast
      rfl
    linarith
  have hH_lt_K : H < K := by
    have hlt_fl : (p : ℝ) ^ (51 / 100 : ℝ) - 1 < (K : ℝ) := by
      have := Nat.lt_floor_add_one ((p : ℝ) ^ (51 / 100 : ℝ))
      linarith
    have hR : (H : ℝ) < (K : ℝ) := by linarith
    exact Nat.cast_lt.mp hR
  have hH_pos : 1 ≤ H := by
    unfold H andricaSpan
    omega
  have hK_pos : 0 < K := by omega
  have hK_pos_R : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK_pos
  have hK_le_rpow : (K : ℝ) ≤ (p : ℝ) ^ (51 / 100 : ℝ) :=
    Nat.floor_le (Real.rpow_nonneg hp_pos.le _)
  have hU_eq : U = p + H := by
    change counterexampleUpper n = nthPrime n + andricaSpan n
    rw [counterexampleUpper_eq]
    unfold andricaSpan
    omega
  have hp_le_U : p ≤ U := by omega
  have hp_div_le_U_div : p / K ≤ U / K := Nat.div_le_div_right hp_le_U
  have hU_div_le : U / K ≤ p / K + 1 := by
    have hp_lt : p < K * (p / K + 1) := Nat.lt_mul_div_succ p hK_pos
    have hU_lt : U < (p / K + 2) * K := by
      have : U < p + K := by omega
      nlinarith
    have hdiv_lt : U / K < p / K + 2 := (Nat.div_lt_iff_lt_mul hK_pos).mpr hU_lt
    omega
  have hp_div_K_ge2 : 2 ≤ p / K := by
    have hp49_ge : (16 : ℝ) ≤ (p : ℝ) ^ (49 / 100 : ℝ) := by
      have h1 := Real.rpow_le_rpow (by positivity) hp (by norm_num : (0 : ℝ) ≤ 49 / 100)
      rw [← Real.rpow_mul (by norm_num)] at h1
      norm_num at h1
      have h2 : (16 : ℝ) ≤ (16 : ℝ) ^ (49 : ℝ) := by
        simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 16) (by norm_num : (1 : ℝ) ≤ 49)
      linarith
    have hp_div_ge : (p : ℝ) ^ (49 / 100 : ℝ) ≤ (p : ℝ) / (K : ℝ) := by
      have h1 : (p : ℝ) / (p : ℝ) ^ (51 / 100 : ℝ) ≤ (p : ℝ) / (K : ℝ) :=
        div_le_div_of_nonneg_left hp_pos.le hK_pos_R hK_le_rpow
      have h2 : (p : ℝ) / (p : ℝ) ^ (51 / 100 : ℝ) = (p : ℝ) ^ (49 / 100 : ℝ) := by
        rw [show (p : ℝ) / (p : ℝ) ^ (51 / 100 : ℝ) =
            (p : ℝ) ^ (1 : ℝ) / (p : ℝ) ^ (51 / 100 : ℝ) by rw [Real.rpow_one],
          ← Real.rpow_sub hp_pos]
        norm_num
      linarith
    have h3K_le_p_R : (3 : ℝ) * (K : ℝ) ≤ (p : ℝ) := by
      have : (3 : ℝ) ≤ (p : ℝ) / (K : ℝ) := by linarith
      exact (le_div_iff₀ hK_pos_R).mp this
    have h3K_le_p : 3 * K ≤ p := by exact_mod_cast h3K_le_p_R
    have h3_le : 3 ≤ p / K := (Nat.le_div_iff_mul_le hK_pos).mpr (by linarith)
    omega
  have hcongr :
      (∑ d ∈ Finset.Icc 2 (p / K),
        ((Chebyshev.psi ((U / d : ℕ) : ℝ) -
            Chebyshev.psi ((max K (p / d) : ℕ) : ℝ)) -
          (H : ℝ) / (d : ℝ))) =
      (∑ d ∈ Finset.Icc 2 (p / K),
        (chebyshevPsiRemainder ((U : ℝ) / (d : ℝ)) -
          chebyshevPsiRemainder ((p : ℝ) / (d : ℝ)))) := by
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    rw [Finset.mem_Icc] at hd
    have hd_pos : 0 < d := by omega
    have hK_le_pd : K ≤ p / d := by
      have hdK : d * K ≤ p := (Nat.le_div_iff_mul_le hK_pos).mp hd.2
      exact (Nat.le_div_iff_mul_le hd_pos).mpr (by linarith)
    rw [max_eq_right hK_le_pd]
    have hdiff := psi_div_natCast_sub_eq_chebyshevPsiRemainder_diff (by omega : 1 ≤ d) hp_le_U
    rw [show U - p = H from by omega] at hdiff
    exact hdiff
  have hsplit : U / K = p / K ∨ U / K = p / K + 1 := by omega
  rcases hsplit with heq | hsucc
  · rw [heq, hcongr, sub_self, abs_zero]
    positivity
  · set dstar := p / K + 1
    have hIcc_eq : Finset.Icc 2 (U / K) = insert dstar (Finset.Icc 2 (p / K)) := by
      rw [hsucc]
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hdstar_not_mem : dstar ∉ Finset.Icc 2 (p / K) := by
      simp only [Finset.mem_Icc, dstar]
      omega
    rw [hIcc_eq, Finset.sum_insert hdstar_not_mem, hcongr, add_sub_cancel_right]
    set M := max K (p / dstar)
    have hdstar_pos : 0 < dstar := by omega
    have hK_le_Ud : K ≤ U / dstar := by
      have h1 : dstar * K ≤ U := by
        rw [← hsucc]
        exact Nat.div_mul_le_self U K
      exact (Nat.le_div_iff_mul_le hdstar_pos).mpr (by linarith)
    have hp_le_Ud : p / dstar ≤ U / dstar := Nat.div_le_div_right hp_le_U
    have hM_le_Ud : M ≤ U / dstar := max_le hK_le_Ud hp_le_Ud
    have hK_le_M : K ≤ M := le_max_left K (p / dstar)
    have hpsi_eq : Chebyshev.psi ((U / dstar : ℕ) : ℝ) - Chebyshev.psi (M : ℝ) =
        ∑ k ∈ Finset.Ioc M (U / dstar), ArithmeticFunction.vonMangoldt k :=
      (psi_Ioc_sub hM_le_Ud).symm
    have hpsi_nonneg : 0 ≤ Chebyshev.psi ((U / dstar : ℕ) : ℝ) - Chebyshev.psi (M : ℝ) := by
      rw [hpsi_eq]
      exact Finset.sum_nonneg fun k _ ↦ ArithmeticFunction.vonMangoldt_nonneg
    have hU_le_2p : U ≤ 2 * p := by
      have hH_le_p : H ≤ p := by
        have hp_le_K : (K : ℝ) ≤ (p : ℝ) := by
          have : (p : ℝ) ^ (51 / 100 : ℝ) ≤ (p : ℝ) := by
            simpa using Real.rpow_le_rpow_of_exponent_le hp1_le (by norm_num : (51 / 100 : ℝ) ≤ 1)
          linarith
        have hK_le_p : K ≤ p := by exact_mod_cast hp_le_K
        omega
      omega
    have hlog_U : Real.log (U : ℝ) ≤ 200 * (p : ℝ) ^ (1 / 100 : ℝ) := by
      have hU_pos : (0 : ℝ) < (U : ℝ) := by exact_mod_cast (by omega : 0 < U)
      have hU_le_R : (U : ℝ) ≤ 2 * (p : ℝ) := by exact_mod_cast hU_le_2p
      have h1 : Real.log (U : ℝ) ≤ Real.log (2 * (p : ℝ)) := Real.log_le_log hU_pos hU_le_R
      have h2 : Real.log (2 * (p : ℝ)) = 100 * Real.log ((2 * (p : ℝ)) ^ (1 / 100 : ℝ)) := by
        rw [Real.log_rpow (by positivity)]
        ring
      have h3 : Real.log ((2 * (p : ℝ)) ^ (1 / 100 : ℝ)) ≤ (2 * (p : ℝ)) ^ (1 / 100 : ℝ) :=
        Real.log_le_self (by positivity)
      have h4 : (2 * (p : ℝ)) ^ (1 / 100 : ℝ) =
          (2 : ℝ) ^ (1 / 100 : ℝ) * (p : ℝ) ^ (1 / 100 : ℝ) :=
        Real.mul_rpow (by norm_num) hp_pos.le
      have h5 : (2 : ℝ) ^ (1 / 100 : ℝ) ≤ 2 := by
        simpa using Real.rpow_le_rpow_of_exponent_le
          (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (1 / 100 : ℝ) ≤ 1)
      nlinarith [Real.rpow_nonneg hp_pos.le (1 / 100 : ℝ)]
    have hdstar_ge : (p : ℝ) ^ (49 / 100 : ℝ) ≤ (dstar : ℝ) := by
      have hp_lt_Kd : p < K * dstar := Nat.lt_mul_div_succ p hK_pos
      have hp_lt_Kd_R : (p : ℝ) < (K : ℝ) * (dstar : ℝ) := by exact_mod_cast hp_lt_Kd
      have h1 : (p : ℝ) / (K : ℝ) < (dstar : ℝ) := (div_lt_iff₀ hK_pos_R).mpr (by linarith)
      have h2 : (p : ℝ) ^ (49 / 100 : ℝ) ≤ (p : ℝ) / (K : ℝ) := by
        have ha : (p : ℝ) / (p : ℝ) ^ (51 / 100 : ℝ) ≤ (p : ℝ) / (K : ℝ) :=
          div_le_div_of_nonneg_left hp_pos.le hK_pos_R hK_le_rpow
        have hb : (p : ℝ) / (p : ℝ) ^ (51 / 100 : ℝ) = (p : ℝ) ^ (49 / 100 : ℝ) := by
          rw [show (p : ℝ) / (p : ℝ) ^ (51 / 100 : ℝ) =
              (p : ℝ) ^ (1 : ℝ) / (p : ℝ) ^ (51 / 100 : ℝ) by rw [Real.rpow_one],
            ← Real.rpow_sub hp_pos]
          norm_num
        linarith
      linarith
    have hH_div_dstar : (H : ℝ) / (dstar : ℝ) ≤ 3 * (p : ℝ) ^ (1 / 100 : ℝ) := by
      have hdstar_pos_R : (0 : ℝ) < (dstar : ℝ) := by exact_mod_cast hdstar_pos
      have hp49_pos : (0 : ℝ) < (p : ℝ) ^ (49 / 100 : ℝ) := Real.rpow_pos_of_pos hp_pos _
      have h1 : (H : ℝ) / (dstar : ℝ) ≤ (3 * Real.sqrt (p : ℝ)) / (p : ℝ) ^ (49 / 100 : ℝ) :=
        div_le_div₀ (by positivity) hH_le_R hp49_pos hdstar_ge
      have h2 : (3 * Real.sqrt (p : ℝ)) / (p : ℝ) ^ (49 / 100 : ℝ) = 3 * (p : ℝ) ^ (1 / 100 : ℝ) := by
        rw [Real.sqrt_eq_rpow, mul_div_assoc, ← Real.rpow_sub hp_pos]
        norm_num
      linarith
    have hcount_le : ((U / dstar - M : ℕ) : ℝ) ≤ (H : ℝ) / (dstar : ℝ) := by
      have hp_lt_Kd : p < K * dstar := Nat.lt_mul_div_succ p hK_pos
      have hmul_le : (U / dstar - K) * dstar ≤ H := by
        have h1 : (U / dstar - K) * dstar = (U / dstar) * dstar - K * dstar :=
          Nat.sub_mul (U / dstar) K dstar
        have h2 : (U / dstar) * dstar ≤ U := Nat.div_mul_le_self U dstar
        omega
      have hsub_le : U / dstar - M ≤ U / dstar - K := Nat.sub_le_sub_left hK_le_M _
      have hmul_le_R : ((U / dstar - M : ℕ) : ℝ) * (dstar : ℝ) ≤ (H : ℝ) := by
        have h_nat : (U / dstar - M) * dstar ≤ H :=
          le_trans (Nat.mul_le_mul_right dstar hsub_le) hmul_le
        exact_mod_cast h_nat
      have hdstar_pos_R : (0 : ℝ) < (dstar : ℝ) := by exact_mod_cast hdstar_pos
      exact (le_div_iff₀ hdstar_pos_R).mpr hmul_le_R
    have hpsi_le : Chebyshev.psi ((U / dstar : ℕ) : ℝ) - Chebyshev.psi (M : ℝ) ≤
        600 * (p : ℝ) ^ (1 / 50 : ℝ) := by
      rw [hpsi_eq]
      have hsum_le :
          (∑ k ∈ Finset.Ioc M (U / dstar), ArithmeticFunction.vonMangoldt k) ≤
            ∑ _k ∈ Finset.Ioc M (U / dstar), Real.log (U : ℝ) := by
        refine Finset.sum_le_sum fun k hk ↦ ?_
        rw [Finset.mem_Ioc] at hk
        have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
        have hk_le_U : (k : ℝ) ≤ (U : ℝ) := by
          have : k ≤ U := le_trans hk.2 (Nat.div_le_self U dstar)
          exact_mod_cast this
        exact le_trans ArithmeticFunction.vonMangoldt_le_log (Real.log_le_log hk_pos hk_le_U)
      rw [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul] at hsum_le
      have h1 : ((U / dstar - M : ℕ) : ℝ) * Real.log (U : ℝ) ≤
          (3 * (p : ℝ) ^ (1 / 100 : ℝ)) * (200 * (p : ℝ) ^ (1 / 100 : ℝ)) := by
        refine mul_le_mul (le_trans hcount_le hH_div_dstar) hlog_U ?_ (by positivity)
        have h_nonneg : (0 : ℝ) ≤ ((U / dstar - M : ℕ) : ℝ) := Nat.cast_nonneg _
        -- wait: Real.log (U : ℝ) ≥ 0 since 1 ≤ U
        exact Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ U))
      have h2 : (3 * (p : ℝ) ^ (1 / 100 : ℝ)) * (200 * (p : ℝ) ^ (1 / 100 : ℝ)) =
          600 * (p : ℝ) ^ (1 / 50 : ℝ) := by
        rw [show (3 * (p : ℝ) ^ (1 / 100 : ℝ)) * (200 * (p : ℝ) ^ (1 / 100 : ℝ)) =
            600 * ((p : ℝ) ^ (1 / 100 : ℝ) * (p : ℝ) ^ (1 / 100 : ℝ)) by ring,
          ← Real.rpow_add hp_pos]
        norm_num
      linarith
    have hp_100_le_25 : (p : ℝ) ^ (1 / 100 : ℝ) ≤ (p : ℝ) ^ (1 / 25 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hp1_le (by norm_num)
    have hp_50_le_25 : (p : ℝ) ^ (1 / 50 : ℝ) ≤ (p : ℝ) ^ (1 / 25 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hp1_le (by norm_num)
    have hH_div_nonneg : 0 ≤ (H : ℝ) / (dstar : ℝ) := by positivity
    rw [abs_le]
    constructor <;> linarith

/-- **T107.3 (Endgame Gateway `3P''` — 100%-GRH-Free, 100%-Floor-Free Real Chebyshev Remainder Gateway)**:
Unconditionally reduces `AndricaAt n` to a pure `(9 / 10) * H` bound on the real-argument Chebyshev remainder
sum `∑_{d=2}^{p_n / ⌊p_n^{51/100}⌋} (Δψ(U_n / d) - Δψ(p_n / d))`, with zero floors, zero `max` clipping,
zero `F_Λ` error term, and polynomial width `≥ 2 p_n^{1/100}` on every summand. -/
theorem exists_unconditional_floorFree_chebyshevRemainder_gateway :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      (∑ d ∈ Finset.Icc 2
          (nthPrime n / Nat.floor ((nthPrime n : ℝ) ^ (51 / 100 : ℝ))),
        (chebyshevPsiRemainder ((counterexampleUpper n : ℝ) / (d : ℝ)) -
          chebyshevPsiRemainder ((nthPrime n : ℝ) / (d : ℝ)))) ≤
        (9 / 10 : ℝ) * (andricaSpan n : ℝ) →
      AndricaAt n := by
  obtain ⟨N₁, hN₁⟩ := exists_unconditional_sub_sqrt_cofactor_gateway
  have hp_atTop : Filter.Tendsto (fun n : ℕ ↦ (nthPrime n : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop.comp
      (Nat.nth_strictMono Nat.infinite_setOfPred_prime).tendsto_atTop
  have hrpow_atTop : Filter.Tendsto (fun n : ℕ ↦ (nthPrime n : ℝ) ^ (23 / 50 : ℝ))
      Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 23 / 50)).comp hp_atTop
  have hev : ∀ᶠ n in Filter.atTop,
      (16 : ℝ) ^ (100 : ℝ) ≤ (nthPrime n : ℝ) ∧
        (10000 : ℝ) ≤ (nthPrime n : ℝ) ^ (23 / 50 : ℝ) :=
    (hp_atTop.eventually_ge_atTop ((16 : ℝ) ^ (100 : ℝ))).and
      (hrpow_atTop.eventually_ge_atTop 10000)
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N₂, hN₂⟩ := hev
  refine ⟨max N₁ N₂, fun n hn hrem ↦ ?_⟩
  rcases hN₂ n (le_trans (le_max_right N₁ N₂) hn) with ⟨hp16, hp23⟩
  have hp_pos : (0 : ℝ) < (nthPrime n : ℝ) := lt_of_lt_of_le (by positivity) hp16
  have hH_gt : 2 * Real.sqrt (nthPrime n : ℝ) < (andricaSpan n : ℝ) := by
    have h1 : 2 * Real.sqrt (nthPrime n : ℝ) < (⌊2 * Real.sqrt (nthPrime n : ℝ)⌋₊ : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    have h2 : (andricaSpan n : ℝ) = (⌊2 * Real.sqrt (nthPrime n : ℝ)⌋₊ : ℝ) + 1 := by
      unfold andricaSpan
      push_cast
      ring
    linarith
  have h1000_le : 1000 * (nthPrime n : ℝ) ^ (1 / 25 : ℝ) ≤ (1 / 20 : ℝ) * (andricaSpan n : ℝ) := by
    have h_mul : 10000 * (nthPrime n : ℝ) ^ (1 / 25 : ℝ) ≤
        (nthPrime n : ℝ) ^ (23 / 50 : ℝ) * (nthPrime n : ℝ) ^ (1 / 25 : ℝ) :=
      mul_le_mul_of_nonneg_right hp23 (Real.rpow_nonneg hp_pos.le _)
    have h_exp : (nthPrime n : ℝ) ^ (23 / 50 : ℝ) * (nthPrime n : ℝ) ^ (1 / 25 : ℝ) =
        Real.sqrt (nthPrime n : ℝ) := by
      rw [← Real.rpow_add hp_pos, Real.sqrt_eq_rpow]
      norm_num
    linarith
  have habs := abs_sub_sqrt_cofactor_sum_sub_chebyshevPsiRemainder_le hp16
  have hsub_le :
      (∑ d ∈ Finset.Icc 2
          (counterexampleUpper n / Nat.floor ((nthPrime n : ℝ) ^ (51 / 100 : ℝ))),
        ((Chebyshev.psi ((counterexampleUpper n / d : ℕ) : ℝ) -
            Chebyshev.psi
              ((max (Nat.floor ((nthPrime n : ℝ) ^ (51 / 100 : ℝ))) (nthPrime n / d) : ℕ) : ℝ)) -
          (andricaSpan n : ℝ) / (d : ℝ))) ≤
        (19 / 20 : ℝ) * (andricaSpan n : ℝ) := by
    have hle := (abs_le.mp habs).2
    linarith
  exact hN₁ n (le_trans (le_max_left N₁ N₂) hn) hsub_le

end Andrica
