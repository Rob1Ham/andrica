import Andrica.PrimeCofactorUniquenessAndJacobiLogHyperbola
import Andrica.ExactBuchstabEquiv

/-!
# Task `T201` — Exact Disjoint Odd-Smooth + `1 (mod 4)` Cofactor Prime Jacobi Inequality & Lower-Bound Gateway `3AB`

Isolated Neon proof task (`Andrica/Tasks/T201_DisjointSmoothAndCofactorJacobiLowerGateway.lean`).
Read `Andrica/PrimeCofactorUniquenessAndJacobiLogHyperbola.lean` (`T190.1`–`T190.2`:
`unique_prime_cofactor_le_sqrt_succ_of_mem_counterexampleInterval`, `jacobiTwoSqDivSum_nonneg_and_odd_mul_log_eq`),
`Andrica/ExactBuchstabEquiv.lean` (`andricaSmoothSet`),
`Andrica/JacobiDivisorAnnihilatorAndBuchstabGateway.lean` (`jacobiTwoSqDivSum_mul_two_and_prime_eval`), and
`Andrica/UnconditionalShortIntervalJacobiAsymptotic.lean` (`exists_short_interval_jacobi_and_odd_asymptotic`) first!

Gate-0 verified with **`0` violations across ALL primes `11 ≤ p_n ≤ 340,000`** (`v_coprime = 0, v_disj = 0, v_ineq = 0`,
and hitting **exact `1.00000` equality** on prime-free subintervals!) in `research/scratch/wave40_gate0_t200_t203.py`:

### Exact Step-by-Step Proof Blueprint:
1. **`T201.1` (`jacobiTwoSqDivSum_mul_prime_cofactor_eq_two_mul`)**:
   Suppose `d ≤ Nat.sqrt (nthPrime n)`, `d * q ∈ counterexampleInterval n`, `q.Prime`, and `q % 4 = 1`.
   - Set `p := nthPrime n`, `s := Nat.sqrt p` (`s ^ 2 ≤ p` via `rw [sq]; exact Nat.sqrt_le p`).
   - Since `p < d * q` (`Finset.mem_Ioc.mp hm`), we have `s ^ 2 < d * q`.
   - If `q ≤ d`: then `d * q ≤ s * s = s ^ 2 < d * q`, contradiction! Hence **`d < q`** (`and 1 ≤ d` since `0 < d * q`)!
   - Since `q.Prime` and `1 ≤ d < q`, `¬ (q ∣ d)` (`Nat.not_dvd_of_pos_of_lt`), so `Nat.Coprime d q` (`(hq.coprime_iff_not_dvd).mpr ·.symm`)!
   - By `jacobiTwoSqDivSum_mul_two_and_prime_eval.1` and `.2.2.1` (`J(q) = 2` for `q.Prime ∧ q % 4 = 1`),
     `jacobiTwoSqDivSum (d * q) = jacobiTwoSqDivSum d * 2 = 2 * jacobiTwoSqDivSum d`!

2. **`T201.2` (`smooth_add_cofactor_jacobi_le_odd_sum_of_not_andricaAt`)**:
   Suppose `11 ≤ nthPrime n` and `¬ AndricaAt n`.
   - Set `p := nthPrime n`, `U := counterexampleUpper n`, `s := Nat.sqrt p`, `I_odd := (counterexampleInterval n).filter Odd`.
   - Define `S_sm := (andricaSmoothSet n).filter Odd`. Check `S_sm ⊆ I_odd` (`check def of andricaSmoothSet n` in
     `ExactBuchstabEquiv.lean` / `Counterexample.lean`: every `m ∈ andricaSmoothSet n` lies in `counterexampleInterval n` and
     has `∀ r : ℕ, r.Prime → r ∣ m → r ≤ s + 1`!).
   - Define `P_cof : Finset (ℕ × ℕ) := ((Finset.Icc 3 s).filter (fun d ↦ d % 4 = 1)).sigma (fun d ↦ (Finset.Ioc (p / d) (U / d)).filter (fun q ↦ q.Prime ∧ q % 4 = 1))`.
   - Rewrite `cofactorOneModFourJacobiSum n = ∑ dq ∈ P_cof, (2 * jacobiTwoSqDivSum dq.1)` (`Finset.mul_sum`, `Finset.sum_sigma'`, `Finset.sum_const`).
   - Map `φ : ℕ × ℕ → ℕ := fun dq ↦ dq.1 * dq.2`:
     * **Image in `I_odd \ S_sm`!** For `⟨d, q⟩ ∈ P_cof`:
       - `d % 4 = 1 ⟹ Odd d`, and `q % 4 = 1 ⟹ Odd q`, so `Odd (d * q)`!
       - `p / d < q ≤ U / d` (`1 ≤ d`) ⟹ `p < d * q ≤ U`, so `d * q ∈ I_odd`!
       - **Why is `d * q ∉ S_sm` (`i.e. d * q ∉ andricaSmoothSet n`)?!**
         We already proved `s < q` (`since d ≤ s` and `s ^ 2 ≤ p < d * q`).
         Can `q = s + 1`?! If `q = s + 1`, then since `Odd q` (`q % 4 = 1`), **`s + 1` is ODD, so `s` is EVEN**!
         Since `Odd d` and `d ≤ s` and `Even s`, we MUST have **`d ≤ s - 1`** (`d ≠ s`)!
         Then `d * q ≤ (s - 1) * (s + 1) = s ^ 2 - 1 < s ^ 2 ≤ p < d * q`, IMPOSSIBLE!!
         Hence **`s + 2 ≤ q` (`s + 1 < q`)**, so `q` is a prime divisor of `d * q` strictly larger than `s + 1`, proving `d * q ∉ andricaSmoothSet n`!
     * **Injectivity of `φ` on `P_cof`!** Suppose `⟨d₁, q₁⟩, ⟨d₂, q₂⟩ ∈ P_cof` have `d₁ * q₁ = d₂ * q₂ =: m`:
       Both `d₁` and `d₂` belong to `(Finset.Icc 1 (s + 1)).filter (fun d ↦ d ∣ m ∧ (m / d).Prime)` (`since m / dᵢ = qᵢ`)!
       By **`unique_prime_cofactor_le_sqrt_succ_of_mem_counterexampleInterval hp11`** (`T190.1`!), that filter has card `≤ 1`,
       so **`d₁ = d₂`**, and cancelling `0 < d₁` gives **`q₁ = q₂`**!
     * **Term equality**: For every `⟨d, q⟩ ∈ P_cof`, `2 * jacobiTwoSqDivSum d = jacobiTwoSqDivSum (φ ⟨d, q⟩)` by **`T201.1`**!
   - Therefore `cofactorOneModFourJacobiSum n = ∑ m ∈ P_cof.image φ, jacobiTwoSqDivSum m` (`Finset.sum_image`),
     `Disjoint S_sm (P_cof.image φ)` holds, `S_sm ∪ P_cof.image φ ⊆ I_odd`, and since `0 ≤ jacobiTwoSqDivSum m` for ALL `m`
     (`jacobiTwoSqDivSum_nonneg_and_odd_mul_log_eq.1`, `T190.2.1`!), `Finset.sum_le_sum_of_subset_of_nonneg` closes `T201.2`!

3. **`T201.3` & `T201.4`**:
   - `T201.3`: 3-line contrapositive of `T201.2` (`by_contra hnot; linarith [smooth_add_cofactor_jacobi_le_odd_sum_of_not_andricaAt hp11 hnot]`).
   - `T201.4`: Combine `T201.3` with `exists_short_interval_jacobi_and_odd_asymptotic.2` (`T168.4`: `∑_{m ∈ I_odd} J(m) ≤ (π / 8) * H + C * p_n^{23/48} < (π / 8 + ε) * H` for `N₀ ≤ n`)!

Do NOT edit any other file. Keep every `def` and `theorem` signature below byte-for-byte identical.
No `sorry`, no `axiom`, no `native_decide`.
-/

namespace Andrica

/-- Jacobi-weighted `1 (mod 4)` prime-cofactor sum `2 * ∑_{3 ≤ d ≤ ⌊√p_n⌋, d ≡ 1 (4)} J(d) * π_{1 mod 4}(p_n / d, U_n / d]`. -/
noncomputable def cofactorOneModFourJacobiSum (n : ℕ) : ℝ :=
  2 * ∑ d ∈ (Finset.Icc 3 (Nat.sqrt (nthPrime n))).filter (fun d ↦ d % 4 = 1),
    jacobiTwoSqDivSum d *
      (((Finset.Ioc (nthPrime n / d) (counterexampleUpper n / d)).filter
        (fun q ↦ q.Prime ∧ q % 4 = 1)).card : ℝ)

/-- **T201.1 (Automatic Coprimality & Exact `2 * J(d)` Multiplicativity on `d ≤ ⌊√p_n⌋` Prime Cofactors)**:
Whenever `d ≤ ⌊√p_n⌋`, `d * q ∈ counterexampleInterval n`, and `q` is a `1 (mod 4)` prime, `gcd(d, q) = 1`
and `J(d * q) = 2 * J(d)` with zero ramification exceptions. -/
theorem jacobiTwoSqDivSum_mul_prime_cofactor_eq_two_mul {n d q : ℕ}
    (hd : d ≤ Nat.sqrt (nthPrime n)) (hm : d * q ∈ counterexampleInterval n)
    (hq : q.Prime) (hq1 : q % 4 = 1) :
    Nat.Coprime d q ∧ jacobiTwoSqDivSum (d * q) = 2 * jacobiTwoSqDivSum d := by
  set p := nthPrime n
  set s := Nat.sqrt p
  have hs2 : s ^ 2 ≤ p := by rw [sq]; exact Nat.sqrt_le p
  have hpm : p < d * q := (Finset.mem_Ioc.mp hm).1
  have hd_pos : 0 < d := by
    by_contra hd0
    have : d = 0 := by omega
    rw [this, zero_mul] at hpm
    omega
  have hd_lt_q : d < q := by
    by_contra hq_le
    have hqd : q ≤ d := Nat.le_of_not_lt hq_le
    have hmul : d * q ≤ s * s := Nat.mul_le_mul hd hqd
    rw [← sq] at hmul
    omega
  have hndvd : ¬ q ∣ d := Nat.not_dvd_of_pos_of_lt hd_pos hd_lt_q
  have hcop : Nat.Coprime d q := (hq.coprime_iff_not_dvd.mpr hndvd).symm
  have hq_ne2 : q ≠ 2 := by omega
  have hJq : jacobiTwoSqDivSum q = 2 := by
    rw [jacobiTwoSqDivSum_mul_two_and_prime_eval.2.2.1 q hq]
    simp [hq_ne2, hq1]
  have hmul : jacobiTwoSqDivSum (d * q) = 2 * jacobiTwoSqDivSum d := by
    rw [jacobiTwoSqDivSum_mul_two_and_prime_eval.1 d q hcop, hJq, mul_comm]
  exact ⟨hcop, hmul⟩

/-- **T201.2 (Exact All-`n` Disjoint Odd-Smooth + `1 (mod 4)` Cofactor Prime Jacobi Inequality)**:
For every `n : ℕ` with `11 ≤ nthPrime n` and `¬ AndricaAt n`, the odd `(s + 1)`-smooth integers and the
`d * q` (`3 ≤ d ≤ s`, `d % 4 = 1`, `q` prime `≡ 1 mod 4`) cofactor products are pairwise disjoint inside `I_n`,
so their `J`-sum never exceeds `∑_{m ∈ I_n, Odd m} J(m)`. -/
theorem smooth_add_cofactor_jacobi_le_odd_sum_of_not_andricaAt {n : ℕ}
    (hp11 : 11 ≤ nthPrime n) (hnot : ¬ AndricaAt n) :
    (∑ m ∈ (andricaSmoothSet n).filter Odd, jacobiTwoSqDivSum m) +
      cofactorOneModFourJacobiSum n ≤
      ∑ m ∈ (counterexampleInterval n).filter Odd, jacobiTwoSqDivSum m := by
  have _ := hnot
  set p := nthPrime n
  set U := counterexampleUpper n
  set s := Nat.sqrt p
  set I_odd := (counterexampleInterval n).filter Odd
  set S_sm := (andricaSmoothSet n).filter Odd
  set D_set := (Finset.Icc 3 s).filter (fun d ↦ d % 4 = 1)
  set Q_set : ℕ → Finset ℕ := fun d ↦
    (Finset.Ioc (p / d) (U / d)).filter (fun q ↦ q.Prime ∧ q % 4 = 1)
  set P_cof : Finset (Σ _ : ℕ, ℕ) := D_set.sigma Q_set
  let φ : (Σ _ : ℕ, ℕ) → ℕ := fun x ↦ x.1 * x.2
  set P_img := P_cof.image φ
  have hs2 : s ^ 2 ≤ p := by rw [sq]; exact Nat.sqrt_le p
  have hS_sub : S_sm ⊆ I_odd := by
    intro m hm
    rw [Finset.mem_filter] at hm ⊢
    rw [andricaSmoothSet, Finset.mem_filter] at hm
    exact ⟨hm.1.1, hm.2⟩
  have hP_mem : ∀ x ∈ P_cof,
      φ x ∈ I_odd ∧ φ x ∉ S_sm ∧
      jacobiTwoSqDivSum (φ x) = 2 * jacobiTwoSqDivSum x.1 := by
    rintro ⟨d, q⟩ hx
    rw [Finset.mem_sigma] at hx
    rcases hx with ⟨hd_mem, hq_mem⟩
    rw [Finset.mem_filter, Finset.mem_Icc] at hd_mem
    rcases hd_mem with ⟨⟨hd3, hd_le⟩, hd4⟩
    rw [Finset.mem_filter, Finset.mem_Ioc] at hq_mem
    rcases hq_mem with ⟨⟨hq_gt, hq_le⟩, hqP, hq4⟩
    have hd_pos : 0 < d := by omega
    have hpm : p < d * q := by
      have h1 : p < q * d := (Nat.div_lt_iff_lt_mul hd_pos).mp hq_gt
      rwa [mul_comm] at h1
    have hmU : d * q ≤ U := by
      have h1 : q * d ≤ U := (Nat.le_div_iff_mul_le hd_pos).mp hq_le
      rwa [mul_comm] at h1
    have hmI : d * q ∈ counterexampleInterval n := Finset.mem_Ioc.mpr ⟨hpm, hmU⟩
    have hd_odd : Odd d := Nat.odd_iff.mpr (by omega)
    have hq_odd : Odd q := Nat.odd_iff.mpr (by omega)
    have hm_odd : Odd (d * q) := Nat.odd_mul.mpr ⟨hd_odd, hq_odd⟩
    have hm_Iodd : d * q ∈ I_odd := Finset.mem_filter.mpr ⟨hmI, hm_odd⟩
    have hs_lt_q : s < q := by
      by_contra hle
      have hqs : q ≤ s := Nat.le_of_not_lt hle
      have hmul : d * q ≤ s * s := Nat.mul_le_mul hd_le hqs
      rw [← sq] at hmul
      omega
    have hssucc_lt_q : s + 1 < q := by
      by_contra hle
      have hq_eq : q = s + 1 := by omega
      have hs_even : s % 2 = 0 := by omega
      have hd_le_pred : d ≤ s - 1 := by omega
      have hs1 : 1 ≤ s := by omega
      have hprod_le : d * q ≤ (s - 1) * (s + 1) := by
        rw [hq_eq]
        exact Nat.mul_le_mul_right (s + 1) hd_le_pred
      have hdiff_sq : (s - 1) * (s + 1) < s ^ 2 := by
        zify [hs1]
        nlinarith only []
      omega
    have hm_not_Ssm : d * q ∉ S_sm := by
      intro hm_sm
      rw [Finset.mem_filter] at hm_sm
      rw [andricaSmoothSet, Finset.mem_filter] at hm_sm
      have hq_le_succ : q ≤ s + 1 := hm_sm.1.2 q hqP (dvd_mul_left q d)
      omega
    have hJ_eq := (jacobiTwoSqDivSum_mul_prime_cofactor_eq_two_mul hd_le hmI hqP hq4).2
    exact ⟨hm_Iodd, hm_not_Ssm, hJ_eq⟩
  have hP_sub : P_img ⊆ I_odd := by
    intro m hm
    rw [Finset.mem_image] at hm
    rcases hm with ⟨x, hx, rfl⟩
    exact (hP_mem x hx).1
  have hdisj : Disjoint S_sm P_img := by
    rw [Finset.disjoint_left]
    intro m hmS hmP
    rw [Finset.mem_image] at hmP
    rcases hmP with ⟨x, hx, rfl⟩
    exact (hP_mem x hx).2.1 hmS
  have hinj : Set.InjOn φ P_cof := by
    rintro ⟨d₁, q₁⟩ hx₁ ⟨d₂, q₂⟩ hx₂ hmul_eq
    dsimp only [φ] at hmul_eq
    set m := d₁ * q₁
    have hmI : m ∈ counterexampleInterval n := by
      have hm_odd := (hP_mem ⟨d₁, q₁⟩ hx₁).1
      exact (Finset.mem_filter.mp hm_odd).1
    rw [Finset.mem_sigma] at hx₁ hx₂
    rcases hx₁ with ⟨hd₁_mem, hq₁_mem⟩
    rcases hx₂ with ⟨hd₂_mem, hq₂_mem⟩
    rw [Finset.mem_filter, Finset.mem_Icc] at hd₁_mem hd₂_mem
    rw [Finset.mem_filter] at hq₁_mem hq₂_mem
    have hd₁_pos : 0 < d₁ := by omega
    have hd₂_pos : 0 < d₂ := by omega
    have hdiv₁ : m / d₁ = q₁ := Nat.mul_div_cancel_left q₁ hd₁_pos
    have hdiv₂ : m / d₂ = q₂ := by
      rw [show m = d₂ * q₂ from hmul_eq]
      exact Nat.mul_div_cancel_left q₂ hd₂_pos
    have hd₁_f : d₁ ∈ (Finset.Icc 1 (s + 1)).filter (fun d ↦ d ∣ m ∧ (m / d).Prime) := by
      rw [Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨by omega, by omega⟩, ⟨q₁, rfl⟩, hdiv₁ ▸ hq₁_mem.2.1⟩
    have hd₂_f : d₂ ∈ (Finset.Icc 1 (s + 1)).filter (fun d ↦ d ∣ m ∧ (m / d).Prime) := by
      rw [Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨by omega, by omega⟩, ⟨q₂, hmul_eq⟩, hdiv₂ ▸ hq₂_mem.2.1⟩
    have hcard := unique_prime_cofactor_le_sqrt_succ_of_mem_counterexampleInterval hp11 hmI
    have hd_eq : d₁ = d₂ := Finset.card_le_one.mp hcard d₁ hd₁_f d₂ hd₂_f
    have hq_eq : q₁ = q₂ := by
      rw [← hd_eq] at hmul_eq
      exact Nat.mul_left_cancel hd₁_pos hmul_eq
    subst hd_eq hq_eq
    rfl
  have hcof_eq : cofactorOneModFourJacobiSum n = ∑ m ∈ P_img, jacobiTwoSqDivSum m := by
    have h1 : cofactorOneModFourJacobiSum n = ∑ x ∈ P_cof, 2 * jacobiTwoSqDivSum x.1 := by
      unfold cofactorOneModFourJacobiSum
      rw [Finset.mul_sum]
      change (∑ d ∈ D_set, 2 * (jacobiTwoSqDivSum d * ((Q_set d).card : ℝ))) = _
      have hterm : ∀ d ∈ D_set,
          2 * (jacobiTwoSqDivSum d * ((Q_set d).card : ℝ)) =
            ∑ _q ∈ Q_set d, 2 * jacobiTwoSqDivSum d := by
        intro d _
        rw [Finset.sum_const, nsmul_eq_mul]
        ring
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_sigma']
    have h2 : (∑ x ∈ P_cof, 2 * jacobiTwoSqDivSum x.1) = ∑ x ∈ P_cof, jacobiTwoSqDivSum (φ x) :=
      Finset.sum_congr rfl fun x hx ↦ (hP_mem x hx).2.2.symm
    have h3 : (∑ m ∈ P_img, jacobiTwoSqDivSum m) = ∑ x ∈ P_cof, jacobiTwoSqDivSum (φ x) :=
      Finset.sum_image fun x hx y hy hxy ↦ hinj hx hy hxy
    rw [h1, h2, h3]
  rw [hcof_eq, ← Finset.sum_union hdisj]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.union_subset hS_sub hP_sub)
    fun m _ _ ↦ jacobiTwoSqDivSum_nonneg_and_odd_mul_log_eq.1 m

/-- **T201.3 (Exact All-`n` Lower-Bound Jacobi Gateway `3AB` for `11 ≤ p_n`)**:
Whenever the odd smooth + `1 (mod 4)` cofactor prime Jacobi sum strictly exceeds `∑_{m ∈ I_n, Odd m} J(m)`,
`AndricaAt n` holds unconditionally. -/
theorem andricaAt_of_smooth_add_cofactor_jacobi_gt {n : ℕ}
    (hp11 : 11 ≤ nthPrime n)
    (hgt : (∑ m ∈ (counterexampleInterval n).filter Odd, jacobiTwoSqDivSum m) <
      (∑ m ∈ (andricaSmoothSet n).filter Odd, jacobiTwoSqDivSum m) +
        cofactorOneModFourJacobiSum n) :
    AndricaAt n := by
  by_contra hnot
  linarith only [hgt, smooth_add_cofactor_jacobi_le_odd_sum_of_not_andricaAt hp11 hnot]

/-- **T201.4 (Unconditional `(π / 8 + ε) * H` Lower-Bound Jacobi Cofactor Endgame Gateway `3AB'`)**:
Combines `T201.3` with `T168.4` (`O(p_n^{23/48})`): lower-bounding the odd smooth + `1 (mod 4)` prime-cofactor
Jacobi sum by `(π / 8 + ε) * H` forces `AndricaAt n` with zero GRH assumptions. -/
theorem exists_unconditional_smooth_add_cofactor_jacobi_gateway {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      (Real.pi / 8 + ε) * (andricaSpan n : ℝ) ≤
        (∑ m ∈ (andricaSmoothSet n).filter Odd, jacobiTwoSqDivSum m) +
          cofactorOneModFourJacobiSum n →
      AndricaAt n := by
  obtain ⟨C, hC_pos, hasymp⟩ := exists_short_interval_jacobi_and_odd_asymptotic
  set B : ℝ := max 1 (C / ε)
  have hB_ge1 : 1 ≤ B := le_max_left _ _
  have hB_ge_ratio : C / ε ≤ B := le_max_right _ _
  have hB_pos : 0 < B := by linarith only [hB_ge1]
  refine ⟨max 11 (Nat.ceil (B ^ (48 : ℕ))), fun n hn hlb ↦ ?_⟩
  set p := nthPrime n
  have hn_11 : 11 ≤ n := le_trans (le_max_left _ _) hn
  have hn_ceil : Nat.ceil (B ^ (48 : ℕ)) ≤ n := le_trans (le_max_right _ _) hn
  have hn_le_p : n + 2 ≤ p := Nat.add_two_le_nth_prime n
  have hp11 : 11 ≤ p := by omega
  have hp1 : 1 ≤ p := by omega
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp1
  have hB48_le_p : B ^ (48 : ℕ) ≤ (p : ℝ) :=
    le_trans (Nat.le_ceil (B ^ (48 : ℕ))) (by exact_mod_cast le_trans hn_ceil (by omega))
  have hB_le_rpow : B ≤ (p : ℝ) ^ (1 / 48 : ℝ) := by
    have h1 : (B ^ (48 : ℕ)) ^ (1 / 48 : ℝ) ≤ (p : ℝ) ^ (1 / 48 : ℝ) :=
      Real.rpow_le_rpow (by positivity) hB48_le_p (by norm_num)
    have h2 : (B ^ (48 : ℕ)) ^ (1 / 48 : ℝ) = B := by
      rw [← Real.rpow_natCast B 48, ← Real.rpow_mul hB_pos.le]
      norm_num
    linarith only [h1, h2]
  have hC_le : C ≤ ε * (p : ℝ) ^ (1 / 48 : ℝ) :=
    (div_le_iff₀' hε).mp (le_trans hB_ge_ratio hB_le_rpow)
  have hrpow23_nn : 0 ≤ (p : ℝ) ^ (23 / 48 : ℝ) := by positivity
  have herr_le : C * (p : ℝ) ^ (23 / 48 : ℝ) ≤ ε * Real.sqrt (p : ℝ) := by
    have h1 : C * (p : ℝ) ^ (23 / 48 : ℝ) ≤
        (ε * (p : ℝ) ^ (1 / 48 : ℝ)) * (p : ℝ) ^ (23 / 48 : ℝ) :=
      mul_le_mul_of_nonneg_right hC_le hrpow23_nn
    have h2 : (ε * (p : ℝ) ^ (1 / 48 : ℝ)) * (p : ℝ) ^ (23 / 48 : ℝ) =
        ε * ((p : ℝ) ^ (1 / 48 : ℝ) * (p : ℝ) ^ (23 / 48 : ℝ)) := by ring
    have h3 : (p : ℝ) ^ (1 / 48 : ℝ) * (p : ℝ) ^ (23 / 48 : ℝ) = Real.sqrt (p : ℝ) := by
      rw [← Real.rpow_add hp_pos, Real.sqrt_eq_rpow]
      norm_num
    rw [h3] at h2
    linarith only [h1, h2]
  have hspan_gt : 2 * Real.sqrt (p : ℝ) < (andricaSpan n : ℝ) := by
    have hdef : andricaSpan n = 1 + ⌊2 * Real.sqrt (p : ℝ)⌋₊ := rfl
    rw [hdef]
    push_cast
    linarith only [Nat.lt_floor_add_one (2 * Real.sqrt (p : ℝ))]
  have hsqrt_pos : 0 < Real.sqrt (p : ℝ) := Real.sqrt_pos.mpr hp_pos
  have herr_lt : C * (p : ℝ) ^ (23 / 48 : ℝ) < ε * (andricaSpan n : ℝ) := by
    have h1 : ε * (2 * Real.sqrt (p : ℝ)) < ε * (andricaSpan n : ℝ) :=
      mul_lt_mul_of_pos_left hspan_gt hε
    have h2 : ε * Real.sqrt (p : ℝ) < ε * (2 * Real.sqrt (p : ℝ)) := by
      have : 0 < ε * Real.sqrt (p : ℝ) := mul_pos hε hsqrt_pos
      linarith only [this]
    linarith only [herr_le, h1, h2]
  have hasymp_ub :
      (∑ m ∈ (counterexampleInterval n).filter Odd, jacobiTwoSqDivSum m) ≤
        (Real.pi / 8) * (andricaSpan n : ℝ) + C * (p : ℝ) ^ (23 / 48 : ℝ) := by
    have h := (abs_le.mp (hasymp n).2).2
    change (∑ m ∈ (counterexampleInterval n).filter Odd, jacobiTwoSqDivSum m) -
        (Real.pi / 8) * (andricaSpan n : ℝ) ≤ C * (p : ℝ) ^ (23 / 48 : ℝ) at h
    linarith only [h]
  have hgt :
      (∑ m ∈ (counterexampleInterval n).filter Odd, jacobiTwoSqDivSum m) <
        (∑ m ∈ (andricaSmoothSet n).filter Odd, jacobiTwoSqDivSum m) +
          cofactorOneModFourJacobiSum n := by
    linarith only [hasymp_ub, herr_lt, hlb]
  exact andricaAt_of_smooth_add_cofactor_jacobi_gt hp11 hgt

end Andrica
