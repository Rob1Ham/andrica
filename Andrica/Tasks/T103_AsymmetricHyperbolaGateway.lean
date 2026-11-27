import Andrica.UnconditionalMertensGateway

/-!
# Task `T103` — Asymmetric `K`-Truncated Hyperbola Identity & Sub-`√p_n` Cofactor Gateway (`3P'`)

Isolated Neon proof task (`Andrica/Tasks/T103_AsymmetricHyperbolaGateway.lean`).
Read `Andrica/SharpCenteredFractionalGateway.lean` (`T85.1`: `counterexample_dirichlet_hyperbola_exact_frac_psi`, lines `24–95`),
`Andrica/DirichletHyperbola.lean` (`sum_log_Ioc_eq_dirichlet_hyperbola_psi`), and
`Andrica/UnconditionalMertensGateway.lean` (`T91`: `sum_log_Ioc_mul_asymmetric_hyperbola`,
`tendsto_sum_vonMangoldt_div_sub_log_neg_eulerMascheroni`, and lines `536–858`) first!

Verified with `0` violations across `2,400` `(p, K)` pairs (including `K > √U_n` and `K > U_n`) in
`research/scratch/wave23_gate0_t103_asym_hyperbola.py`:
1. `andricaVonMangoldtFracSumUpTo` & `andricaVonMangoldtFracSumUpTo_sqrt_eq`: General `K`-cutoff von Mangoldt
   fractional hyperbola sum specializing definitionally to `andricaVonMangoldtFracSum n` at `K = Nat.sqrt U_n`.
2. `sum_log_Ioc_asymmetric_hyperbola_psi`: Exact asymmetric Dirichlet hyperbola identity on `Finset.Ioc L U` for
   **any** `1 ≤ L ≤ U` and **any** split `1 ≤ K` (including `K > √U`, which shrinks the cofactor divisor range from
   `d ≤ √U` down to `d ≤ U / K`!).
3. `counterexample_asymmetric_hyperbola_exact_frac_psi`: Exact fractional-part decomposition on `counterexampleInterval n`
   for any `1 ≤ K ≤ nthPrime n`.
4. `exists_asymmetric_centered_cofactor_gateway_of_frac_littleO` (**Endgame Gateway `3P'`**): Whenever `K n → ∞`,
   `U_n / K n → ∞`, `K n ≤ p_n` eventually, and `|andricaVonMangoldtFracSumUpTo n (K n)| ≤ C * p_n ^ (1/2 - δ)` (`δ > 0`),
   `-γ` and `+γ` still cancel identically via `T91.2` + `T89.1` and `log (K n) + log (U_n / K n) ≤ log U_n` holds with
   zero loss (`K * (U / K) ≤ U`), reducing `AndricaAt n` to the `(19 / 20) * H` centered cofactor inequality over ONLY
   `d ∈ Finset.Icc 2 (U_n / K n)`! When `K n = ⌊p_n ^ θ⌋` with `θ > 1 / 2`, this eliminates **100% of bounded-width
   cofactor intervals** `d ∈ (p_n^{1-θ}, √U_n]`!

Complete Proof Guide:
1. **`sum_log_Ioc_asymmetric_hyperbola_psi`**:
   - Follow `Andrica/DirichletHyperbola.lean` / `T91.1`:
     rewrite `∑ m ∈ Finset.Ioc L U, Real.log (m : ℝ) = ∑ dk ∈ Pairs, ArithmeticFunction.vonMangoldt dk.2` where
     `Pairs := ((Finset.Icc 1 U) ×ˢ (Finset.Icc 2 U)).filter (fun dk : ℕ × ℕ ↦ L < dk.1 * dk.2 ∧ dk.1 * dk.2 ≤ U)`
     (bijection `(m, k) ↦ (m / k, k)` and `(d, k) ↦ ⟨d * k, k⟩`, since `L ≥ 1` implies `L < m`).
   - Partition `Pairs` into `P_le := Pairs.filter (fun dk ↦ dk.2 ≤ K)` and `P_gt := Pairs.filter (fun dk ↦ K < dk.2)`.
   - On `P_le`: fiber over `k ∈ Finset.Icc 2 K`:
     * Notice if `k ≤ U`, `{d ∈ Icc 1 U : L < d * k ∧ d * k ≤ U} = Finset.Ioc (L / k) (U / k)` (via `Nat.div_lt_iff_lt_mul`
       and `Nat.le_div_iff_mul_le`, noting `L / k ≥ 0` so `d ≥ 1` automatically, and `d ≤ U / k ≤ U`), whose cardinality is
       `U / k - L / k` (`since L ≤ U → L / k ≤ U / k`, so `(((U / k - L / k : ℕ) : ℝ)) = ((U / k : ℕ) : ℝ) - ((L / k : ℕ) : ℝ)`).
     * And if `k > U` (when `K > U`), there are NO pairs in `P_le` with `dk.2 = k`, AND `U / k = 0` and `L / k = 0`, so
       `((U / k : ℕ) : ℝ) - ((L / k : ℕ) : ℝ) = 0`!
   - On `P_gt` (`K < dk.2` and `dk.1 * dk.2 ≤ U`):
     * First note `dk.1 * K < dk.1 * dk.2 ≤ U`, so `dk.1 ≤ U / K` (`via Nat.le_div_iff_mul_le hK`)!
     * Conversely, for EVERY `d ∈ Finset.Icc 1 (U / K)`, since `1 ≤ d` and `d ≤ U / K`, we have `d * K ≤ (U / K) * K ≤ U`
       (`Nat.div_mul_le_self`), hence **`K ≤ U / d`** (`via Nat.le_div_iff_mul_le`) AND `L / d ≤ U / d` (`Nat.div_le_div_right hLU`),
       so **`max K (L / d) ≤ U / d`**!
     * Therefore `Chebyshev.psi ((U / d : ℕ) : ℝ) - Chebyshev.psi ((max K (L / d) : ℕ) : ℝ) =
       ∑ k ∈ Finset.Ioc (max K (L / d)) (U / d), ArithmeticFunction.vonMangoldt k` (since `Ioc 0 (max K (L / d)) ⊆ Ioc 0 (U / d)`),
       and `k ∈ Ioc (max K (L / d)) (U / d)` iff `K < k ∧ L < d * k ∧ d * k ≤ U` (noting `K ≥ 1 → k ≥ 2` and `d ≥ 1 → k ≤ U / d ≤ U`)!
2. **`counterexample_asymmetric_hyperbola_exact_frac_psi`**:
   - Apply `T103.1` with `L := p`, `U := counterexampleUpper n` (`1 ≤ p` via `two_le_nthPrime n`, `p ≤ U`, `1 ≤ K`).
   - Since `K ≤ p ≤ U`, `1 ≤ p / K ≤ U / K`, so `Finset.Icc 1 (U / K) = insert 1 (Finset.Icc 2 (U / K))`.
     At `d = 1`, `U / 1 = U` and `max K (p / 1) = max K p = p` (`by max_eq_right hKp`), giving `ψ(U) - ψ(p)`.
   - Expand `∑ k ∈ Finset.Icc 2 K, Λ(k) * ((U / k : ℝ) - (p / k : ℝ))` via `Nat.div_add_mod` identically to lines `57–91`
     of `Andrica/SharpCenteredFractionalGateway.lean`.
3. **`exists_asymmetric_centered_cofactor_gateway_of_frac_littleO`**:
   - Adapt lines `628–857` of `Andrica/UnconditionalMertensGateway.lean`!
   - Use `tendsto_sum_vonMangoldt_div_sub_log_neg_eulerMascheroni` at `ε = 1 / 400` (`D₁`) and `D₀ := max D₁ 400`, so
     for ALL `K' ≥ D₀` and `D' ≥ D₀`:
     `(∑ k ∈ Icc 2 K', Λ(k)/k) + (∑ d ∈ Icc 2 D', 1/d) ≤ Real.log (K' : ℝ) + Real.log (D' : ℝ) - 1 + 1 / 200`!
   - Notice for `K' := K n ≥ D₀ ≥ 1` and `D' := U / K n ≥ D₀ ≥ 1`, `(K' : ℝ) * (D' : ℝ) ≤ (U : ℝ)` (`exact_mod_cast Nat.mul_div_le U K'`),
     so `Real.log (K' : ℝ) + Real.log (D' : ℝ) = Real.log ((K' : ℝ) * (D' : ℝ)) ≤ Real.log (U : ℝ)`!
   - Use `Filter.Eventually` (`Filter.eventually_atTop`) combining:
     (a) `D₀ ≤ K n` (`from hK_top`),
     (b) `D₀ ≤ counterexampleUpper n / K n` (`from hD_top`),
     (c) `K n ≤ nthPrime n` (`from hK_le`),
     (d) `max 100000 ((38400 : ℝ) ^ 4) ≤ (nthPrime n : ℝ)` (`from hp_atTop`),
     (e) `50 * max 1 C ≤ (nthPrime n : ℝ) ^ δ` (`from (Real.tendsto_rpow_atTop hδ).comp hp_atTop`)!
   - From (e), `|andricaVonMangoldtFracSumUpTo n (K n)| ≤ (max 1 C) * p ^ (1 / 2 - δ) ≤ ((1 / 50) * p ^ δ) * p ^ (1 / 2 - δ)
     = (1 / 50) * p ^ (1 / 2) = (1 / 50) * Real.sqrt p ≤ (1 / 100) * H`!
   - Together with `3 * (log U)^2 ≤ (1 / 100) * H`, `5 ≤ (1 / 100) * H`, and `1 / 200 * H` from Mertens+Harmonic,
     `¬ AndricaAt n` + `C_cent ≤ (19 / 20) * H` gives `(1 - 1/200 - 1/100 - 1/100 - 1/100) * H = (193 / 200) * H < (195 / 200) * H`,
     wait: `1 - 1/200 - 3/100 = 193 / 200 = 0.965 > 190 / 200 = 19 / 20 = 0.95`! Contradiction (`H > 0`)!

Do NOT edit any other file. Keep every `def` and `theorem` signature below byte-for-byte identical.
No `sorry`, no `axiom`, no `native_decide`.
-/

namespace Andrica

/-- General `K`-cutoff von Mangoldt fractional hyperbola sum
`F_Λ(n; K) = ∑_{k=2}^K Λ(k) * ((U_n % k) - (p_n % k)) / k`. -/
noncomputable def andricaVonMangoldtFracSumUpTo (n K : ℕ) : ℝ :=
  ∑ k ∈ Finset.Icc 2 K,
    ArithmeticFunction.vonMangoldt k *
      ((((counterexampleUpper n % k : ℕ) : ℝ) - ((nthPrime n % k : ℕ) : ℝ)) / (k : ℝ))

/-- Definitional compatibility of `andricaVonMangoldtFracSumUpTo` at `K = Nat.sqrt (counterexampleUpper n)`. -/
theorem andricaVonMangoldtFracSumUpTo_sqrt_eq (n : ℕ) :
    andricaVonMangoldtFracSumUpTo n (Nat.sqrt (counterexampleUpper n)) =
      andricaVonMangoldtFracSum n :=
  rfl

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

/-- **T103.1 (Exact Asymmetric `K`-Truncated Dirichlet Hyperbola Identity on `Finset.Ioc L U`)**:
For any `1 ≤ L ≤ U` and any split `1 ≤ K` (including `K > √U`), `∑_{m ∈ Ioc L U} log m` equals
`∑_{d=1}^{U/K} (ψ(U/d) - ψ(max K (L/d))) + ∑_{k=2}^K Λ(k) * ((U/k) - (L/k))`. -/
theorem sum_log_Ioc_asymmetric_hyperbola_psi {L U K : ℕ}
    (hL : 1 ≤ L) (hLU : L ≤ U) (hK : 1 ≤ K) :
    (∑ m ∈ Finset.Ioc L U, Real.log (m : ℝ)) =
      (∑ d ∈ Finset.Icc 1 (U / K),
        (Chebyshev.psi ((U / d : ℕ) : ℝ) - Chebyshev.psi ((max K (L / d) : ℕ) : ℝ))) +
      (∑ k ∈ Finset.Icc 2 K,
        ArithmeticFunction.vonMangoldt k * (((U / k : ℕ) : ℝ) - ((L / k : ℕ) : ℝ))) := by
  have hlog_eq :
      (∑ m ∈ Finset.Ioc L U, Real.log (m : ℝ)) =
        ∑ m ∈ Finset.Ioc L U, ∑ k ∈ m.divisors.filter (fun k ↦ 2 ≤ k),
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
  set S0 := (Finset.Ioc L U).sigma (fun m ↦ m.divisors.filter (fun k ↦ 2 ≤ k))
  set Pairs := ((Finset.Icc 1 U) ×ˢ (Finset.Icc 2 U)).filter
    (fun dk : ℕ × ℕ ↦ L < dk.1 * dk.2 ∧ dk.1 * dk.2 ≤ U)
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
      rcases hx with ⟨⟨hLm, hmU⟩, ⟨hk_dvd, _⟩, hk2⟩
      have hk_pos : 0 < x.2 := by omega
      have hmul : (x.1 / x.2) * x.2 = x.1 := Nat.div_mul_cancel hk_dvd
      have hk_le_m : x.2 ≤ x.1 := Nat.le_of_dvd (by omega) hk_dvd
      have hd_pos : 0 < x.1 / x.2 := Nat.div_pos hk_le_m hk_pos
      have hd_le_m : x.1 / x.2 ≤ x.1 := Nat.div_le_self x.1 x.2
      simp only [Pairs, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
      refine ⟨⟨⟨by omega, by omega⟩, ⟨hk2, by omega⟩⟩, ?_, ?_⟩
      · rw [hmul]; exact hLm
      · rw [hmul]; exact hmU
    · simp only [Pairs, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hdk
      rcases hdk with ⟨⟨⟨hd1, _⟩, ⟨hk2, _⟩⟩, hLm, hmU⟩
      simp only [S0, Finset.mem_sigma, Finset.mem_Ioc, Finset.mem_filter, Nat.mem_divisors]
      refine ⟨⟨hLm, hmU⟩, ⟨dvd_mul_left dk.2 dk.1, by omega⟩, hk2⟩
    · simp only [S0, Finset.mem_sigma, Finset.mem_filter, Nat.mem_divisors] at hx
      ext <;> simp [Nat.div_mul_cancel hx.2.1.1]
    · simp only [Pairs, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hdk
      ext <;> simp [Nat.mul_div_cancel _ (by omega : 0 < dk.2)]
  rw [hbij_pairs]
  set P_gt := Pairs.filter (fun dk : ℕ × ℕ ↦ K < dk.2)
  set P_le := Pairs.filter (fun dk : ℕ × ℕ ↦ dk.2 ≤ K)
  have hP_union : Pairs = P_gt ∪ P_le := by
    ext dk
    simp only [Finset.mem_union, P_gt, P_le, Finset.mem_filter]
    constructor
    · intro h
      rcases le_or_gt dk.2 K with hkK | hkK
      · exact Or.inr ⟨h, hkK⟩
      · exact Or.inl ⟨h, hkK⟩
    · rintro (h | h) <;> exact h.1
  have hdisj : Disjoint P_gt P_le := by
    rw [Finset.disjoint_left]
    intro dk h1 h2
    simp only [P_gt, P_le, Finset.mem_filter] at h1 h2
    omega
  rw [hP_union, Finset.sum_union hdisj]
  have hsum_gt : (∑ dk ∈ P_gt, ArithmeticFunction.vonMangoldt dk.2) =
      ∑ d ∈ Finset.Icc 1 (U / K),
        (Chebyshev.psi ((U / d : ℕ) : ℝ) - Chebyshev.psi ((max K (L / d) : ℕ) : ℝ)) := by
    set S_gt := (Finset.Icc 1 (U / K)).sigma (fun d ↦ Finset.Ioc (max K (L / d)) (U / d))
    have hbij_gt : (∑ dk ∈ P_gt, ArithmeticFunction.vonMangoldt dk.2) =
        ∑ x ∈ S_gt, ArithmeticFunction.vonMangoldt x.2 := by
      refine Finset.sum_bij'
        (fun dk _ ↦ ⟨dk.1, dk.2⟩)
        (fun x _ ↦ (x.1, x.2))
        (fun dk hdk ↦ ?_)
        (fun x hx ↦ ?_)
        (fun _ _ ↦ rfl)
        (fun _ _ ↦ rfl)
        (fun _ _ ↦ rfl)
      · simp only [P_gt, Finset.mem_filter, Pairs, Finset.mem_product, Finset.mem_Icc] at hdk
        rcases hdk with ⟨⟨⟨⟨hd1, _⟩, ⟨_, _⟩⟩, hLm, hmU⟩, hkK⟩
        have hd_le_div : dk.1 ≤ U / K := by
          refine (Nat.le_div_iff_mul_le hK).mpr ?_
          nlinarith
        have hLd : L / dk.1 < dk.2 :=
          (Nat.div_lt_iff_lt_mul (by omega : 0 < dk.1)).mpr (by linarith)
        have hkU : dk.2 ≤ U / dk.1 :=
          (Nat.le_div_iff_mul_le (by omega : 0 < dk.1)).mpr (by linarith)
        simp only [S_gt, Finset.mem_sigma, Finset.mem_Icc, Finset.mem_Ioc]
        exact ⟨⟨hd1, hd_le_div⟩, ⟨max_lt hkK hLd, hkU⟩⟩
      · simp only [S_gt, Finset.mem_sigma, Finset.mem_Icc, Finset.mem_Ioc] at hx
        rcases hx with ⟨⟨hd1, hd_div⟩, ⟨hmax, hkU⟩⟩
        have hkK : K < x.2 := lt_of_le_of_lt (le_max_left _ _) hmax
        have hLd : L / x.1 < x.2 := lt_of_le_of_lt (le_max_right _ _) hmax
        have hLm : L < x.1 * x.2 := by
          rw [mul_comm]
          exact (Nat.div_lt_iff_lt_mul (by omega : 0 < x.1)).mp hLd
        have hmU : x.1 * x.2 ≤ U := by
          rw [mul_comm]
          exact (Nat.le_div_iff_mul_le (by omega : 0 < x.1)).mp hkU
        have hdU : x.1 ≤ U := le_trans hd_div (Nat.div_le_self U K)
        have hkU' : x.2 ≤ U := le_trans hkU (Nat.div_le_self U x.1)
        simp only [P_gt, Finset.mem_filter, Pairs, Finset.mem_product, Finset.mem_Icc]
        exact ⟨⟨⟨⟨hd1, hdU⟩, ⟨by omega, hkU'⟩⟩, hLm, hmU⟩, hkK⟩
    rw [hbij_gt]
    dsimp only [S_gt]
    rw [← Finset.sum_sigma' (f := fun _ k ↦ ArithmeticFunction.vonMangoldt k)]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    simp only [Finset.mem_Icc] at hd
    have hK_le_div : K ≤ U / d := by
      refine (Nat.le_div_iff_mul_le (by omega : 0 < d)).mpr ?_
      have hdK : d * K ≤ U := (Nat.le_div_iff_mul_le hK).mp hd.2
      linarith
    have hL_le_div : L / d ≤ U / d := Nat.div_le_div_right hLU
    exact psi_Ioc_sub (max_le hK_le_div hL_le_div)
  have hsum_le : (∑ dk ∈ P_le, ArithmeticFunction.vonMangoldt dk.2) =
      ∑ k ∈ Finset.Icc 2 K,
        ArithmeticFunction.vonMangoldt k * (((U / k : ℕ) : ℝ) - ((L / k : ℕ) : ℝ)) := by
    set S_le := (Finset.Icc 2 K).sigma (fun k ↦ Finset.Ioc (L / k) (U / k))
    have hbij_le : (∑ dk ∈ P_le, ArithmeticFunction.vonMangoldt dk.2) =
        ∑ x ∈ S_le, ArithmeticFunction.vonMangoldt x.1 := by
      refine Finset.sum_bij'
        (fun dk _ ↦ ⟨dk.2, dk.1⟩)
        (fun x _ ↦ (x.2, x.1))
        (fun dk hdk ↦ ?_)
        (fun x hx ↦ ?_)
        (fun _ _ ↦ rfl)
        (fun _ _ ↦ rfl)
        (fun _ _ ↦ rfl)
      · simp only [P_le, Finset.mem_filter, Pairs, Finset.mem_product, Finset.mem_Icc] at hdk
        rcases hdk with ⟨⟨⟨⟨_, _⟩, ⟨hk2, _⟩⟩, hLm, hmU⟩, hkK⟩
        have hLk : L / dk.2 < dk.1 := (Nat.div_lt_iff_lt_mul (by omega : 0 < dk.2)).mpr hLm
        have hkU : dk.1 ≤ U / dk.2 := (Nat.le_div_iff_mul_le (by omega : 0 < dk.2)).mpr hmU
        simp only [S_le, Finset.mem_sigma, Finset.mem_Icc, Finset.mem_Ioc]
        exact ⟨⟨hk2, hkK⟩, ⟨hLk, hkU⟩⟩
      · simp only [S_le, Finset.mem_sigma, Finset.mem_Icc, Finset.mem_Ioc] at hx
        rcases hx with ⟨⟨hk2, hkK⟩, ⟨hLk, hdU⟩⟩
        have hLm : L < x.2 * x.1 := (Nat.div_lt_iff_lt_mul (by omega : 0 < x.1)).mp hLk
        have hmU : x.2 * x.1 ≤ U := (Nat.le_div_iff_mul_le (by omega : 0 < x.1)).mp hdU
        have hd_pos : 1 ≤ x.2 := by
          by_contra h0
          have : x.2 = 0 := by omega
          rw [this, zero_mul] at hLm
          omega
        have hdU' : x.2 ≤ U := le_trans hdU (Nat.div_le_self U x.1)
        have hkU' : x.1 ≤ U := le_trans (Nat.le_mul_of_pos_left x.1 hd_pos) hmU
        simp only [P_le, Finset.mem_filter, Pairs, Finset.mem_product, Finset.mem_Icc]
        exact ⟨⟨⟨⟨hd_pos, hdU'⟩, ⟨hk2, hkU'⟩⟩, hLm, hmU⟩, hkK⟩
    rw [hbij_le]
    dsimp only [S_le]
    rw [← Finset.sum_sigma' (f := fun k _ ↦ ArithmeticFunction.vonMangoldt k)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Ioc, mul_comm]
    congr 1
    exact_mod_cast Nat.cast_sub (Nat.div_le_div_right hLU)
  rw [hsum_gt, hsum_le]

/-- **T103.2 (Exact Asymmetric Fractional-Part Hyperbola Identity on `counterexampleInterval n`)**:
For any `n : ℕ` and `1 ≤ K ≤ nthPrime n`, `∑_{m ∈ I_n} log m` splits into `ψ(U_n) - ψ(p_n)`, the cofactor sum
over `d ∈ Icc 2 (U_n / K)`, the Mertens sum `H * ∑_{k=2}^K Λ(k)/k`, and `-andricaVonMangoldtFracSumUpTo n K`. -/
theorem counterexample_asymmetric_hyperbola_exact_frac_psi (n K : ℕ)
    (hK1 : 1 ≤ K) (hKp : K ≤ nthPrime n) :
    let p := nthPrime n
    let U := counterexampleUpper n
    (∑ m ∈ counterexampleInterval n, Real.log (m : ℝ)) =
      (Chebyshev.psi (U : ℝ) - Chebyshev.psi (p : ℝ)) +
      (∑ d ∈ Finset.Icc 2 (U / K),
        (Chebyshev.psi ((U / d : ℕ) : ℝ) - Chebyshev.psi ((max K (p / d) : ℕ) : ℝ))) +
      (andricaSpan n : ℝ) * (∑ k ∈ Finset.Icc 2 K, ArithmeticFunction.vonMangoldt k / (k : ℝ)) -
      andricaVonMangoldtFracSumUpTo n K := by
  dsimp only
  set p := nthPrime n
  set U := counterexampleUpper n
  set H := andricaSpan n
  have hp2 : 2 ≤ p := two_le_nthPrime n
  have hp1 : 1 ≤ p := by omega
  have hU_eq : U = p + H := by
    dsimp [U, p, H]
    rw [counterexampleUpper_eq]
    unfold andricaSpan
    omega
  have hpU : p ≤ U := by omega
  have hUp_real : (U : ℝ) - (p : ℝ) = (H : ℝ) := by
    have h : (U : ℝ) = (p : ℝ) + (H : ℝ) := by exact_mod_cast hU_eq
    linarith
  have h1_div : 1 ≤ U / K := Nat.div_pos (hKp.trans hpU) hK1
  have hIcc_split : Finset.Icc 1 (U / K) = insert 1 (Finset.Icc 2 (U / K)) := by
    ext d
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnot1 : (1 : ℕ) ∉ Finset.Icc 2 (U / K) := by simp
  have hd_split :
      (∑ d ∈ Finset.Icc 1 (U / K),
        (Chebyshev.psi ((U / d : ℕ) : ℝ) - Chebyshev.psi ((max K (p / d) : ℕ) : ℝ))) =
      (Chebyshev.psi (U : ℝ) - Chebyshev.psi (p : ℝ)) +
        ∑ d ∈ Finset.Icc 2 (U / K),
          (Chebyshev.psi ((U / d : ℕ) : ℝ) - Chebyshev.psi ((max K (p / d) : ℕ) : ℝ)) := by
    rw [hIcc_split, Finset.sum_insert hnot1, Nat.div_one, Nat.div_one, max_eq_right hKp]
  have hk_sum :
      (∑ k ∈ Finset.Icc 2 K,
        ArithmeticFunction.vonMangoldt k * (((U / k : ℕ) : ℝ) - ((p / k : ℕ) : ℝ))) =
      (H : ℝ) * (∑ k ∈ Finset.Icc 2 K, ArithmeticFunction.vonMangoldt k / (k : ℝ)) -
        andricaVonMangoldtFracSumUpTo n K := by
    have hterm : ∀ k ∈ Finset.Icc 2 K,
        ArithmeticFunction.vonMangoldt k * (((U / k : ℕ) : ℝ) - ((p / k : ℕ) : ℝ)) =
          (H : ℝ) * (ArithmeticFunction.vonMangoldt k / (k : ℝ)) -
            ArithmeticFunction.vonMangoldt k *
              ((((U % k : ℕ) : ℝ) - ((p % k : ℕ) : ℝ)) / (k : ℝ)) := by
      intro k hk
      have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
      have hk_ne : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
      have hU_dm : (k : ℝ) * ((U / k : ℕ) : ℝ) + ((U % k : ℕ) : ℝ) = (U : ℝ) := by
        exact_mod_cast Nat.div_add_mod U k
      have hp_dm : (k : ℝ) * ((p / k : ℕ) : ℝ) + ((p % k : ℕ) : ℝ) = (p : ℝ) := by
        exact_mod_cast Nat.div_add_mod p k
      have hdiff : ((U / k : ℕ) : ℝ) - ((p / k : ℕ) : ℝ) =
          (H : ℝ) / (k : ℝ) - ((((U % k : ℕ) : ℝ) - ((p % k : ℕ) : ℝ)) / (k : ℝ)) := by
        field_simp [hk_ne]
        linarith
      rw [hdiff]
      ring
    calc
      (∑ k ∈ Finset.Icc 2 K,
          ArithmeticFunction.vonMangoldt k * (((U / k : ℕ) : ℝ) - ((p / k : ℕ) : ℝ)))
        = ∑ k ∈ Finset.Icc 2 K,
            ((H : ℝ) * (ArithmeticFunction.vonMangoldt k / (k : ℝ)) -
              ArithmeticFunction.vonMangoldt k *
                ((((U % k : ℕ) : ℝ) - ((p % k : ℕ) : ℝ)) / (k : ℝ))) :=
          Finset.sum_congr rfl hterm
      _ = (H : ℝ) * (∑ k ∈ Finset.Icc 2 K, ArithmeticFunction.vonMangoldt k / (k : ℝ)) -
            andricaVonMangoldtFracSumUpTo n K := by
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
          rfl
  have hid : (∑ m ∈ counterexampleInterval n, Real.log (m : ℝ)) =
      (∑ d ∈ Finset.Icc 1 (U / K),
        (Chebyshev.psi ((U / d : ℕ) : ℝ) - Chebyshev.psi ((max K (p / d) : ℕ) : ℝ))) +
      (∑ k ∈ Finset.Icc 2 K,
        ArithmeticFunction.vonMangoldt k * (((U / k : ℕ) : ℝ) - ((p / k : ℕ) : ℝ))) :=
    sum_log_Ioc_asymmetric_hyperbola_psi hp1 hpU hK1
  linarith

private lemma psi_sub_psi_le_three_log_sq_of_not_andricaAt_t103 {n : ℕ} (hnot : ¬ AndricaAt n) :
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

/-- **T103.3 (Endgame Gateway `3P'` — GRH-Free Asymmetric `(19 / 20) * H` Sub-`√p_n` Cofactor Gateway)**:
Whenever `K n → ∞`, `U_n / K n → ∞`, `K n ≤ p_n` eventually, and `|F_Λ(n; K n)| ≤ C * p_n ^ (1/2 - δ)` (`δ > 0`),
`-γ` and `+γ` cancel identically across the asymmetric split `(K n, U_n / K n)`, so `AndricaAt n` follows from
the single `(19 / 20) * H` centered cofactor bound over ONLY `2 ≤ d ≤ U_n / K n`. -/
theorem exists_asymmetric_centered_cofactor_gateway_of_frac_littleO
    (K : ℕ → ℕ) {δ : ℝ} (hδ : 0 < δ)
    (hK_top : Filter.Tendsto K Filter.atTop Filter.atTop)
    (hD_top : Filter.Tendsto (fun n ↦ counterexampleUpper n / K n) Filter.atTop Filter.atTop)
    (hK_le : ∀ᶠ n in Filter.atTop, K n ≤ nthPrime n)
    (hfrac : ∃ C : ℝ, ∀ n : ℕ,
      |andricaVonMangoldtFracSumUpTo n (K n)| ≤ C * (nthPrime n : ℝ) ^ (1 / 2 - δ : ℝ)) :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      (∑ d ∈ Finset.Icc 2 (counterexampleUpper n / K n),
        ((Chebyshev.psi ((counterexampleUpper n / d : ℕ) : ℝ) -
            Chebyshev.psi ((max (K n) (nthPrime n / d) : ℕ) : ℝ)) -
          (andricaSpan n : ℝ) / (d : ℝ))) ≤
        (19 / 20 : ℝ) * (andricaSpan n : ℝ) →
      AndricaAt n := by
  have hmert_tend :=
    Metric.tendsto_atTop.mp tendsto_sum_vonMangoldt_div_sub_log_neg_eulerMascheroni
      (1 / 400 : ℝ) (by norm_num)
  obtain ⟨D₁, hD₁⟩ := hmert_tend
  set D₀ : ℕ := max D₁ 400
  have hMert_asym : ∀ K' D' : ℕ, D₀ ≤ K' → D₀ ≤ D' →
      (∑ k ∈ Finset.Icc 2 K', ArithmeticFunction.vonMangoldt k / (k : ℝ)) +
          (∑ d ∈ Finset.Icc 2 D', (1 : ℝ) / (d : ℝ)) ≤
        Real.log (K' : ℝ) + Real.log (D' : ℝ) - 1 + 1 / 200 := by
    intro K' D' hK' hD'
    have hK'_ge_D1 : D₁ ≤ K' := le_trans (le_max_left _ _) hK'
    have hD'_ge_400 : 400 ≤ D' := le_trans (le_max_right _ _) hD'
    have hD'_ge1 : 1 ≤ D' := by omega
    have h1 := hD₁ K' hK'_ge_D1
    rw [Real.dist_eq] at h1
    have h1' := (abs_lt.mp h1).2
    have h2 := abs_sum_Icc_inv_sub_log_sub_eulerMascheroni_le hD'_ge1
    have h2' := (abs_le.mp h2).2
    have hD'_pos : (0 : ℝ) < (D' : ℝ) := by exact_mod_cast (by omega : 0 < D')
    have h400_le : (400 : ℝ) ≤ (D' : ℝ) := by exact_mod_cast hD'_ge_400
    have hinv_le : 1 / (D' : ℝ) ≤ 1 / 400 := by
      rw [one_div_le_one_div hD'_pos (by norm_num)]
      exact h400_le
    have hIcc_split : Finset.Icc 1 D' = insert 1 (Finset.Icc 2 D') := by
      ext d
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot : (1 : ℕ) ∉ Finset.Icc 2 D' := by simp
    have hharm : (∑ d ∈ Finset.Icc 1 D', (1 : ℝ) / (d : ℝ)) =
        1 + ∑ d ∈ Finset.Icc 2 D', (1 : ℝ) / (d : ℝ) := by
      rw [hIcc_split, Finset.sum_insert hnot]
      norm_num
    linarith
  obtain ⟨C, hC⟩ := hfrac
  set C' : ℝ := max 1 C
  have hp_atTop : Filter.Tendsto (fun n : ℕ ↦ (nthPrime n : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop.comp
      (Nat.nth_strictMono Nat.infinite_setOfPred_prime).tendsto_atTop
  have h_rpow_top : Filter.Tendsto (fun n : ℕ ↦ (nthPrime n : ℝ) ^ δ) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop hδ).comp hp_atTop
  have hev : ∀ᶠ n in Filter.atTop,
      D₀ ≤ K n ∧
      D₀ ≤ counterexampleUpper n / K n ∧
      K n ≤ nthPrime n ∧
      max 100000 ((38400 : ℝ) ^ 4) ≤ (nthPrime n : ℝ) ∧
      50 * C' ≤ (nthPrime n : ℝ) ^ δ :=
    (hK_top.eventually_ge_atTop D₀).and
      ((hD_top.eventually_ge_atTop D₀).and
        (hK_le.and
          ((hp_atTop.eventually_ge_atTop (max 100000 ((38400 : ℝ) ^ 4))).and
            (h_rpow_top.eventually_ge_atTop (50 * C')))))
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hev
  refine ⟨N₀, fun n hn hcentered ↦ ?_⟩
  by_contra hnot
  rcases hN₀ n hn with ⟨hK_ge_D₀, hD_ge_D₀, hK_le_p, hp_ge_P₀, hδ_ge⟩
  set p := nthPrime n
  set U := counterexampleUpper n
  set H := andricaSpan n
  set K' := K n
  set D' := U / K'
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
  have hK'_ge_400 : 400 ≤ K' := le_trans (le_max_right _ _) hK_ge_D₀
  have hD'_ge_400 : 400 ≤ D' := le_trans (le_max_right _ _) hD_ge_D₀
  have hK'_pos : (0 : ℝ) < (K' : ℝ) := by exact_mod_cast (by omega : 0 < K')
  have hD'_pos : (0 : ℝ) < (D' : ℝ) := by exact_mod_cast (by omega : 0 < D')
  have hlogK_add_logD_le : Real.log (K' : ℝ) + Real.log (D' : ℝ) ≤ Real.log (U : ℝ) := by
    have hmul_le : (K' : ℝ) * (D' : ℝ) ≤ (U : ℝ) := by
      exact_mod_cast Nat.mul_div_le U K'
    rw [← Real.log_mul hK'_pos.ne' hD'_pos.ne']
    exact Real.log_le_log (mul_pos hK'_pos hD'_pos) hmul_le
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
  have hH_log_diff : (H : ℝ) * (Real.log (U : ℝ) - Real.log (p : ℝ)) ≤ 5 := by
    have hdiff : Real.log (U : ℝ) - Real.log (p : ℝ) ≤ 2 / Real.sqrt (p : ℝ) := by linarith
    calc (H : ℝ) * (Real.log (U : ℝ) - Real.log (p : ℝ))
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
    have h1 : (38400 : ℝ) ^ 4 ≤ (p : ℝ) := (le_max_right _ _).trans hp_ge_P₀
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
  have hfrac_bound : -(1 / 100 : ℝ) * (H : ℝ) ≤ andricaVonMangoldtFracSumUpTo n K' := by
    have hC_le : C ≤ C' := le_max_right _ _
    have hp_rpow_nn : 0 ≤ (p : ℝ) ^ (1 / 2 - δ : ℝ) := Real.rpow_nonneg hp_pos.le _
    have h1 : |andricaVonMangoldtFracSumUpTo n K'| ≤ C' * (p : ℝ) ^ (1 / 2 - δ : ℝ) :=
      (hC n).trans (mul_le_mul_of_nonneg_right hC_le hp_rpow_nn)
    have hC'_le : C' ≤ (1 / 50 : ℝ) * (p : ℝ) ^ δ := by linarith
    have h2 : C' * (p : ℝ) ^ (1 / 2 - δ : ℝ) ≤
        ((1 / 50 : ℝ) * (p : ℝ) ^ δ) * (p : ℝ) ^ (1 / 2 - δ : ℝ) :=
      mul_le_mul_of_nonneg_right hC'_le hp_rpow_nn
    have h3 : ((1 / 50 : ℝ) * (p : ℝ) ^ δ) * (p : ℝ) ^ (1 / 2 - δ : ℝ) =
        (1 / 50 : ℝ) * Real.sqrt (p : ℝ) := by
      rw [mul_assoc, ← Real.rpow_add hp_pos,
        show δ + (1 / 2 - δ : ℝ) = (1 / 2 : ℝ) by ring, ← Real.sqrt_eq_rpow]
    have h4 : (1 / 50 : ℝ) * Real.sqrt (p : ℝ) ≤ (1 / 100 : ℝ) * (H : ℝ) := by
      linarith [hH_bounds.1]
    have h_abs : |andricaVonMangoldtFracSumUpTo n K'| ≤ (1 / 100 : ℝ) * (H : ℝ) :=
      h1.trans (h2.trans (h3 ▸ h4))
    linarith [(abs_le.mp h_abs).1]
  have hMert_upper := hMert_asym K' D' hK_ge_D₀ hD_ge_D₀
  have hcof_split :
      (∑ d ∈ Finset.Icc 2 D',
          (Chebyshev.psi ((U / d : ℕ) : ℝ) -
            Chebyshev.psi ((max K' (p / d) : ℕ) : ℝ))) =
        (∑ d ∈ Finset.Icc 2 D',
          ((Chebyshev.psi ((U / d : ℕ) : ℝ) -
              Chebyshev.psi ((max K' (p / d) : ℕ) : ℝ)) -
            (H : ℝ) / (d : ℝ))) +
          (H : ℝ) * (∑ d ∈ Finset.Icc 2 D', (1 : ℝ) / (d : ℝ)) := by
    have hid :
        ∑ d ∈ Finset.Icc 2 D',
            ((Chebyshev.psi ((U / d : ℕ) : ℝ) -
                Chebyshev.psi ((max K' (p / d) : ℕ) : ℝ)) -
              (H : ℝ) / (d : ℝ)) =
          (∑ d ∈ Finset.Icc 2 D',
              (Chebyshev.psi ((U / d : ℕ) : ℝ) -
                Chebyshev.psi ((max K' (p / d) : ℕ) : ℝ))) -
            (H : ℝ) * (∑ d ∈ Finset.Icc 2 D', (1 : ℝ) / (d : ℝ)) := by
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
    psi_sub_psi_le_three_log_sq_of_not_andricaAt_t103 hnot
  have hK'1 : 1 ≤ K' := by omega
  have hid := counterexample_asymmetric_hyperbola_exact_frac_psi n K' hK'1 hK_le_p
  dsimp only at hid
  have hcomb_mert :
      (H : ℝ) * (∑ k ∈ Finset.Icc 2 K', ArithmeticFunction.vonMangoldt k / (k : ℝ)) +
          (H : ℝ) * (∑ d ∈ Finset.Icc 2 D', (1 : ℝ) / (d : ℝ)) ≤
        (H : ℝ) * Real.log (U : ℝ) - (H : ℝ) + (1 / 200 : ℝ) * (H : ℝ) := by
    have h1 : (∑ k ∈ Finset.Icc 2 K', ArithmeticFunction.vonMangoldt k / (k : ℝ)) +
          (∑ d ∈ Finset.Icc 2 D', (1 : ℝ) / (d : ℝ)) ≤
        Real.log (U : ℝ) - 1 + 1 / 200 := by linarith
    have hmul := mul_le_mul_of_nonneg_left h1 hH_pos.le
    linarith
  have hcomb_log : (H : ℝ) * Real.log (U : ℝ) ≤ (H : ℝ) * Real.log (p : ℝ) + 5 := by
    linarith [hH_log_diff]
  linarith [hsum_gt, hid, hpsi_jump, hcof_split, hcentered, hcomb_mert, hcomb_log,
    hfrac_bound, hpiece1, hpiece4]

end Andrica
