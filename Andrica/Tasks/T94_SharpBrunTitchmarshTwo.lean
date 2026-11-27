import Andrica.BrunTitchmarshAPAndOptimal

/-!
# Task `T94` — Uniform AP Brun–Titchmarsh & Sharp `(2 + ε)` Montgomery–Vaughan Short-Interval / AP Theorems

Isolated Neon proof task (`Andrica/Tasks/T94_SharpBrunTitchmarshTwo.lean`).
Read `Andrica/BrunTitchmarsh.lean` (`primeCounting_sub_le_brunTitchmarsh`) and
`Andrica/BrunTitchmarshAPAndOptimal.lean` (`T88`: `card_primes_Ioc_gt_le_of_largeSieve_opt`,
`card_primes_modEq_Ioc_gt_le_of_largeSieve`) first!

Sharpens our large-sieve Brun–Titchmarsh machinery (`T76`, `T88`) by a full factor of `2×` (`4 → 2 + ε`,
recovering Montgomery–Vaughan's celebrated 1973 constant `2` uniformly in the interval start `M`!):
1. `card_primes_modEq_Ioc_le_brunTitchmarsh`: Full unconditional AP Brun–Titchmarsh bound (including
   primes `≤ max q Q`, bounded uniformly by `(Q : ℝ) / (q : ℝ) + 1` rather than `max q Q`!).
2. `eventually_primeCounting_sub_le_two_add_eps`: For every `ε > 0`, `∃ N₀, ∀ N ≥ N₀, ∀ M : ℕ`,
   `π(M + N) - π(M) ≤ (2 + ε) * N / log N`!
3. `eventually_card_primes_modEq_Ioc_le_two_add_eps`: For every `q ≥ 1`, `a : ℕ`, and `ε > 0`,
   `∃ N₀, ∀ N ≥ N₀, ∀ M : ℕ`,
   `#{p ∈ (q M + a, q(M + N) + a] : p ≡ a [MOD q] ∧ p.Prime} ≤ (2 + ε) * N / ((φ(q)/q) * log N)`!

Proof Guide:
1. For `T94.1`: split `S := (Ioc (q * M + a) (q * (M + N) + a)).filter (fun p ↦ p ≡ a [MOD q] ∧ p.Prime)`
   into `S_le := S.filter (fun p ↦ p ≤ max q Q)` and `S_gt := S.filter (fun p ↦ max q Q < p)`.
   - Bound `S_gt.card` directly by `card_primes_modEq_Ioc_gt_le_of_largeSieve` (`T88.2`)!
   - Bound `S_le.card ≤ Q / q + 1`: every `p ∈ S_le` satisfies `q * M + a < p` and `p ≡ a [MOD q]`, so
     `p = q * n + a` for a unique `n ≥ M + 1 ≥ 1` (`injective n ↦ q * n + a`).
     * If `q ≤ Q`, `max q Q = Q`, so `q * n ≤ p ≤ Q → n ∈ Finset.Icc 1 (Q / q)`, cardinality `Q / q ≤ Q / q + 1`!
     * If `Q < q`, `max q Q = q`, so `q * n + a ≤ q` with `1 ≤ n` forces `n = 1` (`since n ≥ 2 → q * n ≥ 2 * q > q`),
       cardinality `≤ 1 ≤ Q / q + 1`!
     Cast `(Q / q + 1 : ℕ) ≤ (Q : ℝ) / (q : ℝ) + 1` (`Nat.cast_div_le` or `mul_div_le`).
2. For `T94.2` & `T94.3`: choose `Q(N) := Nat.floor ((N : ℝ) ^ (1 / 2 : ℝ) / Real.log (N : ℝ))`!
   - As `N → ∞`:
     * `Q(N) ≥ 2` eventually (since `N^{1/2} / log N → ∞` via `isLittleO_log_rpow_atTop`!).
     * `(Q(N) : ℝ) ^ 2 / (N : ℝ) ≤ 1 / (Real.log (N : ℝ)) ^ 2 → 0`!
     * `Real.log (Q(N) : ℝ) / Real.log (N : ℝ) → 1 / 2`: since `(N : ℝ)^{1/2} / Real.log N - 1 ≤ Q(N) ≤ (N : ℝ)^{1/2}`,
       for large `N` (`Real.log N ≤ N^{1/12}`? Even simpler: for any `δ ∈ (0, 1/4)`, eventually `Real.log (N : ℝ) ≤ (N : ℝ) ^ δ`
       via `Real.log_le_sub_one_of_pos` on `(N : ℝ) ^ δ`, so `(N : ℝ) ^ (1 / 2 - δ) ≤ Q(N) + 1`, hence
       `Real.log (Q(N) : ℝ) ≥ (1 / 2 - 2 * δ) * Real.log (N : ℝ)` — ZERO calculus/limits needed, pure `rpow` inequalities!!).
     * And `(Q(N) : ℝ) * Real.log (N : ℝ) / (N : ℝ) ≤ (N : ℝ) ^ (-1 / 2 : ℝ) → 0`!
   - Choose `δ > 0` small in terms of `ε` (e.g. `δ = min (1 / 8) (ε / (16 + 8 * ε))`) and `N₀` explicitly so pure algebra
     gives `≤ (2 + ε) * N / log N` (and `≤ (2 + ε) * N / ((φ(q)/q) * log N)`) uniformly for ALL `M : ℕ`!

Do NOT edit any other file. Keep every `theorem` signature below byte-for-byte identical.
No `sorry`, no `axiom`, no `native_decide`.
-/

namespace Andrica

/-- **T94.1 (Uniform Unconditional Arithmetic-Progression Brun–Titchmarsh Inequality)**:
For any `q ≥ 1`, `a : ℕ`, `M, N : ℕ`, and `Q ≥ 2`, the total number of primes `p ≡ a [MOD q]` in
`(q * M + a, q * (M + N) + a]` is at most `(Q / q + 1) + (N + Q^2) / ((φ(q)/q) * log Q)`. -/
theorem card_primes_modEq_Ioc_le_brunTitchmarsh (q a M N Q : ℕ) (hq : 1 ≤ q) (hQ : 2 ≤ Q) :
    (((Finset.Ioc (q * M + a) (q * (M + N) + a)).filter
        (fun p ↦ p ≡ a [MOD q] ∧ p.Prime)).card : ℝ) ≤
      (Q : ℝ) / (q : ℝ) + 1 +
        ((N : ℝ) + (Q : ℝ) ^ 2) / (((Nat.totient q : ℝ) / (q : ℝ)) * Real.log (Q : ℝ)) := by
  set S := (Finset.Ioc (q * M + a) (q * (M + N) + a)).filter (fun p ↦ p ≡ a [MOD q] ∧ p.Prime)
  set S_le := S.filter (fun p ↦ p ≤ max q Q)
  set S_gt := (Finset.Ioc (q * M + a) (q * (M + N) + a)).filter
    (fun p ↦ p ≡ a [MOD q] ∧ p.Prime ∧ max q Q < p)
  have hS_split : S.card = S_le.card + S_gt.card := by
    have h := Finset.card_filter_add_card_filter_not (s := S) (p := fun p ↦ p ≤ max q Q)
    have hgt_eq : S.filter (fun p ↦ ¬ p ≤ max q Q) = S_gt := by
      ext p
      simp only [S, S_gt, Finset.mem_filter, not_le]
      tauto
    rw [← h, hgt_eq]
  have hSle_sub : S_le ⊆ (Finset.Icc 1 (Q / q + 1)).image (fun n ↦ q * n + a) := by
    intro p hp
    simp only [S_le, S, Finset.mem_filter, Finset.mem_Ioc] at hp
    rcases hp with ⟨⟨⟨hp1, _⟩, ⟨hmod, _⟩⟩, hp_max⟩
    obtain ⟨n, hn⟩ := hmod.symm.dvd'
    have hpa : a ≤ p := by omega
    have hpn : p = q * n + a := by omega
    have hMn : M < n := (Nat.mul_lt_mul_left hq).1 (by omega)
    have hn1 : 1 ≤ n := by omega
    have hqn_le : q * n ≤ max q Q := by omega
    have hn_le : n ≤ Q / q + 1 := by
      by_cases hqQ : q ≤ Q
      · rw [max_eq_right hqQ] at hqn_le
        have : n ≤ Q / q := (Nat.le_div_iff_mul_le hq).2 (by linarith)
        omega
      · have hQq : Q ≤ q := by omega
        rw [max_eq_left hQq] at hqn_le
        have hqn1 : q * n ≤ q * 1 := by simpa using hqn_le
        have hn1' : n ≤ 1 := (Nat.mul_le_mul_left_iff hq).1 hqn1
        exact le_trans hn1' (Nat.le_add_left 1 (Q / q))
    exact Finset.mem_image.2 ⟨n, Finset.mem_Icc.2 ⟨hn1, hn_le⟩, hpn.symm⟩
  have hSle_nat : S_le.card ≤ Q / q + 1 := by
    calc S_le.card
        ≤ ((Finset.Icc 1 (Q / q + 1)).image (fun n ↦ q * n + a)).card :=
          Finset.card_le_card hSle_sub
      _ ≤ (Finset.Icc 1 (Q / q + 1)).card := Finset.card_image_le
      _ = Q / q + 1 := by simp
  have hSle_real : (S_le.card : ℝ) ≤ (Q : ℝ) / (q : ℝ) + 1 := by
    have h1 : (S_le.card : ℝ) ≤ ((Q / q + 1 : ℕ) : ℝ) := by exact_mod_cast hSle_nat
    have h2 : ((Q / q : ℕ) : ℝ) ≤ (Q : ℝ) / (q : ℝ) := Nat.cast_div_le
    push_cast at h1
    linarith
  have hSgt_real : (S_gt.card : ℝ) ≤
      ((N : ℝ) + (Q : ℝ) ^ 2) / (((Nat.totient q : ℝ) / (q : ℝ)) * Real.log (Q : ℝ)) :=
    card_primes_modEq_Ioc_gt_le_of_largeSieve q a M N Q hq hQ
  have hS_real : (S.card : ℝ) = (S_le.card : ℝ) + (S_gt.card : ℝ) := by
    exact_mod_cast hS_split
  linarith

private noncomputable def btOptG (x : ℝ) : ℝ := x ^ (1 / 2 : ℝ) / Real.log x

private noncomputable def btOptQ (N : ℕ) : ℕ := Nat.floor (btOptG (N : ℝ))

private theorem btOptG_tendsto_atTop : Filter.Tendsto btOptG Filter.atTop Filter.atTop := by
  have hlog_o : Filter.Tendsto (fun x : ℝ ↦ Real.log x / x ^ (1 / 4 : ℝ)) Filter.atTop (nhds 0) :=
    (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).tendsto_div_nhds_zero
  have h_ev : ∀ᶠ x : ℝ in Filter.atTop, 2 * x ^ (1 / 4 : ℝ) ≤ btOptG x := by
    have h1 : ∀ᶠ x : ℝ in Filter.atTop, (1 : ℝ) < x := Filter.eventually_gt_atTop 1
    have h2 : ∀ᶠ x : ℝ in Filter.atTop, Real.log x / x ^ (1 / 4 : ℝ) < 1 / 2 :=
      hlog_o.eventually (Iio_mem_nhds (by norm_num))
    filter_upwards [h1, h2] with x hx1 hx2
    have hx0 : 0 < x := by linarith
    have hlog_pos : 0 < Real.log x := Real.log_pos hx1
    have hr4_pos : 0 < x ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hx0 _
    have hlog_le : Real.log x ≤ (1 / 2) * x ^ (1 / 4 : ℝ) :=
      ((div_lt_iff₀ hr4_pos).1 hx2).le
    have hr2 : x ^ (1 / 2 : ℝ) = x ^ (1 / 4 : ℝ) * x ^ (1 / 4 : ℝ) := by
      rw [← Real.rpow_add hx0]
      norm_num
    have hmul : 2 * x ^ (1 / 4 : ℝ) * Real.log x ≤ x ^ (1 / 2 : ℝ) := by
      calc 2 * x ^ (1 / 4 : ℝ) * Real.log x
          ≤ 2 * x ^ (1 / 4 : ℝ) * ((1 / 2) * x ^ (1 / 4 : ℝ)) := by gcongr
        _ = x ^ (1 / 2 : ℝ) := by rw [hr2]; ring
    exact (le_div_iff₀ hlog_pos).2 hmul
  have h2r : Filter.Tendsto (fun x : ℝ ↦ 2 * x ^ (1 / 4 : ℝ)) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).const_mul_atTop zero_lt_two
  exact Filter.tendsto_atTop_mono' Filter.atTop h_ev h2r

private theorem eventually_card_primes_modEq_Ioc_le_two_add_eps_aux
    (q a : ℕ) (hq : 1 ≤ q) {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ M : ℕ,
      (((Finset.Ioc (q * M + a) (q * (M + N) + a)).filter
          (fun p ↦ p ≡ a [MOD q] ∧ p.Prime)).card : ℝ) ≤
        (2 + ε) * (N : ℝ) / (((Nat.totient q : ℝ) / (q : ℝ)) * Real.log (N : ℝ)) := by
  have hc : 0 < (Nat.totient q : ℝ) / (q : ℝ) := by
    have hφ : (0 : ℝ) < Nat.totient q := by exact_mod_cast Nat.totient_pos.2 hq
    have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
    exact div_pos hφ hq0
  have hnat : Filter.Tendsto (fun N : ℕ ↦ (N : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop (R := ℝ)
  have hgN_tendsto : Filter.Tendsto (fun N : ℕ ↦ btOptG (N : ℝ)) Filter.atTop Filter.atTop :=
    btOptG_tendsto_atTop.comp hnat
  have hlogN_tendsto : Filter.Tendsto (fun N : ℕ ↦ Real.log (N : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp hnat
  have hev_Q2 : ∀ᶠ N : ℕ in Filter.atTop, 2 ≤ btOptQ N := by
    filter_upwards [hgN_tendsto.eventually_ge_atTop 3] with N hN
    exact Nat.le_floor (by norm_num; linarith)
  have hev_log1 : ∀ᶠ N : ℕ in Filter.atTop, 1 < Real.log (N : ℝ) :=
    hlogN_tendsto.eventually_gt_atTop 1
  have hev_N1 : ∀ᶠ N : ℕ in Filter.atTop, (1 : ℝ) < (N : ℝ) :=
    hnat.eventually_gt_atTop 1
  have hev_half : ∀ᶠ N : ℕ in Filter.atTop, (1 / 2 : ℝ) * btOptG (N : ℝ) ≤ (btOptQ N : ℝ) := by
    filter_upwards [hgN_tendsto.eventually_ge_atTop 2] with N hN
    have hfl := Nat.sub_one_lt_floor (btOptG (N : ℝ))
    change (1 / 2 : ℝ) * btOptG (N : ℝ) ≤ (Nat.floor (btOptG (N : ℝ)) : ℝ)
    linarith
  have hev_Q_le : ∀ᶠ N : ℕ in Filter.atTop, (btOptQ N : ℝ) ≤ btOptG (N : ℝ) := by
    filter_upwards [hgN_tendsto.eventually_ge_atTop 0] with N hN
    exact Nat.floor_le hN
  have h_term1a : Filter.Tendsto (fun N : ℕ ↦ (btOptQ N : ℝ) * Real.log (N : ℝ) / (N : ℝ))
      Filter.atTop (nhds 0) := by
    have h0 : ∀ᶠ N : ℕ in Filter.atTop, 0 ≤ (btOptQ N : ℝ) * Real.log (N : ℝ) / (N : ℝ) := by
      filter_upwards [hev_log1, hev_N1] with N _ _
      positivity
    have hle : ∀ᶠ N : ℕ in Filter.atTop,
        (btOptQ N : ℝ) * Real.log (N : ℝ) / (N : ℝ) ≤ (N : ℝ) ^ (-(1 / 2 : ℝ)) := by
      filter_upwards [hev_Q_le, hev_log1, hev_N1] with N hQ hlog hN
      have hN0 : (0 : ℝ) < (N : ℝ) := by linarith
      have hlog0 : 0 < Real.log (N : ℝ) := by linarith
      calc (btOptQ N : ℝ) * Real.log (N : ℝ) / (N : ℝ)
          ≤ btOptG (N : ℝ) * Real.log (N : ℝ) / (N : ℝ) := by gcongr
        _ = (N : ℝ) ^ (1 / 2 : ℝ) / (N : ℝ) := by
            simp only [btOptG]
            rw [div_mul_cancel₀ _ hlog0.ne']
        _ = (N : ℝ) ^ (-(1 / 2 : ℝ)) := by
            rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hN0]
            norm_num
    have hlim_real : Filter.Tendsto (fun x : ℝ ↦ x ^ (-(1 / 2 : ℝ))) Filter.atTop (nhds 0) :=
      tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)
    have hlim : Filter.Tendsto (fun N : ℕ ↦ (N : ℝ) ^ (-(1 / 2 : ℝ))) Filter.atTop (nhds 0) :=
      hlim_real.comp hnat
    exact squeeze_zero' h0 hle hlim
  have h_term1b : Filter.Tendsto (fun N : ℕ ↦ Real.log (N : ℝ) / (N : ℝ))
      Filter.atTop (nhds 0) := by
    have h := (isLittleO_log_rpow_atTop zero_lt_one).tendsto_div_nhds_zero.comp hnat
    dsimp [Function.comp_def] at h
    simpa [Real.rpow_one] using h
  have h_term1 : Filter.Tendsto
      (fun N : ℕ ↦ (((btOptQ N : ℝ) / (q : ℝ) + 1) * ((Nat.totient q : ℝ) / (q : ℝ)) *
        Real.log (N : ℝ)) / (N : ℝ))
      Filter.atTop (nhds 0) := by
    have hrew : (fun N : ℕ ↦ (((btOptQ N : ℝ) / (q : ℝ) + 1) * ((Nat.totient q : ℝ) / (q : ℝ)) *
          Real.log (N : ℝ)) / (N : ℝ)) =
        (fun N : ℕ ↦ (((Nat.totient q : ℝ) / (q : ℝ)) / (q : ℝ)) *
            ((btOptQ N : ℝ) * Real.log (N : ℝ) / (N : ℝ)) +
          ((Nat.totient q : ℝ) / (q : ℝ)) * (Real.log (N : ℝ) / (N : ℝ))) := by
      ext N; ring
    rw [hrew]
    simpa using (h_term1a.const_mul (((Nat.totient q : ℝ) / (q : ℝ)) / (q : ℝ))).add
      (h_term1b.const_mul ((Nat.totient q : ℝ) / (q : ℝ)))
  have h_term2a : Filter.Tendsto (fun N : ℕ ↦ (btOptQ N : ℝ) ^ 2 / (N : ℝ))
      Filter.atTop (nhds 0) := by
    have h0 : ∀ᶠ N : ℕ in Filter.atTop, 0 ≤ (btOptQ N : ℝ) ^ 2 / (N : ℝ) := by
      filter_upwards [hev_N1] with N hN; positivity
    have hle : ∀ᶠ N : ℕ in Filter.atTop,
        (btOptQ N : ℝ) ^ 2 / (N : ℝ) ≤ (1 : ℝ) / (Real.log (N : ℝ)) ^ 2 := by
      filter_upwards [hev_Q_le, hev_log1, hev_N1] with N hQ hlog hN
      have hN0 : (0 : ℝ) < (N : ℝ) := by linarith
      have hlog0 : 0 < Real.log (N : ℝ) := by linarith
      calc (btOptQ N : ℝ) ^ 2 / (N : ℝ)
          ≤ (btOptG (N : ℝ)) ^ 2 / (N : ℝ) := by gcongr
        _ = ((N : ℝ) ^ (1 / 2 : ℝ)) ^ 2 / ((Real.log (N : ℝ)) ^ 2 * (N : ℝ)) := by
            simp only [btOptG, div_pow]; ring
        _ = (N : ℝ) / ((Real.log (N : ℝ)) ^ 2 * (N : ℝ)) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le]; norm_num
        _ = 1 / (Real.log (N : ℝ)) ^ 2 := by field_simp
    have hlim : Filter.Tendsto (fun N : ℕ ↦ (1 : ℝ) / (Real.log (N : ℝ)) ^ 2)
        Filter.atTop (nhds 0) := by
      have hsq : Filter.Tendsto (fun N : ℕ ↦ (Real.log (N : ℝ)) ^ 2) Filter.atTop Filter.atTop :=
        (Filter.tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hlogN_tendsto
      have hinv := tendsto_inv_atTop_zero.comp hsq
      dsimp [Function.comp_def] at hinv
      simpa [one_div] using hinv
    exact squeeze_zero' h0 hle hlim
  have h_log_ratio : Filter.Tendsto (fun N : ℕ ↦ Real.log (btOptQ N : ℝ) / Real.log (N : ℝ))
      Filter.atTop (nhds (1 / 2 : ℝ)) := by
    have hloglog : Filter.Tendsto (fun N : ℕ ↦ Real.log (Real.log (N : ℝ)) / Real.log (N : ℝ))
        Filter.atTop (nhds 0) := by
      have h := (isLittleO_log_rpow_atTop zero_lt_one).tendsto_div_nhds_zero.comp
        Real.tendsto_log_atTop
      have hcomp := h.comp hnat
      dsimp [Function.comp_def] at hcomp
      simpa [Real.rpow_one] using hcomp
    have hlog2 : Filter.Tendsto (fun N : ℕ ↦ Real.log 2 / Real.log (N : ℝ))
        Filter.atTop (nhds 0) := by
      simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp hlogN_tendsto).const_mul (Real.log 2)
    have hlow : Filter.Tendsto
        (fun N : ℕ ↦ (1 / 2 : ℝ) - Real.log 2 / Real.log (N : ℝ) -
          Real.log (Real.log (N : ℝ)) / Real.log (N : ℝ))
        Filter.atTop (nhds (1 / 2 : ℝ)) := by
      simpa using (tendsto_const_nhds.sub hlog2).sub hloglog
    have hgf : ∀ᶠ N : ℕ in Filter.atTop,
        (1 / 2 : ℝ) - Real.log 2 / Real.log (N : ℝ) -
          Real.log (Real.log (N : ℝ)) / Real.log (N : ℝ) ≤
        Real.log (btOptQ N : ℝ) / Real.log (N : ℝ) := by
      filter_upwards [hev_half, hev_log1, hev_N1] with N hhalf hlog1 hN1
      have hN0 : (0 : ℝ) < (N : ℝ) := by linarith
      have hlog0 : 0 < Real.log (N : ℝ) := by linarith
      have hg_pos : 0 < btOptG (N : ℝ) := div_pos (Real.rpow_pos_of_pos hN0 _) hlog0
      have hlogQ_ge : Real.log ((1 / 2 : ℝ) * btOptG (N : ℝ)) ≤ Real.log (btOptQ N : ℝ) :=
        Real.log_le_log (by positivity) hhalf
      have h_expand : Real.log ((1 / 2 : ℝ) * btOptG (N : ℝ)) =
          (1 / 2 : ℝ) * Real.log (N : ℝ) - Real.log 2 - Real.log (Real.log (N : ℝ)) := by
        rw [Real.log_mul (by norm_num) hg_pos.ne']
        simp only [btOptG]
        rw [Real.log_div (Real.rpow_pos_of_pos hN0 _).ne' hlog0.ne',
          Real.log_rpow hN0 (1 / 2 : ℝ), one_div, Real.log_inv]
        ring
      rw [h_expand] at hlogQ_ge
      calc (1 / 2 : ℝ) - Real.log 2 / Real.log (N : ℝ) -
            Real.log (Real.log (N : ℝ)) / Real.log (N : ℝ)
          = ((1 / 2 : ℝ) * Real.log (N : ℝ) - Real.log 2 - Real.log (Real.log (N : ℝ))) /
              Real.log (N : ℝ) := by field_simp
        _ ≤ Real.log (btOptQ N : ℝ) / Real.log (N : ℝ) := by gcongr
    have hfh : ∀ᶠ N : ℕ in Filter.atTop,
        Real.log (btOptQ N : ℝ) / Real.log (N : ℝ) ≤ (1 / 2 : ℝ) := by
      filter_upwards [hev_Q_le, hev_log1, hev_N1, hev_Q2] with N hQle hlog1 hN1 hQ2
      have hN0 : (0 : ℝ) < (N : ℝ) := by linarith
      have hlog0 : 0 < Real.log (N : ℝ) := by linarith
      have hQ0 : (0 : ℝ) < (btOptQ N : ℝ) := by exact_mod_cast (by omega : 0 < btOptQ N)
      have hQ_le_rpow : (btOptQ N : ℝ) ≤ (N : ℝ) ^ (1 / 2 : ℝ) := by
        calc (btOptQ N : ℝ) ≤ (N : ℝ) ^ (1 / 2 : ℝ) / Real.log (N : ℝ) := hQle
          _ ≤ (N : ℝ) ^ (1 / 2 : ℝ) / 1 := by gcongr
          _ = (N : ℝ) ^ (1 / 2 : ℝ) := div_one _
      have hlogQ_le : Real.log (btOptQ N : ℝ) ≤ (1 / 2 : ℝ) * Real.log (N : ℝ) := by
        calc Real.log (btOptQ N : ℝ) ≤ Real.log ((N : ℝ) ^ (1 / 2 : ℝ)) :=
              Real.log_le_log hQ0 hQ_le_rpow
          _ = (1 / 2 : ℝ) * Real.log (N : ℝ) := Real.log_rpow hN0 (1 / 2 : ℝ)
      exact (div_le_iff₀ hlog0).2 (by linarith)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds hgf hfh
  have h_inv_ratio : Filter.Tendsto (fun N : ℕ ↦ Real.log (N : ℝ) / Real.log (btOptQ N : ℝ))
      Filter.atTop (nhds 2) := by
    have h := h_log_ratio.inv₀ (by norm_num : (1 / 2 : ℝ) ≠ 0)
    simpa [inv_div] using h
  let F : ℕ → ℝ := fun N ↦
    (((btOptQ N : ℝ) / (q : ℝ) + 1) * ((Nat.totient q : ℝ) / (q : ℝ)) * Real.log (N : ℝ)) / (N : ℝ) +
      (1 + (btOptQ N : ℝ) ^ 2 / (N : ℝ)) * (Real.log (N : ℝ) / Real.log (btOptQ N : ℝ))
  have hF : Filter.Tendsto F Filter.atTop (nhds 2) := by
    have h2 : Filter.Tendsto
        (fun N : ℕ ↦ (1 + (btOptQ N : ℝ) ^ 2 / (N : ℝ)) *
          (Real.log (N : ℝ) / Real.log (btOptQ N : ℝ)))
        Filter.atTop (nhds 2) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add h_term2a).mul h_inv_ratio
    simpa [F] using h_term1.add h2
  have hev_F : ∀ᶠ N : ℕ in Filter.atTop, F N < 2 + ε :=
    hF.eventually (Iio_mem_nhds (by linarith))
  have hev_all : ∀ᶠ N : ℕ in Filter.atTop,
      2 ≤ btOptQ N ∧ 1 < Real.log (N : ℝ) ∧ (0 : ℝ) < (N : ℝ) ∧ F N < 2 + ε := by
    filter_upwards [hev_Q2, hev_log1, hev_N1, hev_F] with N hQ2 hlog1 hN1 hFN
    exact ⟨hQ2, hlog1, by linarith, hFN⟩
  rw [Filter.eventually_atTop] at hev_all
  rcases hev_all with ⟨N₀, hN₀⟩
  refine ⟨N₀, fun N hN M ↦ ?_⟩
  rcases hN₀ N hN with ⟨hQ2, hlog1, hN0, hFN⟩
  have hlogN0 : 0 < Real.log (N : ℝ) := by linarith
  have hQ0 : (1 : ℝ) < (btOptQ N : ℝ) := by exact_mod_cast (by omega : 1 < btOptQ N)
  have hlogQ0 : 0 < Real.log (btOptQ N : ℝ) := Real.log_pos hQ0
  have hbt := card_primes_modEq_Ioc_le_brunTitchmarsh q a M N (btOptQ N) hq hQ2
  have hid : (btOptQ N : ℝ) / (q : ℝ) + 1 +
      ((N : ℝ) + (btOptQ N : ℝ) ^ 2) / (((Nat.totient q : ℝ) / (q : ℝ)) * Real.log (btOptQ N : ℝ)) =
      F N * ((N : ℝ) / (((Nat.totient q : ℝ) / (q : ℝ)) * Real.log (N : ℝ))) := by
    simp only [F]
    field_simp
  have hpos_fac : 0 ≤ (N : ℝ) / (((Nat.totient q : ℝ) / (q : ℝ)) * Real.log (N : ℝ)) := by
    positivity
  calc (((Finset.Ioc (q * M + a) (q * (M + N) + a)).filter
          (fun p ↦ p ≡ a [MOD q] ∧ p.Prime)).card : ℝ)
      ≤ (btOptQ N : ℝ) / (q : ℝ) + 1 +
          ((N : ℝ) + (btOptQ N : ℝ) ^ 2) /
            (((Nat.totient q : ℝ) / (q : ℝ)) * Real.log (btOptQ N : ℝ)) := hbt
    _ = F N * ((N : ℝ) / (((Nat.totient q : ℝ) / (q : ℝ)) * Real.log (N : ℝ))) := hid
    _ ≤ (2 + ε) * ((N : ℝ) / (((Nat.totient q : ℝ) / (q : ℝ)) * Real.log (N : ℝ))) :=
        mul_le_mul_of_nonneg_right hFN.le hpos_fac
    _ = (2 + ε) * (N : ℝ) / (((Nat.totient q : ℝ) / (q : ℝ)) * Real.log (N : ℝ)) := by ring

/-- **T94.2 (Montgomery–Vaughan Sharp `(2 + ε) * N / log N` Short-Interval Brun–Titchmarsh Theorem)**:
For every `ε > 0`, there exists `N₀ : ℕ` such that for all `N ≥ N₀` and all `M : ℕ` (uniformly in `M`!),
`π(M + N) - π(M) ≤ (2 + ε) * N / log N`. -/
theorem eventually_primeCounting_sub_le_two_add_eps {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ M : ℕ,
      ((Nat.primeCounting (M + N) - Nat.primeCounting M : ℕ) : ℝ) ≤
        (2 + ε) * (N : ℝ) / Real.log (N : ℝ) := by
  obtain ⟨N₀, hN₀⟩ := eventually_card_primes_modEq_Ioc_le_two_add_eps_aux 1 0 (by decide) hε
  refine ⟨N₀, fun N hN M ↦ ?_⟩
  have h := hN₀ N hN M
  have hsub : Nat.primesLE M ⊆ Nat.primesLE (M + N) :=
    Nat.primesLE_mono (Nat.le_add_right M N)
  have hsdiff : Nat.primesLE (M + N) \ Nat.primesLE M = (Finset.Ioc M (M + N)).filter Nat.Prime := by
    ext p
    simp only [Finset.mem_sdiff, Nat.mem_primesLE, Finset.mem_filter, Finset.mem_Ioc]
    constructor
    · rintro ⟨⟨hp1, hp2⟩, hnot⟩
      refine ⟨⟨?_, hp1⟩, hp2⟩
      by_contra hle
      exact hnot ⟨by omega, hp2⟩
    · rintro ⟨⟨hp1, hp2⟩, hp3⟩
      exact ⟨⟨hp2, hp3⟩, fun hp ↦ by omega⟩
  have hcard_eq : Nat.primeCounting (M + N) - Nat.primeCounting M =
      ((Finset.Ioc M (M + N)).filter Nat.Prime).card := by
    rw [← Nat.primesLE_card_eq_primeCounting, ← Nat.primesLE_card_eq_primeCounting,
      ← Finset.card_sdiff_of_subset hsub, hsdiff]
  have hfilter_eq : (Finset.Ioc (1 * M + 0) (1 * (M + N) + 0)).filter
      (fun p ↦ p ≡ 0 [MOD 1] ∧ p.Prime) = (Finset.Ioc M (M + N)).filter Nat.Prime := by
    ext p
    simp [Nat.modEq_one]
  rw [hcard_eq]
  rw [hfilter_eq] at h
  simpa [Nat.totient_one] using h

/-- **T94.3 (Montgomery–Vaughan Sharp `(2 + ε)` Arithmetic-Progression Brun–Titchmarsh Theorem)**:
For every `q ≥ 1`, `a : ℕ`, and `ε > 0`, there exists `N₀ : ℕ` such that for all `N ≥ N₀` and all `M : ℕ`
(uniformly in `M`!), the number of primes `p ≡ a [MOD q]` in `(q * M + a, q * (M + N) + a]` is at most
`(2 + ε) * N / ((φ(q)/q) * log N)`. -/
theorem eventually_card_primes_modEq_Ioc_le_two_add_eps (q a : ℕ) (hq : 1 ≤ q) {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ M : ℕ,
      (((Finset.Ioc (q * M + a) (q * (M + N) + a)).filter
          (fun p ↦ p ≡ a [MOD q] ∧ p.Prime)).card : ℝ) ≤
        (2 + ε) * (N : ℝ) / (((Nat.totient q : ℝ) / (q : ℝ)) * Real.log (N : ℝ)) :=
  eventually_card_primes_modEq_Ioc_le_two_add_eps_aux q a hq hε

end Andrica
