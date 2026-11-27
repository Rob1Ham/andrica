import Andrica.Wheel210OctaveTaperedGateway
import Andrica.SelbergBridgeDischarge

/-!
# Task `T122` — Exact Cesàro Octave-Taper Identity, Two-Sided `-Δψ(I_n)` Equivalence & Zero-Loss `(19 / 20) * H` `Wheel-210` Gateway (`3P⁶'`)

Isolated Neon proof task (`Andrica/Tasks/T122_ZeroLossOctaveTaperEquiv.lean`).
Read `Andrica/Wheel210ZeroCollarChebyshevGateway.lean` (`T119`: lines `25–1425`),
`Andrica/Wheel210OctaveTaperedGateway.lean` (`T121`: `andricaOctaveTaperWeight`), and
`research/mathlib_kb/04_discovered_patterns.md` first!

Verified with **`0` violations** across all assertions in `research/scratch/wave27_narrow_band_duality_and_endgame.py`
and `research/scratch/wave27_gate0_t122_t125.py`:
Eliminates **100% of the `16 / 105 H` harmonic taper penalty** in `T121.4` (`upgrading the full-octave (D₁, 2 D₁]
smooth-tapered Wheel-210 gateway from (7 / 10) * H all the way to (19 / 20) * H = 0.95 H!`) AND proves the universal
two-sided identity `S_tap(n) = -(Δψ(U_n) - Δψ(p_n)) + o(H)` across all `n : ℕ`:
1. `div_div_self_eq_of_mul_succ_le`: Whenever `1 ≤ D` and `D * (D + 1) ≤ p`, `p / (p / D) = D` with zero rounding error!
2. `andricaOctaveTaperWeight_eq_sum_Ico`: Exact discrete Cesàro average identity:
   for all `1 ≤ D₁` and `d : ℕ`, `andricaOctaveTaperWeight D₁ d = (∑ D ∈ Finset.Ico D₁ (2 * D₁), if d ≤ D then (1 : ℝ) else 0) / (D₁ : ℝ)`.
3. `exists_wheel210_octaveTaper_abs_add_chebyshevPsiRemainder_le_of_single`:
   Averaging the `16`-divisor `Wheel-210` hyperbola cancellation across `D ∈ Finset.Ico D₁ (2 * D₁)` (`using K₁ at D = D₁`
   and `K_D := p_n / D < K₁ ≤ (p_n / 210)^θ` for all `D ∈ Finset.Ico (D₁ + 1) (2 * D₁)`!) proves unconditionally for every `ε > 0`:
   `|(∑ d ∈ (Icc 11 (2 * D₁)).filter (Nat.Coprime · 210), w_oct(d) * (Δψ(U_n / d) - Δψ(p_n / d))) + (Δψ(U_n) - Δψ(p_n))| ≤ ε * H`!
4. `exists_unconditional_wheel210_nine_sixteenths_zeroLoss_octaveTapered_gateway`:
   Zero-loss **`(19 / 20) * H = 0.95 H`** upgrade of `Gateway 3P⁶` at `θ = 9 / 16`!

Complete Proof Guide:
1. **`div_div_self_eq_of_mul_succ_le` (~15 lines)**:
   - Set `K := p / D`.
   - Upper bound `p / K ≤ D`: since `p < D * (K + 1) = (D + 1) * K`? Wait: `Nat.lt_mul_div_succ p hD` says `p < D * (K + 1)`.
     Wait: we want `p < K * (D + 1)`! Check: from `p < D * (K + 1) = D * K + D`, could `K = 0`?
     Since `D ≤ D * (D + 1) ≤ p`, `1 ≤ p / D = K` (`Nat.div_pos`).
     Wait: why is `p < K * (D + 1)` when `D * (D + 1) ≤ p`?!
     Because `D * (K + 1) ≤ K * (D + 1) ⟺ D ≤ K`!!
     CHECK THAT: `D * K + D ≤ K * D + K ⟺ D ≤ K = p / D ⟺ D * D ≤ p` (`which holds since D * D ≤ D * (D + 1) ≤ p`!)!
     Wait: if `D = K` (`when D^2 ≤ p < D(D + 1)`? Excluded since `D * (D + 1) ≤ p`, which gives `D + 1 ≤ p / D = K`!!)!
     EVEN CLEANER: since `D * (D + 1) ≤ p`, `D + 1 ≤ p / D = K` (`Nat.le_div_iff_mul_le hD` + `mul_comm`)!
     Then `p < D * (K + 1) = D * K + D < D * K + K = K * (D + 1)` (`nlinarith`!), so `p / K < D + 1` (`Nat.div_lt_iff_lt_mul`),
     while `D * K ≤ p` (`Nat.mul_div_le`) gives `D ≤ p / K` (`Nat.le_div_iff_mul_le`), hence `p / K = D` (`omega`)!! (`12` lines!)

2. **`andricaOctaveTaperWeight_eq_sum_Ico` (~30 lines)**:
   - Unfold `andricaOctaveTaperWeight`:
     * **Case 1 (`d ≤ D₁`)**: every `D ∈ Finset.Ico D₁ (2 * D₁)` has `d ≤ D`, so `∑ ... = (Finset.Ico D₁ (2 * D₁)).card = 2 * D₁ - D₁ = D₁`, and `(D₁ : ℝ) / (D₁ : ℝ) = 1` (`div_self`)!
     * **Case 2 (`¬d ≤ D₁` and `d ≤ 2 * D₁`)**: `D₁ < d ≤ 2 * D₁`, so `(Finset.Ico D₁ (2 * D₁)).filter (fun D ↦ d ≤ D) = Finset.Ico d (2 * D₁)` (`ext D; simp; omega`), whose card is `2 * D₁ - d`, cast is `2 * (D₁ : ℝ) - (d : ℝ)` (`Nat.cast_sub`), giving `(2 * D₁ - d) / D₁`!
     * **Case 3 (`2 * D₁ < d`)**: no `D ∈ Finset.Ico D₁ (2 * D₁)` has `d ≤ D`, sum is `0`, `0 / D₁ = 0`!

3. **Uniform-in-`K` Helper for Step 3 (~160 lines, adapting `T119.2` + `T119.3`)**:
   - Prove a private lemma `abs_wheel210_sharp_of_K_le`:
     Given `hsingle` (`with constant C > 0`), `ε' > 0`, and `D₀` from Mertens at `ε' / 256` (`max D_m (max 16 (Nat.ceil (256 / ε') + 2))`):
     whenever `n` is large enough (`independently of K!`) AND **`K : ℕ` satisfies `(1 / 3 : ℝ) * (((p / 210 : ℕ) : ℝ) ^ θ) ≤ (K : ℝ)` AND `(K : ℝ) ≤ ((p / 210 : ℕ) : ℝ) ^ θ`**,
     let `D := p / K`: then
     `|(chebyshevPsiRemainder (U : ℝ) - chebyshevPsiRemainder (p : ℝ)) + ∑ d ∈ (Finset.Icc 11 D).filter (fun d ↦ Nat.Coprime d 210), (chebyshevPsiRemainder ((U : ℝ) / (d : ℝ)) - chebyshevPsiRemainder ((p : ℝ) / (d : ℝ)))| ≤ ε' * (H : ℝ)`!
   - Why `(1 / 3 : ℝ) * (p / 210)^θ ≤ K ≤ (p / 210)^θ` makes EVERYTHING uniform in `K` in one shot:
     * Because `K ≥ (1 / 3) * (p / 210)^θ` and `K ≤ (p / 210)^θ`, BOTH `K ≥ D₀`, `L_g / K ≥ (p / 210) / (p / 210)^θ = (p / 210)^(1 - θ) ≥ D₀`, AND `H < K` hold **simultaneously for ALL such `K` and ALL `1 ≤ g ≤ 210`** from a SINGLE threshold `N₀` on `p_n` (`zero K-dependence in N₀`!)!
     * For each `g ∈ (210 : ℕ).divisors` (`including g = 1`!): the exact proof of `T119.2` (`Wheel210ZeroCollarChebyshevGateway.lean` lines `180–900`) gives `|∑ e ∈ Finset.Icc 1 (D / g), f (g * e)| ≤ (ε' / 16) * H`!
     * Multiply by `μ(g)` (`|μ(g)| ≤ 1`) and sum over ALL `16` elements `g ∈ (210 : ℕ).divisors`:
       Notice for `g ∈ (210 : ℕ).divisors` and `e ∈ Finset.Icc 1 (D / g)`, `d := g * e` ranges over `Finset.Icc 1 D` (`with g ∣ d`)!
       By `sum_moebius_divisors_210_dvd_eq`, `∑ d ∈ Finset.Icc 1 D, (∑_{g ∣ gcd(d, 210)} μ(g)) * f d = ∑ d ∈ (Finset.Icc 1 D).filter (Nat.Coprime · 210), f d`!
       And on `1 ≤ d ≤ 10`, ONLY `d = 1` has `Nat.Coprime d 210` (`f 1 = Δψ(U) - Δψ(p)` since `(U : ℝ) / 1 = U` and `(p : ℝ) / 1 = p`!)!
       So `(Finset.Icc 1 D).filter (Nat.Coprime · 210) = insert 1 ((Finset.Icc 11 D).filter (Nat.Coprime · 210))`, giving `|f 1 + sharp_sum(D)| ≤ 16 * (ε' / 16) * H = ε' * H`!
   - **Now average over `D ∈ Finset.Ico D₁ (2 * D₁)`**:
     * Set `K₁ := Nat.floor (((p / 210 : ℕ) : ℝ) ^ θ)`, `D₁ := p / K₁`.
     * For `D = D₁`: `K := K₁` satisfies `(1/3) * (p/210)^θ ≤ K₁ ≤ (p/210)^θ` and `p / K₁ = D₁`!
     * For `D ∈ Finset.Ico (D₁ + 1) (2 * D₁)`: set `K_D := p / D`!
       - Since `D₁ + 1 ≤ D`, `K_D * (D₁ + 1) ≤ K_D * D ≤ p < K₁ * (D₁ + 1)` (`Nat.lt_mul_div_succ`), so `K_D < K₁ ≤ (p / 210)^θ`!
       - Since `D < 2 * D₁ ≤ 2 * (p / K₁)`, `K_D = p / D ≥ p / (2 * D₁) ≥ (1 / 3) * (p / 210)^θ` (`eventually, since p / (2 * (p / K₁)) ≥ K₁ / 2 - 1 ≥ (1/3) * (p/210)^θ`!)!
       - Since `1 - θ < 1 / 2` (`because 1 / 2 < θ`!), `2 * (1 - θ) < 1`, so eventually `(2 * D₁) * (2 * D₁ + 1) ≤ p`, giving **`p / K_D = D`** by `div_div_self_eq_of_mul_succ_le`!
     * Rewrite `S_tap(n) = (1 / (D₁ : ℝ)) * ∑ D ∈ Finset.Ico D₁ (2 * D₁), sharp_sum(D)` via `andricaOctaveTaperWeight_eq_sum_Ico` + `Finset.sum_comm`, and average the `D₁` triangle inequalities `|f 1 + sharp_sum(D)| ≤ ε * H`!

4. **`exists_unconditional_wheel210_nine_sixteenths_zeroLoss_octaveTapered_gateway` (~45 lines)**:
   - Combine Step 3 (`at θ = 9 / 16, δ = 3 / 2000, ε = 1 / 40`) with `AndricaAt n` (`if ¬AndricaAt n`, `(p_n, U_n]` is prime-free; wait: even simpler, apply `exists_unconditional_floorFree_chebyshevRemainder_gateway`? No, we can prove directly in 25 lines using `psi_sub_psi_le_of_primeFree_general` from `QuarterLineSelberg.lean` OR `SelbergBridgeDischarge.lean` — check! Or even simpler: apply Step 3 at `D₁` sharp AND `S_tap`! Wait: `|S_tap + f 1| ≤ (1 / 80) * H` AND `|S_sharp(D₁) + f 1| ≤ (1 / 80) * H` gives **`|S_tap - S_sharp(D₁)| ≤ (1 / 40) * H`** BY TRIANGLE INEQUALITY, SO `S_tap ≤ (19 / 20) * H`? Wait: `T119.5` has `(9 / 10) * H`, whereas if we want **`(19 / 20) * H = 0.95 H`**, check `QuarterLineSelberg.psi_sub_psi_le_of_primeFree_general` or `ZeroCancellation` (`if ¬AndricaAt n`, no primes in `(p, U]`, so `Chebyshev.theta U = Chebyshev.theta p`, and `ψ(U) - ψ(p) = (ψ(U) - θ(U)) - (ψ(p) - θ(p)) ≤ ψ(U) - θ(U) ≤ 2 * √U * log U`? Wait: `2 * √U * log U` is NOT `o(H)` — `ψ(U) - ψ(p)` IS `≤ 2 * (log U)^2 = o(H)` by `SelbergBridgeDischarge.psi_sub_psi_le_of_primeFree_mul_sq`!!)!
   - CHECK `SelbergBridgeDischarge.lean` (`psi_sub_psi_le_of_primeFree_mul_sq`) via `kb_search.py`! It bounds `ψ(b) - ψ(a) ≤ ... * (log b)^2 = o(H)` whenever `b - a ≤ C * √a` (`e.g. C = 3`, which holds since `H ≤ 3 * √p`!), so under `¬AndricaAt n`, `f 1 = (ψ(U) - ψ(p)) - H ≤ -(39 / 40) * H`, hence `S_tap ≤ (19 / 20) * H` contradicts `|S_tap + f 1| ≤ (1 / 40) * H` (`since S_tap + f 1 ≤ (19/20 - 39/40) H = -(1/40) H`, take `ε = 1 / 80`!)!!

Do NOT edit any other file. Keep every `theorem` signature below byte-for-byte identical.
No `sorry`, no `axiom`, no `native_decide`.
-/

namespace Andrica

/-- **T122.1 (Exact Integer Quotient Inversion Below `√p`)**:
Whenever `1 ≤ D` and `D * (D + 1) ≤ p`, `p / (p / D) = D` holds with zero floor rounding error. -/
theorem div_div_self_eq_of_mul_succ_le {p D : ℕ} (hD : 1 ≤ D) (h : D * (D + 1) ≤ p) :
    p / (p / D) = D := by
  set K := p / D
  have hD_pos : 0 < D := by omega
  have hDK_le : D + 1 ≤ K :=
    (Nat.le_div_iff_mul_le hD_pos).mpr (by nlinarith only [h])
  have hK_pos : 0 < K := by omega
  have hp_lt : p < D * (K + 1) := Nat.lt_mul_div_succ p hD_pos
  have hlt_mul : p < (D + 1) * K := by nlinarith only [hp_lt, hDK_le]
  have hdiv_lt : p / K < D + 1 := (Nat.div_lt_iff_lt_mul hK_pos).mpr hlt_mul
  have hmul_le : D * K ≤ p := Nat.mul_div_le p D
  have hle_div : D ≤ p / K := (Nat.le_div_iff_mul_le hK_pos).mpr (by nlinarith only [hmul_le])
  omega

/-- **T122.2 (Exact Discrete Cesàro Identity for `andricaOctaveTaperWeight`)**:
For every `1 ≤ D₁` and `d : ℕ`, the full-octave Fejér taper `(2 D₁ - d) / D₁` equals the uniform average
of sharp cutoff indicators `1_{d ≤ D}` over `D ∈ Finset.Ico D₁ (2 * D₁)`. -/
theorem andricaOctaveTaperWeight_eq_sum_Ico {D₁ : ℕ} (hD₁ : 1 ≤ D₁) (d : ℕ) :
    andricaOctaveTaperWeight D₁ d =
      (∑ D ∈ Finset.Ico D₁ (2 * D₁), if d ≤ D then (1 : ℝ) else 0) / (D₁ : ℝ) := by
  have hD₁_pos : (0 : ℝ) < (D₁ : ℝ) := by exact_mod_cast hD₁
  have hsum : (∑ D ∈ Finset.Ico D₁ (2 * D₁), if d ≤ D then (1 : ℝ) else 0) =
      (((Finset.Ico D₁ (2 * D₁)).filter (fun D ↦ d ≤ D)).card : ℝ) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [hsum]
  unfold andricaOctaveTaperWeight
  split_ifs with hd1 hd2
  · have hfilt : (Finset.Ico D₁ (2 * D₁)).filter (fun D ↦ d ≤ D) = Finset.Ico D₁ (2 * D₁) := by
      rw [Finset.filter_eq_self]
      intro D hD
      rw [Finset.mem_Ico] at hD
      omega
    rw [hfilt, Nat.card_Ico, show 2 * D₁ - D₁ = D₁ by omega, div_self hD₁_pos.ne']
  · have hfilt : (Finset.Ico D₁ (2 * D₁)).filter (fun D ↦ d ≤ D) = Finset.Ico d (2 * D₁) := by
      ext D
      simp only [Finset.mem_filter, Finset.mem_Ico]
      omega
    rw [hfilt, Nat.card_Ico, Nat.cast_sub hd2]
    push_cast
    rfl
  · have hfilt : (Finset.Ico D₁ (2 * D₁)).filter (fun D ↦ d ≤ D) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro D hD
      rw [Finset.mem_Ico] at hD
      omega
    rw [hfilt, Finset.card_empty, Nat.cast_zero, zero_div]

private lemma psi_Ioc_sub_t122 {a b : ℕ} (hab : a ≤ b) :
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

private lemma abs_cofactor_Icc_sub_chebyshevPsiRemainder_le_t122
    {θ : ℝ} (hθ_lo : 1 / 2 < θ) (hθ_hi : θ < 1)
    {L U K a : ℕ} (ha1 : 1 ≤ a)
    (hL_ge1 : 1 ≤ L) (hLU : L ≤ U) (hU_le : U ≤ 2 * L)
    (hK_pos : 0 < K) (hH_lt_K : U - L < K) (ha_le_LK : a ≤ L / K)
    {C_H : ℝ} (hC_H_ge1 : 1 ≤ C_H) (hH_le : ((U - L : ℕ) : ℝ) ≤ C_H * Real.sqrt (L : ℝ))
    (hK_le_rpow : (K : ℝ) ≤ (L : ℝ) ^ θ) :
    |(∑ d ∈ Finset.Icc a (U / K),
        ((Chebyshev.psi ((U / d : ℕ) : ℝ) -
            Chebyshev.psi ((max K (L / d) : ℕ) : ℝ)) -
          ((U - L : ℕ) : ℝ) / (d : ℝ))) -
      (∑ d ∈ Finset.Icc a (L / K),
        (chebyshevPsiRemainder ((U : ℝ) / (d : ℝ)) -
          chebyshevPsiRemainder ((L : ℝ) / (d : ℝ))))| ≤
      (4 * C_H / (1 - θ)) * (L : ℝ) ^ (1 / 2 - (1 - θ) / 2 : ℝ) := by
  have _ := ha1
  have _ := ha_le_LK
  set H := U - L
  set η : ℝ := (1 - θ) / 2
  have hη_eq : η = (1 - θ) / 2 := rfl
  have hη_pos : 0 < η := by linarith only [hθ_hi, hη_eq]
  have hη_lt : η < 1 / 4 := by linarith only [hθ_lo, hη_eq]
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  have hL1_le : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL_ge1
  have hK_pos_R : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK_pos
  have hL_div_le_U_div : L / K ≤ U / K := Nat.div_le_div_right hLU
  have hU_div_le : U / K ≤ L / K + 1 := by
    have hL_lt : L < K * (L / K + 1) := Nat.lt_mul_div_succ L hK_pos
    have hU_lt : U < (L / K + 2) * K := by
      have : U < L + K := by omega
      nlinarith
    have hdiv_lt : U / K < L / K + 2 := (Nat.div_lt_iff_lt_mul hK_pos).mpr hU_lt
    omega
  have hcongr :
      (∑ d ∈ Finset.Icc a (L / K),
        ((Chebyshev.psi ((U / d : ℕ) : ℝ) -
            Chebyshev.psi ((max K (L / d) : ℕ) : ℝ)) -
          (H : ℝ) / (d : ℝ))) =
      (∑ d ∈ Finset.Icc a (L / K),
        (chebyshevPsiRemainder ((U : ℝ) / (d : ℝ)) -
          chebyshevPsiRemainder ((L : ℝ) / (d : ℝ)))) := by
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    rw [Finset.mem_Icc] at hd
    have hd_pos : 0 < d := by omega
    have hK_le_Ld : K ≤ L / d := by
      have hdK : d * K ≤ L := (Nat.le_div_iff_mul_le hK_pos).mp hd.2
      exact (Nat.le_div_iff_mul_le hd_pos).mpr (by linarith)
    rw [max_eq_right hK_le_Ld]
    exact psi_div_natCast_sub_eq_chebyshevPsiRemainder_diff (by omega : 1 ≤ d) hLU
  have hsplit : U / K = L / K ∨ U / K = L / K + 1 := by omega
  rcases hsplit with heq | hsucc
  · rw [heq, hcongr, sub_self, abs_zero]
    positivity
  · set dstar := L / K + 1
    have hIcc_eq : Finset.Icc a (U / K) = insert dstar (Finset.Icc a (L / K)) := by
      rw [hsucc]
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hdstar_not_mem : dstar ∉ Finset.Icc a (L / K) := by
      simp only [Finset.mem_Icc, dstar]
      omega
    rw [hIcc_eq, Finset.sum_insert hdstar_not_mem, hcongr, add_sub_cancel_right]
    set M := max K (L / dstar)
    have hdstar_pos : 0 < dstar := by omega
    have hK_le_Ud : K ≤ U / dstar := by
      have h1 : dstar * K ≤ U := by
        rw [← hsucc]
        exact Nat.div_mul_le_self U K
      exact (Nat.le_div_iff_mul_le hdstar_pos).mpr (by linarith)
    have hL_le_Ud : L / dstar ≤ U / dstar := Nat.div_le_div_right hLU
    have hM_le_Ud : M ≤ U / dstar := max_le hK_le_Ud hL_le_Ud
    have hK_le_M : K ≤ M := le_max_left K (L / dstar)
    have hpsi_eq : Chebyshev.psi ((U / dstar : ℕ) : ℝ) - Chebyshev.psi (M : ℝ) =
        ∑ k ∈ Finset.Ioc M (U / dstar), ArithmeticFunction.vonMangoldt k :=
      (psi_Ioc_sub_t122 hM_le_Ud).symm
    have hpsi_nonneg : 0 ≤ Chebyshev.psi ((U / dstar : ℕ) : ℝ) - Chebyshev.psi (M : ℝ) := by
      rw [hpsi_eq]
      exact Finset.sum_nonneg fun k _ ↦ ArithmeticFunction.vonMangoldt_nonneg
    have hlog_U : Real.log (U : ℝ) ≤ (2 / η) * (L : ℝ) ^ η := by
      have hU_pos : (0 : ℝ) < (U : ℝ) := by exact_mod_cast (by omega : 0 < U)
      have hU_le_R : (U : ℝ) ≤ 2 * (L : ℝ) := by exact_mod_cast hU_le
      have h1 : Real.log (U : ℝ) ≤ Real.log (2 * (L : ℝ)) := Real.log_le_log hU_pos hU_le_R
      have h2 : Real.log (2 * (L : ℝ)) = (1 / η) * Real.log ((2 * (L : ℝ)) ^ η) := by
        rw [Real.log_rpow (by positivity)]
        field_simp [hη_pos.ne']
      have h3 : Real.log ((2 * (L : ℝ)) ^ η) ≤ (2 * (L : ℝ)) ^ η :=
        Real.log_le_self (by positivity)
      have h4 : (2 * (L : ℝ)) ^ η = (2 : ℝ) ^ η * (L : ℝ) ^ η :=
        Real.mul_rpow (by norm_num) hL_pos.le
      have h5 : (2 : ℝ) ^ η ≤ 2 := by
        simpa using Real.rpow_le_rpow_of_exponent_le
          (by norm_num : (1 : ℝ) ≤ 2) (by linarith only [hη_lt] : η ≤ 1)
      have h6 : (1 / η) * ((2 * (L : ℝ)) ^ η) ≤ (2 / η) * (L : ℝ) ^ η := by
        rw [h4]
        have hLη_nn : 0 ≤ (L : ℝ) ^ η := Real.rpow_nonneg hL_pos.le η
        have h1η_nn : 0 ≤ 1 / η := by positivity
        calc (1 / η) * ((2 : ℝ) ^ η * (L : ℝ) ^ η)
            ≤ (1 / η) * (2 * (L : ℝ) ^ η) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h5 hLη_nn) h1η_nn
          _ = (2 / η) * (L : ℝ) ^ η := by ring
      have h1η_nn : 0 ≤ 1 / η := by positivity
      linarith only [h1, h2, h6, mul_le_mul_of_nonneg_left h3 h1η_nn]
    have hdstar_ge : (L : ℝ) ^ (1 - θ : ℝ) ≤ (dstar : ℝ) := by
      have hL_lt_Kd : L < K * dstar := Nat.lt_mul_div_succ L hK_pos
      have hL_lt_Kd_R : (L : ℝ) < (K : ℝ) * (dstar : ℝ) := by exact_mod_cast hL_lt_Kd
      have h1 : (L : ℝ) / (K : ℝ) < (dstar : ℝ) := (div_lt_iff₀ hK_pos_R).mpr (by linarith only [hL_lt_Kd_R])
      have h2 : (L : ℝ) ^ (1 - θ : ℝ) ≤ (L : ℝ) / (K : ℝ) := by
        have ha : (L : ℝ) / (L : ℝ) ^ θ ≤ (L : ℝ) / (K : ℝ) :=
          div_le_div_of_nonneg_left hL_pos.le hK_pos_R hK_le_rpow
        have hb : (L : ℝ) / (L : ℝ) ^ θ = (L : ℝ) ^ (1 - θ : ℝ) := by
          rw [show (L : ℝ) / (L : ℝ) ^ θ =
              (L : ℝ) ^ (1 : ℝ) / (L : ℝ) ^ θ by rw [Real.rpow_one],
            ← Real.rpow_sub hL_pos]
        linarith only [ha, hb]
      linarith only [h1, h2]
    have hH_div_dstar : (H : ℝ) / (dstar : ℝ) ≤ C_H * (L : ℝ) ^ (θ - 1 / 2 : ℝ) := by
      have hL_exp_pos : (0 : ℝ) < (L : ℝ) ^ (1 - θ : ℝ) := Real.rpow_pos_of_pos hL_pos _
      have h1 : (H : ℝ) / (dstar : ℝ) ≤ (C_H * Real.sqrt (L : ℝ)) / (L : ℝ) ^ (1 - θ : ℝ) :=
        div_le_div₀ (by positivity) hH_le hL_exp_pos hdstar_ge
      have h2 : (C_H * Real.sqrt (L : ℝ)) / (L : ℝ) ^ (1 - θ : ℝ) =
          C_H * (L : ℝ) ^ (θ - 1 / 2 : ℝ) := by
        rw [Real.sqrt_eq_rpow, mul_div_assoc, ← Real.rpow_sub hL_pos]
        congr 2
        ring
      linarith only [h1, h2]
    have hcount_le : ((U / dstar - M : ℕ) : ℝ) ≤ (H : ℝ) / (dstar : ℝ) := by
      have hmul_le : (U / dstar - K) * dstar ≤ H := by
        have h1 : (U / dstar - K) * dstar = (U / dstar) * dstar - K * dstar :=
          Nat.sub_mul (U / dstar) K dstar
        have h2 : (U / dstar) * dstar ≤ U := Nat.div_mul_le_self U dstar
        have hL_lt_Kd : L < K * dstar := Nat.lt_mul_div_succ L hK_pos
        omega
      have hsub_le : U / dstar - M ≤ U / dstar - K := Nat.sub_le_sub_left hK_le_M _
      have hmul_le_R : ((U / dstar - M : ℕ) : ℝ) * (dstar : ℝ) ≤ (H : ℝ) := by
        have h_nat : (U / dstar - M) * dstar ≤ H :=
          le_trans (Nat.mul_le_mul_right dstar hsub_le) hmul_le
        exact_mod_cast h_nat
      have hdstar_pos_R : (0 : ℝ) < (dstar : ℝ) := by exact_mod_cast hdstar_pos
      exact (le_div_iff₀ hdstar_pos_R).mpr hmul_le_R
    have hcoef_eq : (4 * C_H / (1 - θ)) = (2 * C_H) / η := by
      dsimp only [η]
      field_simp [(by linarith only [hθ_hi] : (1 - θ : ℝ) ≠ 0)]
      ring
    have hexp_eq : (θ - 1 / 2 : ℝ) + η = 1 / 2 - η := by
      dsimp only [η]
      ring
    have hpsi_le : Chebyshev.psi ((U / dstar : ℕ) : ℝ) - Chebyshev.psi (M : ℝ) ≤
        (4 * C_H / (1 - θ)) * (L : ℝ) ^ (1 / 2 - η : ℝ) := by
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
          (C_H * (L : ℝ) ^ (θ - 1 / 2 : ℝ)) * ((2 / η) * (L : ℝ) ^ η) := by
        refine mul_le_mul (le_trans hcount_le hH_div_dstar) hlog_U ?_ (by positivity)
        exact Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ U))
      have h2 : (C_H * (L : ℝ) ^ (θ - 1 / 2 : ℝ)) * ((2 / η) * (L : ℝ) ^ η) =
          (4 * C_H / (1 - θ)) * (L : ℝ) ^ (1 / 2 - η : ℝ) := by
        rw [hcoef_eq, ← hexp_eq, Real.rpow_add hL_pos]
        ring
      linarith only [hsum_le, h1, h2]
    have hpow_le : (L : ℝ) ^ (θ - 1 / 2 : ℝ) ≤ (L : ℝ) ^ (1 / 2 - η : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hL1_le (by linarith only [hθ_hi, hη_eq])
    have hC_H_le : C_H ≤ 4 * C_H / (1 - θ) := by
      have h4_le : 1 ≤ 4 / (1 - θ) := by
        rw [one_le_div (by linarith only [hθ_hi])]
        linarith only [hθ_lo, hθ_hi]
      calc C_H = C_H * 1 := (mul_one C_H).symm
        _ ≤ C_H * (4 / (1 - θ)) := mul_le_mul_of_nonneg_left h4_le (by positivity)
        _ = 4 * C_H / (1 - θ) := by ring
    have hH_div_le : (H : ℝ) / (dstar : ℝ) ≤ (4 * C_H / (1 - θ)) * (L : ℝ) ^ (1 / 2 - η : ℝ) :=
      hH_div_dstar.trans (mul_le_mul hC_H_le hpow_le (by positivity) (by positivity))
    have hH_div_nonneg : 0 ≤ (H : ℝ) / (dstar : ℝ) := by positivity
    rw [abs_le]
    constructor <;> linarith only [hpsi_nonneg, hpsi_le, hH_div_le, hH_div_nonneg]

private lemma exists_scaled_interval_chebyshevPsiRemainder_abs_sum_le_uniform_K
    {θ δ : ℝ} (hθ_lo : 1 / 2 < θ) (hθ_hi : θ < 1)
    (hδ_pos : 0 < δ) (hδ_hi : δ < 1 / 2)
    (hsingle : ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 1 ≤ X →
      ∀ K : ℕ, (K : ℝ) ≤ (X : ℝ) ^ θ →
        |∑ k ∈ Finset.Icc 2 K,
          ArithmeticFunction.vonMangoldt k * (Int.fract ((X : ℝ) / (k : ℝ)) - 1 / 2)| ≤
          C * (X : ℝ) ^ (1 / 2 - δ : ℝ))
    {g : ℕ} (hg_lo : 1 ≤ g) (hg_hi : g ≤ 210)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → ∀ K : ℕ,
      (1 / 3 : ℝ) * (((nthPrime n / 210 : ℕ) : ℝ) ^ θ) ≤ (K : ℝ) →
      (K : ℝ) ≤ (((nthPrime n / 210 : ℕ) : ℝ) ^ θ) →
      |∑ e ∈ Finset.Icc 1 ((nthPrime n / K) / g),
        (chebyshevPsiRemainder ((counterexampleUpper n : ℝ) / ((g * e : ℕ) : ℝ)) -
          chebyshevPsiRemainder ((nthPrime n : ℝ) / ((g * e : ℕ) : ℝ)))| ≤
        ε * (andricaSpan n : ℝ) := by
  obtain ⟨C, hC_pos, hC⟩ := hsingle
  have hmert_tend :=
    Metric.tendsto_atTop.mp tendsto_sum_vonMangoldt_div_sub_log_neg_eulerMascheroni
      (ε / 24 : ℝ) (by positivity)
  obtain ⟨D_m, hD_m⟩ := hmert_tend
  set D₀ : ℕ := max D_m (max 16 (Nat.ceil (24 / ε) + 2))
  have hMert_abs : ∀ K' D' : ℕ, D₀ ≤ K' → D₀ ≤ D' →
      |(∑ k ∈ Finset.Icc 2 K', ArithmeticFunction.vonMangoldt k / (k : ℝ)) +
          (∑ d ∈ Finset.Icc 1 D', (1 : ℝ) / (d : ℝ)) -
        (Real.log (K' : ℝ) + Real.log (D' : ℝ))| ≤ ε / 12 := by
    intro K' D' hK' hD'
    have hK'_ge_Dm : D_m ≤ K' := le_trans (le_max_left _ _) hK'
    have hD'_ge_ceil : Nat.ceil (24 / ε) + 2 ≤ D' :=
      le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hD'
    have hD'_ge1 : 1 ≤ D' := by omega
    have h1 := hD_m K' hK'_ge_Dm
    rw [Real.dist_eq] at h1
    have h2 := abs_sum_Icc_inv_sub_log_sub_eulerMascheroni_le hD'_ge1
    have hD'_pos : (0 : ℝ) < (D' : ℝ) := by exact_mod_cast (by omega : 0 < D')
    have hceil_le : (24 / ε : ℝ) ≤ (D' : ℝ) := by
      have h24 : (24 / ε : ℝ) ≤ (Nat.ceil (24 / ε) : ℝ) := Nat.le_ceil _
      have hD'_cast : ((Nat.ceil (24 / ε) : ℕ) : ℝ) ≤ (D' : ℝ) := by
        exact_mod_cast (by omega : Nat.ceil (24 / ε) ≤ D')
      linarith only [h24, hD'_cast]
    have hinv_le : 1 / (D' : ℝ) ≤ ε / 24 := by
      have h24_eq : 1 / (ε / 24) = 24 / ε := by ring
      exact (one_div_le hD'_pos (by positivity)).mpr (by linarith only [hceil_le, h24_eq])
    have h1' := abs_lt.mp h1
    have h2' := abs_le.mp h2
    rw [abs_le]
    constructor <;> linarith only [h1'.1, h1'.2, h2'.1, h2'.2, hinv_le]
  set η : ℝ := (1 - θ) / 2
  have hη_eq : η = (1 - θ) / 2 := rfl
  have hη_pos : 0 < η := by linarith only [hθ_hi, hη_eq]
  have hp_atTop : Filter.Tendsto (fun n : ℕ ↦ (nthPrime n : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop.comp
      (Nat.nth_strictMono Nat.infinite_setOfPred_prime).tendsto_atTop
  have hL210_atTop : Filter.Tendsto (fun n : ℕ ↦ ((nthPrime n / 210 : ℕ) : ℝ))
      Filter.atTop Filter.atTop := by
    refine Filter.tendsto_atTop_atTop.mpr fun B ↦ ?_
    obtain ⟨M, hM⟩ := Filter.tendsto_atTop_atTop.mp hp_atTop (210 * B + 210)
    refine ⟨M, fun n hn ↦ ?_⟩
    have h1 := hM n hn
    have h2 : (nthPrime n : ℝ) ≤ 210 * ((nthPrime n / 210 : ℕ) : ℝ) + 209 := by
      have : nthPrime n ≤ 210 * (nthPrime n / 210) + 209 := by omega
      exact_mod_cast this
    linarith only [h1, h2]
  have hL210_θ_atTop : Filter.Tendsto (fun n : ℕ ↦ ((nthPrime n / 210 : ℕ) : ℝ) ^ θ)
      Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by linarith only [hθ_lo] : 0 < θ)).comp hL210_atTop
  have hL210_1θ_atTop : Filter.Tendsto (fun n : ℕ ↦ ((nthPrime n / 210 : ℕ) : ℝ) ^ (1 - θ : ℝ))
      Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by linarith only [hθ_hi] : 0 < 1 - θ)).comp hL210_atTop
  have hL210_θhalf_atTop : Filter.Tendsto (fun n : ℕ ↦ ((nthPrime n / 210 : ℕ) : ℝ) ^ (θ - 1 / 2 : ℝ))
      Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by linarith only [hθ_lo] : 0 < θ - 1 / 2)).comp hL210_atTop
  have hL210_η_atTop : Filter.Tendsto (fun n : ℕ ↦ ((nthPrime n / 210 : ℕ) : ℝ) ^ η)
      Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop hη_pos).comp hL210_atTop
  have hp_38_atTop : Filter.Tendsto (fun n : ℕ ↦ (nthPrime n : ℝ) ^ (3 / 8 : ℝ))
      Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 8)).comp hp_atTop
  have hp_delta_atTop : Filter.Tendsto (fun n : ℕ ↦ (nthPrime n : ℝ) ^ δ)
      Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop hδ_pos).comp hp_atTop
  have hev : ∀ᶠ n in Filter.atTop,
      ((420 : ℝ) ≤ ((nthPrime n / 210 : ℕ) : ℝ) ∧
      3 * (D₀ : ℝ) ≤ ((nthPrime n / 210 : ℕ) : ℝ) ^ θ ∧
      (D₀ : ℝ) + 1 ≤ ((nthPrime n / 210 : ℕ) : ℝ) ^ (1 - θ : ℝ) ∧
      (200 : ℝ) ≤ ((nthPrime n / 210 : ℕ) : ℝ) ^ (θ - 1 / 2 : ℝ)) ∧
      ((400 : ℝ) / (ε * (1 - θ)) ≤ ((nthPrime n / 210 : ℕ) : ℝ) ^ η ∧
      32 / ε + 12 / ε ≤ (nthPrime n : ℝ) ^ (3 / 8 : ℝ) ∧
      12 * C / ε ≤ (nthPrime n : ℝ) ^ δ ∧
      8500 / ε + 25 ≤ Real.sqrt (nthPrime n : ℝ)) := by
    have hsqrt_atTop : Filter.Tendsto (fun n : ℕ ↦ Real.sqrt (nthPrime n : ℝ))
        Filter.atTop Filter.atTop := by
      simp_rw [Real.sqrt_eq_rpow]
      exact (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp hp_atTop
    exact ((hL210_atTop.eventually_ge_atTop 420).and
      ((hL210_θ_atTop.eventually_ge_atTop (3 * (D₀ : ℝ))).and
        ((hL210_1θ_atTop.eventually_ge_atTop ((D₀ : ℝ) + 1)).and
          (hL210_θhalf_atTop.eventually_ge_atTop 200)))).and
      ((hL210_η_atTop.eventually_ge_atTop (400 / (ε * (1 - θ)))).and
        ((hp_38_atTop.eventually_ge_atTop (32 / ε + 12 / ε)).and
          ((hp_delta_atTop.eventually_ge_atTop (12 * C / ε)).and
            (hsqrt_atTop.eventually_ge_atTop (8500 / ε + 25)))))
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hev
  refine ⟨N₀, fun n hn K hK_lo hK_hi ↦ ?_⟩
  rcases hN₀ n hn with ⟨⟨hL210_420, hL210_θ_ge, hL210_1θ_ge, hL210_θhalf_ge⟩,
    ⟨hL210_η_ge, hp_38_ge, hp_delta_ge, hsqrt_ge⟩⟩
  set p := nthPrime n
  set U := counterexampleUpper n
  set H := andricaSpan n
  set L210 := p / 210
  set D := p / K
  set L_g := p / g
  set U_g := U / g
  set H_g := U_g - L_g
  set E_g := L_g / K
  set D_g' := U_g / K
  have hEg_eq : D / g = E_g := by
    dsimp only [D, E_g, L_g]
    rw [Nat.div_div_eq_div_mul, mul_comm, ← Nat.div_div_eq_div_mul]
  rw [hEg_eq]
  have hp_pos : (0 : ℝ) < (p : ℝ) := by
    have : 2 ≤ p := two_le_nthPrime n
    exact_mod_cast (by omega : 0 < p)
  have hp_ge1 : (1 : ℝ) ≤ (p : ℝ) := by
    have : 2 ≤ p := two_le_nthPrime n
    exact_mod_cast (by omega : 1 ≤ p)
  have hL210_pos : (0 : ℝ) < (L210 : ℝ) := lt_of_lt_of_le (by norm_num) hL210_420
  have hL210_ge1_R : (1 : ℝ) ≤ (L210 : ℝ) := by linarith only [hL210_420]
  have hL210_ge1 : 1 ≤ L210 := by exact_mod_cast hL210_ge1_R
  have hL210_le_Lg : L210 ≤ L_g := by
    dsimp only [L210, L_g]
    exact (Nat.le_div_iff_mul_le (by omega : 0 < g)).mpr
      (le_trans (Nat.mul_le_mul_left L210 hg_hi) (Nat.div_mul_le_self p 210))
  have hL210_le_Lg_R : (L210 : ℝ) ≤ (L_g : ℝ) := by exact_mod_cast hL210_le_Lg
  have hLg_pos : (0 : ℝ) < (L_g : ℝ) := lt_of_lt_of_le hL210_pos hL210_le_Lg_R
  have hLg_ge1 : 1 ≤ L_g := le_trans hL210_ge1 hL210_le_Lg
  have hLg_le_p : L_g ≤ p := Nat.div_le_self p g
  have hLg_le_p_R : (L_g : ℝ) ≤ (p : ℝ) := by exact_mod_cast hLg_le_p
  have hU_eq : U = p + H := by
    dsimp [U, p, H]
    rw [counterexampleUpper_eq]
    unfold andricaSpan
    omega
  have hp_le_U : p ≤ U := by omega
  have hLg_le_Ug : L_g ≤ U_g := Nat.div_le_div_right hp_le_U
  have hUg_eq : U_g = L_g + H_g := by omega
  have hH_bounds : 2 * Real.sqrt (p : ℝ) < (H : ℝ) ∧ (H : ℝ) ≤ 2 * Real.sqrt (p : ℝ) + 1 := by
    have hH_def : H = 1 + ⌊2 * Real.sqrt (p : ℝ)⌋₊ := rfl
    rw [hH_def]
    push_cast
    exact ⟨by linarith only [Nat.lt_floor_add_one (2 * Real.sqrt (p : ℝ))],
      by linarith only [Nat.floor_le (by positivity : 0 ≤ 2 * Real.sqrt (p : ℝ))]⟩
  have hH_pos : (0 : ℝ) < (H : ℝ) := by linarith only [hH_bounds.1, Real.sqrt_pos.mpr hp_pos]
  have h25_sqrt : 25 ≤ Real.sqrt (p : ℝ) := by
    linarith only [hsqrt_ge, show (0 : ℝ) < 8500 / ε by positivity]
  have hH_ge_20 : (20 : ℝ) ≤ (H : ℝ) := by linarith only [hH_bounds.1, h25_sqrt]
  have hH_le_3sqrt : (H : ℝ) ≤ 3 * Real.sqrt (p : ℝ) := by linarith only [hH_bounds.2, h25_sqrt]
  have hHg_diff : |(H_g : ℝ) - (H : ℝ) / (g : ℝ)| ≤ 1 := by
    have hg_pos : (0 : ℝ) < (g : ℝ) := by exact_mod_cast (by omega : 0 < g)
    have hp_div : g * L_g ≤ p ∧ p < g * L_g + g :=
      ⟨Nat.mul_div_le p g, Nat.lt_mul_div_succ p (by omega : 0 < g)⟩
    have hU_div : g * U_g ≤ U ∧ U < g * U_g + g :=
      ⟨Nat.mul_div_le U g, Nat.lt_mul_div_succ U (by omega : 0 < g)⟩
    have hg_Hg : g * H_g = g * U_g - g * L_g := Nat.mul_sub g U_g L_g
    have hg_le : g * L_g ≤ g * U_g := Nat.mul_le_mul_left g hLg_le_Ug
    have hnat1 : H ≤ g * H_g + g := by omega
    have hnat2 : g * H_g ≤ H + g := by omega
    have hR1 : (H : ℝ) ≤ (g : ℝ) * (H_g : ℝ) + (g : ℝ) := by exact_mod_cast hnat1
    have hR2 : (g : ℝ) * (H_g : ℝ) ≤ (H : ℝ) + (g : ℝ) := by exact_mod_cast hnat2
    rw [abs_le]
    constructor
    · rw [le_sub_iff_add_le, neg_add_eq_sub, sub_le_iff_le_add]
      have hdiv : (H : ℝ) / (g : ℝ) ≤ (H_g : ℝ) + 1 :=
        (div_le_iff₀ hg_pos).mpr (by linarith only [hR1])
      linarith only [hdiv]
    · rw [sub_le_iff_le_add]
      have hdiv1 : (H_g : ℝ) ≤ ((H : ℝ) + (g : ℝ)) / (g : ℝ) :=
        (le_div_iff₀ hg_pos).mpr (by linarith only [hR2])
      have hdiv2 : ((H : ℝ) + (g : ℝ)) / (g : ℝ) = (H : ℝ) / (g : ℝ) + 1 := by
        field_simp [hg_pos.ne']
      linarith only [hdiv1, hdiv2]
  have hHg_le_H1 : H_g ≤ H + 1 := by
    have hR : (H_g : ℝ) ≤ (H : ℝ) / (g : ℝ) + 1 := by linarith only [(abs_le.mp hHg_diff).2]
    have hg_ge1 : (1 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg_lo
    have hdiv_le : (H : ℝ) / (g : ℝ) ≤ (H : ℝ) := div_le_self hH_pos.le hg_ge1
    have hR' : (H_g : ℝ) ≤ ((H + 1 : ℕ) : ℝ) := by push_cast; linarith only [hR, hdiv_le]
    exact Nat.cast_le.mp hR'
  have hHg_le_11_10_H : (H_g : ℝ) ≤ (11 / 10 : ℝ) * (H : ℝ) := by
    have hHg_R : (H_g : ℝ) ≤ (H : ℝ) + 1 := by exact_mod_cast hHg_le_H1
    linarith only [hHg_R, hH_ge_20]
  have hK_ge_D0 : D₀ ≤ K := by
    have hR : (D₀ : ℝ) ≤ (K : ℝ) := by linarith only [hL210_θ_ge, hK_lo]
    exact Nat.cast_le.mp hR
  have hK_pos : 0 < K := by
    have : 16 ≤ D₀ := le_trans (le_max_left _ _) (le_max_right _ _)
    omega
  have hK_pos_R : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK_pos
  have hK_le_rpow210 : (K : ℝ) ≤ (L210 : ℝ) ^ θ := hK_hi
  have hK_le_rpowLg : (K : ℝ) ≤ (L_g : ℝ) ^ θ :=
    hK_le_rpow210.trans (Real.rpow_le_rpow hL210_pos.le hL210_le_Lg_R (by linarith only [hθ_lo]))
  have hK_le_rpowUg : (K : ℝ) ≤ (U_g : ℝ) ^ θ :=
    hK_le_rpowLg.trans (Real.rpow_le_rpow hLg_pos.le (by exact_mod_cast hLg_le_Ug) (by linarith only [hθ_lo]))
  have hK_le_L210 : K ≤ L210 := by
    have h1 : (L210 : ℝ) ^ θ ≤ (L210 : ℝ) := by
      simpa using Real.rpow_le_rpow_of_exponent_le hL210_ge1_R (by linarith only [hθ_hi] : θ ≤ 1)
    exact_mod_cast hK_le_rpow210.trans h1
  have hK_le_Lg : K ≤ L_g := le_trans hK_le_L210 hL210_le_Lg
  have hEg_ge1 : 1 ≤ E_g := Nat.div_pos hK_le_Lg hK_pos
  have hEg_le_p : E_g ≤ p := le_trans (Nat.div_le_self L_g K) hLg_le_p
  have hDg'_ge_D0 : D₀ ≤ D_g' := by
    have h1 : (L210 : ℝ) / (K : ℝ) ≤ (U_g : ℝ) / (K : ℝ) :=
      div_le_div_of_nonneg_right (hL210_le_Lg_R.trans (by exact_mod_cast hLg_le_Ug)) hK_pos_R.le
    have h2 : (L210 : ℝ) ^ (1 - θ : ℝ) ≤ (L210 : ℝ) / (K : ℝ) := by
      have ha : (L210 : ℝ) / (L210 : ℝ) ^ θ ≤ (L210 : ℝ) / (K : ℝ) :=
        div_le_div_of_nonneg_left hL210_pos.le hK_pos_R hK_le_rpow210
      have hb : (L210 : ℝ) / (L210 : ℝ) ^ θ = (L210 : ℝ) ^ (1 - θ : ℝ) := by
        rw [show (L210 : ℝ) / (L210 : ℝ) ^ θ =
            (L210 : ℝ) ^ (1 : ℝ) / (L210 : ℝ) ^ θ by rw [Real.rpow_one],
          ← Real.rpow_sub hL210_pos]
      linarith only [ha, hb]
    have hUg_lt : U_g < K * (D_g' + 1) := Nat.lt_mul_div_succ U_g hK_pos
    have hUg_lt_R : (U_g : ℝ) < (K : ℝ) * ((D_g' : ℝ) + 1) := by exact_mod_cast hUg_lt
    have h3 : (U_g : ℝ) / (K : ℝ) < (D_g' : ℝ) + 1 :=
      (div_lt_iff₀ hK_pos_R).mpr (by linarith only [hUg_lt_R])
    have hR : (D₀ : ℝ) < (D_g' : ℝ) := by linarith only [hL210_1θ_ge, h2, h1, h3]
    exact (Nat.cast_lt.mp hR).le
  have hDg'_pos : (0 : ℝ) < (D_g' : ℝ) := by
    have : 16 ≤ D₀ := le_trans (le_max_left _ _) (le_max_right _ _)
    exact_mod_cast (by omega : 0 < D_g')
  have hHg_lt_K : H_g < K := by
    have hp_le_420 : (p : ℝ) ≤ 211 * (L210 : ℝ) := by
      have h420 : 420 ≤ L210 := by exact_mod_cast hL210_420
      have hnat : p ≤ 210 * L210 + 209 := by omega
      exact_mod_cast (by omega : p ≤ 211 * L210)
    have hsqrt_p_le : Real.sqrt (p : ℝ) ≤ 15 * Real.sqrt (L210 : ℝ) := by
      have h1 : Real.sqrt (p : ℝ) ≤ Real.sqrt (211 * (L210 : ℝ)) := Real.sqrt_le_sqrt hp_le_420
      have h2 : Real.sqrt (211 * (L210 : ℝ)) = Real.sqrt 211 * Real.sqrt (L210 : ℝ) :=
        Real.sqrt_mul (by norm_num) (L210 : ℝ)
      have h3 : Real.sqrt 211 ≤ 15 := by
        have : (211 : ℝ) ≤ (15 : ℝ) ^ 2 := by norm_num
        simpa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 15)] using Real.sqrt_le_sqrt this
      nlinarith only [h1, h2, h3, Real.sqrt_nonneg (L210 : ℝ)]
    have hL210_sqrt_ge20 : 20 ≤ Real.sqrt (L210 : ℝ) := by
      have : (20 : ℝ) ^ 2 ≤ (L210 : ℝ) := by linarith only [hL210_420]
      simpa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 20)] using Real.sqrt_le_sqrt this
    have hL210_θ_eq : (L210 : ℝ) ^ θ = (L210 : ℝ) ^ (θ - 1 / 2 : ℝ) * Real.sqrt (L210 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hL210_pos]
      congr 1
      ring
    have h200_sqrt : 200 * Real.sqrt (L210 : ℝ) ≤ (L210 : ℝ) ^ θ := by
      rw [hL210_θ_eq]
      exact mul_le_mul_of_nonneg_right hL210_θhalf_ge (Real.sqrt_nonneg _)
    have hHg_R : (H_g : ℝ) ≤ 3 * Real.sqrt (p : ℝ) + 1 := by
      have : (H_g : ℝ) ≤ (H : ℝ) + 1 := by exact_mod_cast hHg_le_H1
      linarith only [this, hH_le_3sqrt]
    have hR : (H_g : ℝ) < (K : ℝ) := by
      linarith only [hHg_R, hsqrt_p_le, hL210_sqrt_ge20, h200_sqrt, hK_lo]
    exact Nat.cast_lt.mp hR
  have hUg_le_2Lg : U_g ≤ 2 * L_g := by omega
  have hHg_le_46_sqrt : (H_g : ℝ) ≤ 46 * Real.sqrt (L_g : ℝ) := by
    have hp_le_211 : (p : ℝ) ≤ 211 * (L210 : ℝ) := by
      have h420 : 420 ≤ L210 := by exact_mod_cast hL210_420
      have hnat : p ≤ 210 * L210 + 209 := by omega
      exact_mod_cast (by omega : p ≤ 211 * L210)
    have hsqrt_p_le : Real.sqrt (p : ℝ) ≤ 15 * Real.sqrt (L_g : ℝ) := by
      have h1 : Real.sqrt (p : ℝ) ≤ Real.sqrt (211 * (L210 : ℝ)) := Real.sqrt_le_sqrt hp_le_211
      have h2 : Real.sqrt (211 * (L210 : ℝ)) = Real.sqrt 211 * Real.sqrt (L210 : ℝ) :=
        Real.sqrt_mul (by norm_num) (L210 : ℝ)
      have h3 : Real.sqrt 211 ≤ 15 := by
        have : (211 : ℝ) ≤ (15 : ℝ) ^ 2 := by norm_num
        simpa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 15)] using Real.sqrt_le_sqrt this
      have h4 : Real.sqrt (L210 : ℝ) ≤ Real.sqrt (L_g : ℝ) := Real.sqrt_le_sqrt hL210_le_Lg_R
      nlinarith only [h1, h2, h3, h4, Real.sqrt_nonneg (L210 : ℝ)]
    have hHg_R : (H_g : ℝ) ≤ 3 * Real.sqrt (p : ℝ) + 1 := by
      have : (H_g : ℝ) ≤ (H : ℝ) + 1 := by exact_mod_cast hHg_le_H1
      linarith only [this, hH_le_3sqrt]
    have hsqrt_Lg_ge1 : 1 ≤ Real.sqrt (L_g : ℝ) := by
      have : (1 : ℝ) ^ 2 ≤ (L_g : ℝ) := by linarith only [hL210_420, hL210_le_Lg_R]
      simpa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1)] using Real.sqrt_le_sqrt this
    linarith only [hHg_R, hsqrt_p_le, hsqrt_Lg_ge1]
  set S_orig := ∑ e ∈ Finset.Icc 1 E_g,
    (chebyshevPsiRemainder ((U : ℝ) / ((g * e : ℕ) : ℝ)) -
      chebyshevPsiRemainder ((p : ℝ) / ((g * e : ℕ) : ℝ)))
  set S_scaled := ∑ e ∈ Finset.Icc 1 E_g,
    (chebyshevPsiRemainder ((U_g : ℝ) / (e : ℝ)) -
      chebyshevPsiRemainder ((L_g : ℝ) / (e : ℝ)))
  have hbridge_abs : |S_orig - S_scaled| ≤ ∑ e ∈ Finset.Icc 1 E_g, (1 : ℝ) / (e : ℝ) := by
    dsimp only [S_orig, S_scaled]
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun e he ↦ ?_)
    rw [Finset.mem_Icc] at he
    have he_pos : 0 < e := by omega
    have he_pos_R : (0 : ℝ) < (e : ℝ) := by exact_mod_cast he_pos
    have hψU : Chebyshev.psi ((U : ℝ) / ((g * e : ℕ) : ℝ)) = Chebyshev.psi ((U_g : ℝ) / (e : ℝ)) := by
      rw [Chebyshev.psi, Chebyshev.psi, Nat.floor_div_eq_div, Nat.floor_div_eq_div]
      congr 1
      dsimp only [U_g]
      rw [← Nat.div_div_eq_div_mul]
    have hψp : Chebyshev.psi ((p : ℝ) / ((g * e : ℕ) : ℝ)) = Chebyshev.psi ((L_g : ℝ) / (e : ℝ)) := by
      rw [Chebyshev.psi, Chebyshev.psi, Nat.floor_div_eq_div, Nat.floor_div_eq_div]
      congr 1
      dsimp only [L_g]
      rw [← Nat.div_div_eq_div_mul]
    have hdiff_eq :
        (chebyshevPsiRemainder ((U : ℝ) / ((g * e : ℕ) : ℝ)) -
          chebyshevPsiRemainder ((p : ℝ) / ((g * e : ℕ) : ℝ))) -
        (chebyshevPsiRemainder ((U_g : ℝ) / (e : ℝ)) -
          chebyshevPsiRemainder ((L_g : ℝ) / (e : ℝ))) =
        ((H_g : ℝ) - (H : ℝ) / (g : ℝ)) / (e : ℝ) := by
      unfold chebyshevPsiRemainder
      rw [hψU, hψp]
      have hUp_R : (U : ℝ) = (p : ℝ) + (H : ℝ) := by exact_mod_cast hU_eq
      have hUg_R : (U_g : ℝ) = (L_g : ℝ) + (H_g : ℝ) := by exact_mod_cast hUg_eq
      have hg_ne : (g : ℝ) ≠ 0 := by exact_mod_cast (by omega : g ≠ 0)
      push_cast
      rw [hUp_R, hUg_R]
      field_simp [he_pos_R.ne', hg_ne]
      ring
    rw [hdiff_eq, abs_div, abs_of_pos he_pos_R]
    exact div_le_div_of_nonneg_right hHg_diff he_pos_R.le
  have hharm_le : (∑ e ∈ Finset.Icc 1 E_g, (1 : ℝ) / (e : ℝ)) ≤ (ε / 4 : ℝ) * (H : ℝ) := by
    have h1 := abs_sum_Icc_inv_sub_log_sub_eulerMascheroni_le hEg_ge1
    have h1_upp := (abs_le.mp h1).2
    have hgamma_le2 : Real.eulerMascheroniConstant ≤ 2 := by
      have hg := abs_sum_Icc_inv_sub_log_sub_eulerMascheroni_le (le_refl 1)
      have hg_low := (abs_le.mp hg).1
      simp only [Finset.Icc_self, Finset.sum_singleton, Nat.cast_one, div_one, Real.log_one,
        sub_zero] at hg_low
      linarith only [hg_low]
    have hEg_pos_R : (0 : ℝ) < (E_g : ℝ) := by exact_mod_cast (by omega : 0 < E_g)
    have hinv_le1 : 1 / (E_g : ℝ) ≤ 1 := by
      rw [one_div_le hEg_pos_R (by positivity), one_div_one]
      exact_mod_cast hEg_ge1
    have hlog_Eg_le : Real.log (E_g : ℝ) ≤ Real.log (p : ℝ) :=
      Real.log_le_log hEg_pos_R (by exact_mod_cast hEg_le_p)
    have hlog_p_le : Real.log (p : ℝ) ≤ 8 * (p : ℝ) ^ (1 / 8 : ℝ) := by
      have hp8_pos : 0 < (p : ℝ) ^ (1 / 8 : ℝ) := Real.rpow_pos_of_pos hp_pos _
      have hA : Real.log (p : ℝ) = 8 * Real.log ((p : ℝ) ^ (1 / 8 : ℝ)) := by
        rw [Real.log_rpow hp_pos]; ring
      have hB := Real.log_le_sub_one_of_pos hp8_pos
      linarith only [hA, hB]
    have hp18_pos : 0 < (p : ℝ) ^ (1 / 8 : ℝ) := Real.rpow_pos_of_pos hp_pos _
    have h8_le : 8 * (p : ℝ) ^ (1 / 8 : ℝ) ≤ (ε / 4 : ℝ) * Real.sqrt (p : ℝ) := by
      have hA : 32 / ε ≤ (p : ℝ) ^ (3 / 8 : ℝ) := by
        linarith only [hp_38_ge, show (0 : ℝ) < 12 / ε by positivity]
      have hB : (ε / 4 : ℝ) * (32 / ε) = 8 := by field_simp [hε.ne']; ring
      have hC' : 8 ≤ (ε / 4 : ℝ) * (p : ℝ) ^ (3 / 8 : ℝ) := by
        calc (8 : ℝ) = (ε / 4 : ℝ) * (32 / ε) := hB.symm
          _ ≤ (ε / 4 : ℝ) * (p : ℝ) ^ (3 / 8 : ℝ) := mul_le_mul_of_nonneg_left hA (by positivity)
      have hD : 8 * (p : ℝ) ^ (1 / 8 : ℝ) ≤ ((ε / 4 : ℝ) * (p : ℝ) ^ (3 / 8 : ℝ)) * (p : ℝ) ^ (1 / 8 : ℝ) :=
        mul_le_mul_of_nonneg_right hC' hp18_pos.le
      have hE : ((ε / 4 : ℝ) * (p : ℝ) ^ (3 / 8 : ℝ)) * (p : ℝ) ^ (1 / 8 : ℝ) =
          (ε / 4 : ℝ) * Real.sqrt (p : ℝ) := by
        rw [mul_assoc, ← Real.rpow_add hp_pos, Real.sqrt_eq_rpow]
        norm_num
      linarith only [hD, hE]
    have h3_le : 3 ≤ (ε / 4 : ℝ) * Real.sqrt (p : ℝ) := by
      have hp38_le_sqrt : (p : ℝ) ^ (3 / 8 : ℝ) ≤ Real.sqrt (p : ℝ) := by
        rw [Real.sqrt_eq_rpow]
        exact Real.rpow_le_rpow_of_exponent_le hp_ge1 (by norm_num)
      have hA : 12 / ε ≤ Real.sqrt (p : ℝ) := by
        linarith only [hp_38_ge, hp38_le_sqrt, show (0 : ℝ) < 32 / ε by positivity]
      have hB : (ε / 4 : ℝ) * (12 / ε) = 3 := by field_simp [hε.ne']; ring
      calc (3 : ℝ) = (ε / 4 : ℝ) * (12 / ε) := hB.symm
        _ ≤ (ε / 4 : ℝ) * Real.sqrt (p : ℝ) := mul_le_mul_of_nonneg_left hA (by positivity)
    have hH_mul : (ε / 4 : ℝ) * (2 * Real.sqrt (p : ℝ)) ≤ (ε / 4 : ℝ) * (H : ℝ) :=
      mul_le_mul_of_nonneg_left hH_bounds.1.le (by positivity)
    linarith only [h1_upp, hgamma_le2, hinv_le1, hlog_Eg_le, hlog_p_le, h8_le, h3_le, hH_mul]
  set S_hyp := ∑ d ∈ Finset.Icc 1 D_g',
    ((Chebyshev.psi ((U_g / d : ℕ) : ℝ) -
        Chebyshev.psi ((max K (L_g / d) : ℕ) : ℝ)) -
      (H_g : ℝ) / (d : ℝ))
  have hboundary_abs : |S_hyp - S_scaled| ≤ (ε / 4 : ℝ) * (H : ℝ) := by
    have h1 := abs_cofactor_Icc_sub_chebyshevPsiRemainder_le_t122 hθ_lo hθ_hi (by omega : 1 ≤ 1)
      hLg_ge1 hLg_le_Ug hUg_le_2Lg hK_pos hHg_lt_K hEg_ge1 (by norm_num : (1 : ℝ) ≤ 46)
      hHg_le_46_sqrt hK_le_rpowLg
    have hLg_rpow_eq : (L_g : ℝ) ^ (1 / 2 - η : ℝ) = Real.sqrt (L_g : ℝ) / (L_g : ℝ) ^ η := by
      rw [Real.sqrt_eq_rpow, Real.rpow_sub hLg_pos]
    have hsqrt_le : Real.sqrt (L_g : ℝ) ≤ Real.sqrt (p : ℝ) := Real.sqrt_le_sqrt hLg_le_p_R
    have hL210_η_le : (L210 : ℝ) ^ η ≤ (L_g : ℝ) ^ η :=
      Real.rpow_le_rpow hL210_pos.le hL210_le_Lg_R hη_pos.le
    have hLg_η_pos : 0 < (L_g : ℝ) ^ η := Real.rpow_pos_of_pos hLg_pos η
    have hC_div : (4 * 46 / (1 - θ)) / (L_g : ℝ) ^ η ≤ ε / 2 := by
      rw [div_le_iff₀ hLg_η_pos]
      have h184_le : 4 * (46 : ℝ) / (1 - θ) ≤ 200 / (1 - θ) :=
        div_le_div_of_nonneg_right (by norm_num) (by linarith only [hθ_hi])
      have h200_le : 200 / (1 - θ) ≤ (ε / 2) * (L_g : ℝ) ^ η := by
        calc 200 / (1 - θ)
            = (ε / 2) * (400 / (ε * (1 - θ))) := by
              field_simp [hε.ne', (by linarith only [hθ_hi] : (1 - θ : ℝ) ≠ 0)]
              ring
          _ ≤ (ε / 2) * (L210 : ℝ) ^ η :=
              mul_le_mul_of_nonneg_left hL210_η_ge (by positivity)
          _ ≤ (ε / 2) * (L_g : ℝ) ^ η :=
              mul_le_mul_of_nonneg_left hL210_η_le (by positivity)
      linarith only [h184_le, h200_le]
    have h2 : (4 * 46 / (1 - θ)) * (L_g : ℝ) ^ (1 / 2 - η : ℝ) ≤ (ε / 2 : ℝ) * Real.sqrt (p : ℝ) := by
      rw [hLg_rpow_eq, mul_div_assoc']
      calc ((4 * 46 / (1 - θ)) * Real.sqrt (L_g : ℝ)) / (L_g : ℝ) ^ η
          = ((4 * 46 / (1 - θ)) / (L_g : ℝ) ^ η) * Real.sqrt (L_g : ℝ) := by ring
        _ ≤ (ε / 2 : ℝ) * Real.sqrt (p : ℝ) :=
            mul_le_mul hC_div hsqrt_le (Real.sqrt_nonneg _) (by positivity)
    have h3 : (ε / 2 : ℝ) * Real.sqrt (p : ℝ) ≤ (ε / 4 : ℝ) * (H : ℝ) := by
      have := mul_le_mul_of_nonneg_left hH_bounds.1.le (by positivity : 0 ≤ ε / 4)
      linarith only [this]
    exact h1.trans (h2.trans h3)
  have hhyp := sum_log_Ioc_asymmetric_hyperbola_psi hLg_ge1 hLg_le_Ug hK_pos
  set F_g := ∑ k ∈ Finset.Icc 2 K,
    ArithmeticFunction.vonMangoldt k *
      ((((U_g % k : ℕ) : ℝ) - ((L_g % k : ℕ) : ℝ)) / (k : ℝ))
  have hk_sum_eq :
      (∑ k ∈ Finset.Icc 2 K,
        ArithmeticFunction.vonMangoldt k * (((U_g / k : ℕ) : ℝ) - ((L_g / k : ℕ) : ℝ))) =
      (H_g : ℝ) * (∑ k ∈ Finset.Icc 2 K, ArithmeticFunction.vonMangoldt k / (k : ℝ)) - F_g := by
    have hterm : ∀ k ∈ Finset.Icc 2 K,
        ArithmeticFunction.vonMangoldt k * (((U_g / k : ℕ) : ℝ) - ((L_g / k : ℕ) : ℝ)) =
          (H_g : ℝ) * (ArithmeticFunction.vonMangoldt k / (k : ℝ)) -
            ArithmeticFunction.vonMangoldt k *
              ((((U_g % k : ℕ) : ℝ) - ((L_g % k : ℕ) : ℝ)) / (k : ℝ)) := by
      intro k hk
      have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
      have hk_ne : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
      have hUg_dm : (k : ℝ) * ((U_g / k : ℕ) : ℝ) + ((U_g % k : ℕ) : ℝ) = (U_g : ℝ) := by
        exact_mod_cast Nat.div_add_mod U_g k
      have hLg_dm : (k : ℝ) * ((L_g / k : ℕ) : ℝ) + ((L_g % k : ℕ) : ℝ) = (L_g : ℝ) := by
        exact_mod_cast Nat.div_add_mod L_g k
      have hUgLg : (U_g : ℝ) - (L_g : ℝ) = (H_g : ℝ) := by exact_mod_cast (by omega : U_g - L_g = H_g)
      have hdiff : ((U_g / k : ℕ) : ℝ) - ((L_g / k : ℕ) : ℝ) =
          (H_g : ℝ) / (k : ℝ) - ((((U_g % k : ℕ) : ℝ) - ((L_g % k : ℕ) : ℝ)) / (k : ℝ)) := by
        field_simp [hk_ne]
        linarith only [hUg_dm, hLg_dm, hUgLg]
      rw [hdiff]
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hS_hyp_eq :
      S_hyp =
        ((∑ m ∈ Finset.Ioc L_g U_g, Real.log (m : ℝ)) - (H_g : ℝ) * Real.log (U_g : ℝ)) +
        (H_g : ℝ) * (Real.log (U_g : ℝ) -
          ((∑ k ∈ Finset.Icc 2 K, ArithmeticFunction.vonMangoldt k / (k : ℝ)) +
            (∑ d ∈ Finset.Icc 1 D_g', (1 : ℝ) / (d : ℝ)))) +
        F_g := by
    have hsplit_sum :
        S_hyp =
        (∑ d ∈ Finset.Icc 1 D_g',
          (Chebyshev.psi ((U_g / d : ℕ) : ℝ) - Chebyshev.psi ((max K (L_g / d) : ℕ) : ℝ))) -
        (H_g : ℝ) * (∑ d ∈ Finset.Icc 1 D_g', (1 : ℝ) / (d : ℝ)) := by
      dsimp only [S_hyp]
      rw [Finset.sum_sub_distrib, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun d _ ↦ by ring
    linarith only [hsplit_sum, hhyp, hk_sum_eq]
  have hlog_Ioc_abs :
      |(∑ m ∈ Finset.Ioc L_g U_g, Real.log (m : ℝ)) - (H_g : ℝ) * Real.log (U_g : ℝ)| ≤
        (ε / 8 : ℝ) * (H : ℝ) := by
    have hUg_pos : (0 : ℝ) < (U_g : ℝ) := by exact_mod_cast (by omega : 0 < U_g)
    have hsum_upp :
        (∑ m ∈ Finset.Ioc L_g U_g, Real.log (m : ℝ)) ≤ (H_g : ℝ) * Real.log (U_g : ℝ) := by
      have h1 : (∑ m ∈ Finset.Ioc L_g U_g, Real.log (m : ℝ)) ≤
          ∑ _m ∈ Finset.Ioc L_g U_g, Real.log (U_g : ℝ) := by
        refine Finset.sum_le_sum fun m hm ↦ ?_
        rw [Finset.mem_Ioc] at hm
        have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
        exact Real.log_le_log hm_pos (by exact_mod_cast hm.2)
      rw [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul] at h1
      exact h1
    have hsum_low :
        (H_g : ℝ) * Real.log (L_g : ℝ) ≤ (∑ m ∈ Finset.Ioc L_g U_g, Real.log (m : ℝ)) := by
      have h1 : (∑ _m ∈ Finset.Ioc L_g U_g, Real.log (L_g : ℝ)) ≤
          ∑ m ∈ Finset.Ioc L_g U_g, Real.log (m : ℝ) := by
        refine Finset.sum_le_sum fun m hm ↦ ?_
        rw [Finset.mem_Ioc] at hm
        exact Real.log_le_log hLg_pos (by exact_mod_cast hm.1.le)
      rw [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul] at h1
      exact h1
    have hlog_diff : Real.log (U_g : ℝ) - Real.log (L_g : ℝ) ≤ (H_g : ℝ) / (L_g : ℝ) := by
      rw [← Real.log_div hUg_pos.ne' hLg_pos.ne']
      have h1 := Real.log_le_sub_one_of_pos (div_pos hUg_pos hLg_pos)
      have hUg_R : (U_g : ℝ) - (L_g : ℝ) = (H_g : ℝ) := by exact_mod_cast (by omega : U_g - L_g = H_g)
      have h2 : (U_g : ℝ) / (L_g : ℝ) - 1 = (H_g : ℝ) / (L_g : ℝ) := by
        field_simp [hLg_pos.ne']
        linarith only [hUg_R]
      linarith only [h1, h2]
    have hHg_nn : (0 : ℝ) ≤ (H_g : ℝ) := Nat.cast_nonneg _
    have hprod_le : (H_g : ℝ) * (Real.log (U_g : ℝ) - Real.log (L_g : ℝ)) ≤ 2116 := by
      have hsq : (H_g : ℝ) ^ 2 ≤ 2116 * (L_g : ℝ) := by
        calc (H_g : ℝ) ^ 2 ≤ (46 * Real.sqrt (L_g : ℝ)) ^ 2 := by gcongr
          _ = 2116 * (Real.sqrt (L_g : ℝ)) ^ 2 := by ring
          _ = 2116 * (L_g : ℝ) := by rw [Real.sq_sqrt hLg_pos.le]
      calc (H_g : ℝ) * (Real.log (U_g : ℝ) - Real.log (L_g : ℝ))
          ≤ (H_g : ℝ) * ((H_g : ℝ) / (L_g : ℝ)) := mul_le_mul_of_nonneg_left hlog_diff hHg_nn
        _ = (H_g : ℝ) ^ 2 / (L_g : ℝ) := by ring
        _ ≤ (2116 * (L_g : ℝ)) / (L_g : ℝ) := div_le_div_of_nonneg_right hsq hLg_pos.le
        _ = 2116 := by field_simp [hLg_pos.ne']
    have h2116_le : (2116 : ℝ) ≤ (ε / 8 : ℝ) * (H : ℝ) := by
      have hA : 8500 / ε ≤ Real.sqrt (p : ℝ) := by linarith only [hsqrt_ge, show (0 : ℝ) < 25 by norm_num]
      have hB : 2116 ≤ (ε / 4 : ℝ) * Real.sqrt (p : ℝ) := by
        calc (2116 : ℝ) ≤ 2125 := by norm_num
          _ = (ε / 4 : ℝ) * (8500 / ε) := by field_simp [hε.ne']; ring
          _ ≤ (ε / 4 : ℝ) * Real.sqrt (p : ℝ) := mul_le_mul_of_nonneg_left hA (by positivity)
      have hC' : (ε / 4 : ℝ) * Real.sqrt (p : ℝ) ≤ (ε / 8 : ℝ) * (H : ℝ) := by
        have := mul_le_mul_of_nonneg_left hH_bounds.1.le (by positivity : 0 ≤ ε / 8)
        linarith only [this]
      linarith only [hB, hC']
    have h_low_sub : (H_g : ℝ) * Real.log (L_g : ℝ) - (H_g : ℝ) * Real.log (U_g : ℝ) =
        -((H_g : ℝ) * (Real.log (U_g : ℝ) - Real.log (L_g : ℝ))) := by ring
    rw [abs_le]
    constructor
    · linarith only [hsum_low, h_low_sub, hprod_le, h2116_le]
    · linarith only [hsum_upp, mul_nonneg hε.le hH_pos.le]
  have hlogUg_diff : |Real.log (U_g : ℝ) - (Real.log (K : ℝ) + Real.log (D_g' : ℝ))| ≤ ε / 24 := by
    have hUg_pos : (0 : ℝ) < (U_g : ℝ) := by exact_mod_cast (by omega : 0 < U_g)
    have hUg_ge : (K : ℝ) * (D_g' : ℝ) ≤ (U_g : ℝ) := by
      exact_mod_cast Nat.mul_div_le U_g K
    have hUg_lt : (U_g : ℝ) < (K : ℝ) * ((D_g' : ℝ) + 1) := by
      exact_mod_cast Nat.lt_mul_div_succ U_g hK_pos
    have hlow : Real.log (K : ℝ) + Real.log (D_g' : ℝ) ≤ Real.log (U_g : ℝ) := by
      rw [← Real.log_mul hK_pos_R.ne' hDg'_pos.ne']
      exact Real.log_le_log (mul_pos hK_pos_R hDg'_pos) hUg_ge
    have h1 : Real.log (U_g : ℝ) ≤ Real.log ((K : ℝ) * ((D_g' : ℝ) + 1)) :=
      Real.log_le_log hUg_pos hUg_lt.le
    have h2 : Real.log ((K : ℝ) * ((D_g' : ℝ) + 1)) =
        Real.log (K : ℝ) + Real.log ((D_g' : ℝ) + 1) :=
      Real.log_mul hK_pos_R.ne' (by positivity)
    have h3 : Real.log ((D_g' : ℝ) + 1) - Real.log (D_g' : ℝ) ≤ 1 / (D_g' : ℝ) := by
      rw [← Real.log_div (by positivity) hDg'_pos.ne']
      have hl := Real.log_le_sub_one_of_pos (div_pos (by positivity : 0 < (D_g' : ℝ) + 1) hDg'_pos)
      have hdiv : ((D_g' : ℝ) + 1) / (D_g' : ℝ) - 1 = 1 / (D_g' : ℝ) := by
        field_simp [hDg'_pos.ne']
        ring
      linarith only [hl, hdiv]
    have hD_g'_ge_ceil : Nat.ceil (24 / ε) + 2 ≤ D_g' :=
      le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hDg'_ge_D0
    have hceil_le : (24 / ε : ℝ) ≤ (D_g' : ℝ) := by
      have h24 : (24 / ε : ℝ) ≤ (Nat.ceil (24 / ε) : ℝ) := Nat.le_ceil _
      have hDg'_cast : ((Nat.ceil (24 / ε) : ℕ) : ℝ) ≤ (D_g' : ℝ) := by
        exact_mod_cast (by omega : Nat.ceil (24 / ε) ≤ D_g')
      linarith only [h24, hDg'_cast]
    have hinv_le : 1 / (D_g' : ℝ) ≤ ε / 24 :=
      (one_div_le hDg'_pos (by positivity)).mpr (by linarith only [hceil_le, show 1 / (ε / 24) = 24 / ε by ring])
    rw [abs_le]
    constructor <;> linarith only [hlow, h1, h2, h3, hinv_le, hε]
  have hmain_abs :
      |(H_g : ℝ) * (Real.log (U_g : ℝ) -
          ((∑ k ∈ Finset.Icc 2 K, ArithmeticFunction.vonMangoldt k / (k : ℝ)) +
            (∑ d ∈ Finset.Icc 1 D_g', (1 : ℝ) / (d : ℝ))))| ≤
        (11 / 80 : ℝ) * ε * (H : ℝ) := by
    have hm := hMert_abs K D_g' hK_ge_D0 hDg'_ge_D0
    have hcoeff :
        |Real.log (U_g : ℝ) -
          ((∑ k ∈ Finset.Icc 2 K, ArithmeticFunction.vonMangoldt k / (k : ℝ)) +
            (∑ d ∈ Finset.Icc 1 D_g', (1 : ℝ) / (d : ℝ)))| ≤ ε / 8 := by
      rw [abs_le] at hlogUg_diff hm ⊢
      constructor <;> linarith only [hlogUg_diff.1, hlogUg_diff.2, hm.1, hm.2]
    have hHg_nn : (0 : ℝ) ≤ (H_g : ℝ) := Nat.cast_nonneg _
    rw [abs_mul, abs_of_nonneg hHg_nn]
    calc (H_g : ℝ) * |Real.log (U_g : ℝ) -
          ((∑ k ∈ Finset.Icc 2 K, ArithmeticFunction.vonMangoldt k / (k : ℝ)) +
            (∑ d ∈ Finset.Icc 1 D_g', (1 : ℝ) / (d : ℝ)))|
        ≤ ((11 / 10 : ℝ) * (H : ℝ)) * (ε / 8) :=
          mul_le_mul hHg_le_11_10_H hcoeff (abs_nonneg _) (by positivity)
      _ = (11 / 80 : ℝ) * ε * (H : ℝ) := by ring
  have hFg_abs : |F_g| ≤ (ε / 8 : ℝ) * (H : ℝ) := by
    have heq :
        F_g =
          (∑ k ∈ Finset.Icc 2 K,
            ArithmeticFunction.vonMangoldt k * (Int.fract ((U_g : ℝ) / (k : ℝ)) - 1 / 2)) -
          (∑ k ∈ Finset.Icc 2 K,
            ArithmeticFunction.vonMangoldt k * (Int.fract ((L_g : ℝ) / (k : ℝ)) - 1 / 2)) := by
      dsimp only [F_g]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Int.fract_div_natCast_eq_div_natCast_mod, Int.fract_div_natCast_eq_div_natCast_mod]
      ring
    have hbd_U := hC U_g (by omega) K hK_le_rpowUg
    have hbd_L := hC L_g hLg_ge1 K hK_le_rpowLg
    have hUg_rpow : (U_g : ℝ) ^ (1 / 2 - δ : ℝ) ≤ 2 * (p : ℝ) ^ (1 / 2 - δ : ℝ) := by
      have h1 : (U_g : ℝ) ^ (1 / 2 - δ : ℝ) ≤ (2 * (L_g : ℝ)) ^ (1 / 2 - δ : ℝ) :=
        Real.rpow_le_rpow (by positivity) (by exact_mod_cast hUg_le_2Lg) (by linarith only [hδ_hi])
      have h2 : (2 * (L_g : ℝ)) ^ (1 / 2 - δ : ℝ) =
          (2 : ℝ) ^ (1 / 2 - δ : ℝ) * (L_g : ℝ) ^ (1 / 2 - δ : ℝ) :=
        Real.mul_rpow (by norm_num) hLg_pos.le
      have h3 : (2 : ℝ) ^ (1 / 2 - δ : ℝ) ≤ 2 := by
        simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
          (by linarith only [hδ_pos] : 1 / 2 - δ ≤ 1)
      have h4 : (L_g : ℝ) ^ (1 / 2 - δ : ℝ) ≤ (p : ℝ) ^ (1 / 2 - δ : ℝ) :=
        Real.rpow_le_rpow hLg_pos.le hLg_le_p_R (by linarith only [hδ_hi])
      calc (U_g : ℝ) ^ (1 / 2 - δ : ℝ)
          ≤ (2 : ℝ) ^ (1 / 2 - δ : ℝ) * (L_g : ℝ) ^ (1 / 2 - δ : ℝ) := by linarith only [h1, h2]
        _ ≤ 2 * (p : ℝ) ^ (1 / 2 - δ : ℝ) :=
            mul_le_mul h3 h4 (Real.rpow_nonneg hLg_pos.le _) (by norm_num)
    have hLg_rpow : (L_g : ℝ) ^ (1 / 2 - δ : ℝ) ≤ (p : ℝ) ^ (1 / 2 - δ : ℝ) :=
      Real.rpow_le_rpow hLg_pos.le hLg_le_p_R (by linarith only [hδ_hi])
    have hFg_le_3C : |F_g| ≤ 3 * C * (p : ℝ) ^ (1 / 2 - δ : ℝ) := by
      rw [heq]
      calc |(∑ k ∈ Finset.Icc 2 K,
              ArithmeticFunction.vonMangoldt k * (Int.fract ((U_g : ℝ) / (k : ℝ)) - 1 / 2)) -
            (∑ k ∈ Finset.Icc 2 K,
              ArithmeticFunction.vonMangoldt k * (Int.fract ((L_g : ℝ) / (k : ℝ)) - 1 / 2))|
          ≤ |∑ k ∈ Finset.Icc 2 K,
              ArithmeticFunction.vonMangoldt k * (Int.fract ((U_g : ℝ) / (k : ℝ)) - 1 / 2)| +
            |∑ k ∈ Finset.Icc 2 K,
              ArithmeticFunction.vonMangoldt k * (Int.fract ((L_g : ℝ) / (k : ℝ)) - 1 / 2)| :=
            abs_sub _ _
        _ ≤ C * (U_g : ℝ) ^ (1 / 2 - δ : ℝ) + C * (L_g : ℝ) ^ (1 / 2 - δ : ℝ) :=
            add_le_add hbd_U hbd_L
        _ ≤ C * (2 * (p : ℝ) ^ (1 / 2 - δ : ℝ)) + C * (p : ℝ) ^ (1 / 2 - δ : ℝ) := by
            gcongr
        _ = 3 * C * (p : ℝ) ^ (1 / 2 - δ : ℝ) := by ring
    have hp_rpow_eq : (p : ℝ) ^ (1 / 2 - δ : ℝ) = Real.sqrt (p : ℝ) / (p : ℝ) ^ δ := by
      rw [Real.sqrt_eq_rpow, Real.rpow_sub hp_pos]
    have hp_delta_pos : 0 < (p : ℝ) ^ δ := Real.rpow_pos_of_pos hp_pos δ
    have h3C_div : 3 * C / (p : ℝ) ^ δ ≤ ε / 4 := by
      rw [div_le_iff₀ hp_delta_pos]
      calc 3 * C = (ε / 4) * (12 * C / ε) := by field_simp [hε.ne']; ring
        _ ≤ (ε / 4) * (p : ℝ) ^ δ := mul_le_mul_of_nonneg_left hp_delta_ge (by positivity)
    have hfinal1 : 3 * C * (p : ℝ) ^ (1 / 2 - δ : ℝ) ≤ (ε / 4 : ℝ) * Real.sqrt (p : ℝ) := by
      rw [hp_rpow_eq, mul_div_assoc']
      calc (3 * C * Real.sqrt (p : ℝ)) / (p : ℝ) ^ δ
          = (3 * C / (p : ℝ) ^ δ) * Real.sqrt (p : ℝ) := by ring
        _ ≤ (ε / 4 : ℝ) * Real.sqrt (p : ℝ) :=
            mul_le_mul_of_nonneg_right h3C_div (Real.sqrt_nonneg _)
    have hfinal2 : (ε / 4 : ℝ) * Real.sqrt (p : ℝ) ≤ (ε / 8 : ℝ) * (H : ℝ) := by
      have := mul_le_mul_of_nonneg_left hH_bounds.1.le (by positivity : 0 ≤ ε / 8)
      linarith only [this]
    exact hFg_le_3C.trans (hfinal1.trans hfinal2)
  have hS_hyp_abs : |S_hyp| ≤ (1 / 4 : ℝ) * ε * (H : ℝ) + (11 / 80 : ℝ) * ε * (H : ℝ) := by
    rw [hS_hyp_eq]
    have htri1 := abs_add_three
      ((∑ m ∈ Finset.Ioc L_g U_g, Real.log (m : ℝ)) - (H_g : ℝ) * Real.log (U_g : ℝ))
      ((H_g : ℝ) * (Real.log (U_g : ℝ) -
        ((∑ k ∈ Finset.Icc 2 K, ArithmeticFunction.vonMangoldt k / (k : ℝ)) +
          (∑ d ∈ Finset.Icc 1 D_g', (1 : ℝ) / (d : ℝ)))))
      F_g
    linarith only [htri1, hlog_Ioc_abs, hmain_abs, hFg_abs]
  have hS_orig_tri : |S_orig| ≤ |S_orig - S_scaled| + |S_hyp - S_scaled| + |S_hyp| := by
    have h1 : S_orig = (S_orig - S_scaled) - (S_hyp - S_scaled) + S_hyp := by ring
    calc |S_orig| = |(S_orig - S_scaled) - (S_hyp - S_scaled) + S_hyp| := by conv_lhs => rw [h1]
      _ ≤ |(S_orig - S_scaled) - (S_hyp - S_scaled)| + |S_hyp| := abs_add_le _ _
      _ ≤ (|S_orig - S_scaled| + |S_hyp - S_scaled|) + |S_hyp| := by
          gcongr; exact abs_sub _ _
      _ = |S_orig - S_scaled| + |S_hyp - S_scaled| + |S_hyp| := by ring
  have hεH_nn : 0 ≤ ε * (H : ℝ) := mul_nonneg hε.le hH_pos.le
  linarith only [hS_orig_tri, hbridge_abs, hharm_le, hboundary_abs, hS_hyp_abs, hεH_nn,
    show (ε / 4 : ℝ) * (H : ℝ) + (ε / 4 : ℝ) * (H : ℝ) +
        ((1 / 4 : ℝ) * ε * (H : ℝ) + (11 / 80 : ℝ) * ε * (H : ℝ)) =
      (71 / 80 : ℝ) * (ε * (H : ℝ)) by ring]

/-- **T122.3 (Universal Two-Sided Full-Octave `Wheel-210` Chebyshev Remainder Equivalence)**:
Averaging `Wheel-210` hyperbola cancellation across `D ∈ [D₁, 2 D₁)` proves unconditionally for all `n ≥ N₀`
that `S_tap(n) = -(Δψ(U_n) - Δψ(p_n)) + o(H)` (with zero `16 / 105 H` taper loss). -/
theorem exists_wheel210_octaveTaper_abs_add_chebyshevPsiRemainder_le_of_single
    {θ δ : ℝ} (hθ_lo : 1 / 2 < θ) (hθ_hi : θ < 1)
    (hδ_pos : 0 < δ) (hδ_hi : δ < 1 / 2)
    (hsingle : ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 1 ≤ X →
      ∀ K : ℕ, (K : ℝ) ≤ (X : ℝ) ^ θ →
        |∑ k ∈ Finset.Icc 2 K,
          ArithmeticFunction.vonMangoldt k * (Int.fract ((X : ℝ) / (k : ℝ)) - 1 / 2)| ≤
          C * (X : ℝ) ^ (1 / 2 - δ : ℝ))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      let D₁ := nthPrime n / Nat.floor (((nthPrime n / 210 : ℕ) : ℝ) ^ θ)
      |(∑ d ∈ (Finset.Icc 11 (2 * D₁)).filter (fun d ↦ Nat.Coprime d 210),
          andricaOctaveTaperWeight D₁ d *
            (chebyshevPsiRemainder ((counterexampleUpper n : ℝ) / (d : ℝ)) -
              chebyshevPsiRemainder ((nthPrime n : ℝ) / (d : ℝ)))) +
        (chebyshevPsiRemainder (counterexampleUpper n : ℝ) -
          chebyshevPsiRemainder (nthPrime n : ℝ))| ≤
        ε * (andricaSpan n : ℝ) := by
  have hev_g : ∀ᶠ n in Filter.atTop,
      ∀ g ∈ (210 : ℕ).divisors, ∀ K : ℕ,
        (1 / 3 : ℝ) * (((nthPrime n / 210 : ℕ) : ℝ) ^ θ) ≤ (K : ℝ) →
        (K : ℝ) ≤ (((nthPrime n / 210 : ℕ) : ℝ) ^ θ) →
        |∑ e ∈ Finset.Icc 1 ((nthPrime n / K) / g),
          (chebyshevPsiRemainder ((counterexampleUpper n : ℝ) / ((g * e : ℕ) : ℝ)) -
            chebyshevPsiRemainder ((nthPrime n : ℝ) / ((g * e : ℕ) : ℝ)))| ≤
          (ε / 16) * (andricaSpan n : ℝ) := by
    rw [Filter.eventually_all_finset]
    intro g hg
    have hg_lo : 1 ≤ g := Nat.pos_of_mem_divisors hg
    have hg_hi : g ≤ 210 := Nat.le_of_dvd (by decide) (Nat.dvd_of_mem_divisors hg)
    obtain ⟨Ng, hNg⟩ := exists_scaled_interval_chebyshevPsiRemainder_abs_sum_le_uniform_K
      hθ_lo hθ_hi hδ_pos hδ_hi hsingle hg_lo hg_hi (by positivity : 0 < ε / 16)
    exact Filter.eventually_atTop.mpr ⟨Ng, hNg⟩
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp hev_g
  have hp_atTop : Filter.Tendsto (fun n : ℕ ↦ (nthPrime n : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop.comp
      (Nat.nth_strictMono Nat.infinite_setOfPred_prime).tendsto_atTop
  have hL210_atTop : Filter.Tendsto (fun n : ℕ ↦ ((nthPrime n / 210 : ℕ) : ℝ))
      Filter.atTop Filter.atTop := by
    refine Filter.tendsto_atTop_atTop.mpr fun B ↦ ?_
    obtain ⟨M, hM⟩ := Filter.tendsto_atTop_atTop.mp hp_atTop (210 * B + 210)
    refine ⟨M, fun n hn ↦ ?_⟩
    have h1 := hM n hn
    have h2 : (nthPrime n : ℝ) ≤ 210 * ((nthPrime n / 210 : ℕ) : ℝ) + 209 := by
      have : nthPrime n ≤ 210 * (nthPrime n / 210) + 209 := by omega
      exact_mod_cast this
    linarith only [h1, h2]
  have hL210_θ_atTop : Filter.Tendsto (fun n : ℕ ↦ ((nthPrime n / 210 : ℕ) : ℝ) ^ θ)
      Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by linarith only [hθ_lo] : 0 < θ)).comp hL210_atTop
  have hL210_2θ1_atTop : Filter.Tendsto (fun n : ℕ ↦ ((nthPrime n / 210 : ℕ) : ℝ) ^ (2 * θ - 1 : ℝ))
      Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by linarith only [hθ_lo] : 0 < 2 * θ - 1)).comp hL210_atTop
  have hev_bd : ∀ᶠ n in Filter.atTop,
      (420 : ℝ) ≤ ((nthPrime n / 210 : ℕ) : ℝ) ∧
      (9 : ℝ) ≤ ((nthPrime n / 210 : ℕ) : ℝ) ^ θ ∧
      (1068504 : ℝ) ≤ ((nthPrime n / 210 : ℕ) : ℝ) ^ (2 * θ - 1 : ℝ) :=
    (hL210_atTop.eventually_ge_atTop 420).and
      ((hL210_θ_atTop.eventually_ge_atTop 9).and
        (hL210_2θ1_atTop.eventually_ge_atTop 1068504))
  obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp hev_bd
  refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
  have hn₁ : N₁ ≤ n := le_trans (le_max_left _ _) hn
  have hn₂ : N₂ ≤ n := le_trans (le_max_right _ _) hn
  rcases hN₂ n hn₂ with ⟨hL210_420, hL210_θ9, hL210_2θ1⟩
  set p := nthPrime n
  set U := counterexampleUpper n
  set H := andricaSpan n
  set L210 := p / 210
  set K₁ := Nat.floor ((L210 : ℝ) ^ θ)
  set D₁ := p / K₁
  set f : ℕ → ℝ := fun d ↦
    chebyshevPsiRemainder ((U : ℝ) / (d : ℝ)) - chebyshevPsiRemainder ((p : ℝ) / (d : ℝ))
  have hL210_pos : (0 : ℝ) < (L210 : ℝ) := lt_of_lt_of_le (by norm_num) hL210_420
  have hL210_ge1_R : (1 : ℝ) ≤ (L210 : ℝ) := by linarith only [hL210_420]
  have hK1_pos : 0 < K₁ := Nat.floor_pos.mpr (by linarith only [hL210_θ9])
  have hK1_pos_R : (0 : ℝ) < (K₁ : ℝ) := by exact_mod_cast hK1_pos
  have hK1_le : (K₁ : ℝ) ≤ (L210 : ℝ) ^ θ := Nat.floor_le (Real.rpow_nonneg hL210_pos.le _)
  have hK1_gt : (L210 : ℝ) ^ θ - 1 < (K₁ : ℝ) := by
    linarith only [Nat.lt_floor_add_one ((L210 : ℝ) ^ θ)]
  have hK1_ge_half : (1 / 2 : ℝ) * (L210 : ℝ) ^ θ ≤ (K₁ : ℝ) := by
    linarith only [hK1_gt, hL210_θ9]
  have hK1_ge_third : (1 / 3 : ℝ) * (L210 : ℝ) ^ θ ≤ (K₁ : ℝ) := by
    linarith only [hK1_ge_half, hL210_θ9]
  have hK1_le_L210 : K₁ ≤ L210 := by
    have h1 : (L210 : ℝ) ^ θ ≤ (L210 : ℝ) := by
      simpa using Real.rpow_le_rpow_of_exponent_le hL210_ge1_R (by linarith only [hθ_hi] : θ ≤ 1)
    exact_mod_cast hK1_le.trans h1
  have hL210_le_p : L210 ≤ p := Nat.div_le_self p 210
  have hK1_le_p : K₁ ≤ p := le_trans hK1_le_L210 hL210_le_p
  have hD1_ge1 : 1 ≤ D₁ := Nat.div_pos hK1_le_p hK1_pos
  have hD1_pos_R : (0 : ℝ) < (D₁ : ℝ) := by exact_mod_cast hD1_ge1
  have h2D1_succ_le_p : (2 * D₁) * (2 * D₁ + 1) ≤ p := by
    have hp_le_211 : (p : ℝ) ≤ 211 * (L210 : ℝ) := by
      have h420 : 420 ≤ L210 := by exact_mod_cast hL210_420
      have hnat : p ≤ 210 * L210 + 209 := by omega
      exact_mod_cast (by omega : p ≤ 211 * L210)
    have hD1K1_le : (D₁ : ℝ) * (K₁ : ℝ) ≤ (p : ℝ) := by
      exact_mod_cast Nat.div_mul_le_self p K₁
    have hD1_le_div : (D₁ : ℝ) ≤ (p : ℝ) / (K₁ : ℝ) := (le_div_iff₀ hK1_pos_R).mpr hD1K1_le
    have hL210_θ_pos : 0 < (L210 : ℝ) ^ θ := Real.rpow_pos_of_pos hL210_pos θ
    have hD1_le_422 : (D₁ : ℝ) ≤ 422 * (L210 : ℝ) ^ (1 - θ : ℝ) := by
      have h1 : (p : ℝ) / (K₁ : ℝ) ≤ (211 * (L210 : ℝ)) / ((1 / 2 : ℝ) * (L210 : ℝ) ^ θ) :=
        div_le_div₀ (by positivity) hp_le_211 (by positivity) hK1_ge_half
      have h2 : (211 * (L210 : ℝ)) / ((1 / 2 : ℝ) * (L210 : ℝ) ^ θ) =
          422 * (L210 : ℝ) ^ (1 - θ : ℝ) := by
        rw [show (211 * (L210 : ℝ)) / ((1 / 2 : ℝ) * (L210 : ℝ) ^ θ) =
            422 * ((L210 : ℝ) ^ (1 : ℝ) / (L210 : ℝ) ^ θ) by rw [Real.rpow_one]; ring,
          ← Real.rpow_sub hL210_pos]
      linarith only [hD1_le_div, h1, h2]
    have hprod_nat : (2 * D₁) * (2 * D₁ + 1) ≤ 6 * D₁ ^ 2 := by
      nlinarith only [hD1_ge1]
    have hprod_R : ((2 * D₁) * (2 * D₁ + 1) : ℝ) ≤ 6 * (D₁ : ℝ) ^ 2 := by
      exact_mod_cast hprod_nat
    have hsq_le : 6 * (D₁ : ℝ) ^ 2 ≤ 1068504 * (L210 : ℝ) ^ (2 - 2 * θ : ℝ) := by
      have h1 : (D₁ : ℝ) ^ 2 ≤ (422 * (L210 : ℝ) ^ (1 - θ : ℝ)) ^ 2 := by
        gcongr
      have h2 : (422 * (L210 : ℝ) ^ (1 - θ : ℝ)) ^ 2 =
          178084 * (L210 : ℝ) ^ (2 - 2 * θ : ℝ) := by
        rw [mul_pow, ← Real.rpow_natCast ((L210 : ℝ) ^ (1 - θ : ℝ)) 2, ← Real.rpow_mul hL210_pos.le]
        norm_num
        congr 2
        ring
      linarith only [h1, h2]
    have hfin_R : 1068504 * (L210 : ℝ) ^ (2 - 2 * θ : ℝ) ≤ (p : ℝ) := by
      have hnn : 0 ≤ (L210 : ℝ) ^ (2 - 2 * θ : ℝ) := Real.rpow_nonneg hL210_pos.le _
      have h1 : 1068504 * (L210 : ℝ) ^ (2 - 2 * θ : ℝ) ≤
          (L210 : ℝ) ^ (2 * θ - 1 : ℝ) * (L210 : ℝ) ^ (2 - 2 * θ : ℝ) :=
        mul_le_mul_of_nonneg_right hL210_2θ1 hnn
      have h2 : (L210 : ℝ) ^ (2 * θ - 1 : ℝ) * (L210 : ℝ) ^ (2 - 2 * θ : ℝ) = (L210 : ℝ) := by
        rw [← Real.rpow_add hL210_pos]
        have hexp : (2 * θ - 1 : ℝ) + (2 - 2 * θ) = 1 := by ring
        rw [hexp, Real.rpow_one]
      have h3 : (L210 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hL210_le_p
      linarith only [h1, h2, h3]
    exact_mod_cast hprod_R.trans (hsq_le.trans hfin_R)
  -- Uniform-in-D sharp bound for all D ∈ Ico D₁ (2 * D₁)
  have hsharp_D : ∀ D ∈ Finset.Ico D₁ (2 * D₁),
      |(∑ d ∈ (Finset.Icc 11 D).filter (fun d ↦ Nat.Coprime d 210), f d) + f 1| ≤
        ε * (H : ℝ) := by
    intro D hD
    rw [Finset.mem_Ico] at hD
    have hD_ge1 : 1 ≤ D := le_trans hD1_ge1 hD.1
    have hK_ex : ∃ K : ℕ,
        (1 / 3 : ℝ) * ((L210 : ℝ) ^ θ) ≤ (K : ℝ) ∧
        (K : ℝ) ≤ (L210 : ℝ) ^ θ ∧
        p / K = D := by
      by_cases hD_eq : D = D₁
      · exact ⟨K₁, hK1_ge_third, hK1_le, by rw [hD_eq]⟩
      · have hD_gt : D₁ + 1 ≤ D := by omega
        set KD := p / D
        have hD_pos : 0 < D := by omega
        have hD_pos_R : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD_pos
        have hKD_lt_K1 : KD < K₁ := by
          have hp_lt : p < K₁ * (D₁ + 1) := Nat.lt_mul_div_succ p hK1_pos
          have hKD_mul : KD * (D₁ + 1) ≤ KD * D := Nat.mul_le_mul_left KD hD_gt
          have hKD_D : KD * D ≤ p := Nat.div_mul_le_self p D
          nlinarith only [hp_lt, hKD_mul, hKD_D]
        have hKD_hi : (KD : ℝ) ≤ (L210 : ℝ) ^ θ := by
          have : (KD : ℝ) ≤ (K₁ : ℝ) := by exact_mod_cast hKD_lt_K1.le
          exact this.trans hK1_le
        have hKD_lo : (1 / 3 : ℝ) * ((L210 : ℝ) ^ θ) ≤ (KD : ℝ) := by
          have hD_lt_2D1 : (D : ℝ) < 2 * (D₁ : ℝ) := by exact_mod_cast hD.2
          have hD1K1_le : (D₁ : ℝ) * (K₁ : ℝ) ≤ (p : ℝ) := by
            exact_mod_cast Nat.div_mul_le_self p K₁
          have hDK1_lt_2p : (D : ℝ) * (K₁ : ℝ) < 2 * (p : ℝ) := by
            nlinarith only [hD_lt_2D1, hD1K1_le, hK1_pos_R]
          have hp_lt_DKD : (p : ℝ) < (D : ℝ) * ((KD : ℝ) + 1) := by
            exact_mod_cast Nat.lt_mul_div_succ p hD_pos
          have hmul_lt : (D : ℝ) * (K₁ : ℝ) < (D : ℝ) * (2 * ((KD : ℝ) + 1)) := by
            linarith only [hDK1_lt_2p, hp_lt_DKD]
          have hK1_lt : (K₁ : ℝ) < 2 * ((KD : ℝ) + 1) := lt_of_mul_lt_mul_left hmul_lt hD_pos_R.le
          linarith only [hK1_lt, hK1_gt, hL210_θ9]
        have hDD_le : D * (D + 1) ≤ p := by
          have h1 : D * (D + 1) ≤ (2 * D₁) * (2 * D₁ + 1) := by
            have hD_le : D ≤ 2 * D₁ := hD.2.le
            nlinarith only [hD_le]
          exact h1.trans h2D1_succ_le_p
        exact ⟨KD, hKD_lo, hKD_hi, div_div_self_eq_of_mul_succ_le hD_ge1 hDD_le⟩
    rcases hK_ex with ⟨K, hK_lo, hK_hi, hpK_eq⟩
    have hmob_id :
        ∑ g ∈ (210 : ℕ).divisors,
          (ArithmeticFunction.moebius g : ℝ) * (∑ e ∈ Finset.Icc 1 (D / g), f (g * e)) =
        (∑ d ∈ (Finset.Icc 11 D).filter (fun d ↦ Nat.Coprime d 210), f d) + f 1 := by
      have hinner : ∀ g ∈ (210 : ℕ).divisors,
          (∑ e ∈ Finset.Icc 1 (D / g), f (g * e)) =
            ∑ d ∈ Finset.Icc 1 D, if g ∣ d then f d else 0 := by
        intro g hg
        have hg_pos : 0 < g := Nat.pos_of_mem_divisors hg
        rw [← Finset.sum_filter]
        refine Finset.sum_bij (fun e _ ↦ g * e) ?_ ?_ ?_ (fun _ _ ↦ rfl)
        · intro e he
          rw [Finset.mem_Icc] at he
          rw [Finset.mem_filter, Finset.mem_Icc]
          refine ⟨⟨by nlinarith, ?_⟩, dvd_mul_right g e⟩
          exact le_trans (Nat.mul_le_mul_left g he.2) (Nat.mul_div_le D g)
        · intro e₁ _ e₂ _ heq
          exact Nat.eq_of_mul_eq_mul_left hg_pos heq
        · intro d hd
          rw [Finset.mem_filter, Finset.mem_Icc] at hd
          rcases hd with ⟨⟨hd1, hdD⟩, hgd⟩
          refine ⟨d / g, Finset.mem_Icc.mpr ⟨?_, Nat.div_le_div_right hdD⟩, Nat.mul_div_cancel' hgd⟩
          exact Nat.div_pos (Nat.le_of_dvd (by omega) hgd) hg_pos
      have hcongr :
          (∑ g ∈ (210 : ℕ).divisors,
            (ArithmeticFunction.moebius g : ℝ) * (∑ e ∈ Finset.Icc 1 (D / g), f (g * e))) =
          ∑ g ∈ (210 : ℕ).divisors,
            (ArithmeticFunction.moebius g : ℝ) * (∑ d ∈ Finset.Icc 1 D, if g ∣ d then f d else 0) :=
        Finset.sum_congr rfl fun g hg ↦ by rw [hinner g hg]
      rw [hcongr]
      have hswap :
          (∑ g ∈ (210 : ℕ).divisors,
            (ArithmeticFunction.moebius g : ℝ) * (∑ d ∈ Finset.Icc 1 D, if g ∣ d then f d else 0)) =
          ∑ d ∈ Finset.Icc 1 D,
            (∑ g ∈ ((210 : ℕ).divisors).filter (fun g ↦ g ∣ d),
              (ArithmeticFunction.moebius g : ℝ)) * f d := by
        have h1 :
            (∑ g ∈ (210 : ℕ).divisors,
              (ArithmeticFunction.moebius g : ℝ) * (∑ d ∈ Finset.Icc 1 D, if g ∣ d then f d else 0)) =
            ∑ g ∈ (210 : ℕ).divisors, ∑ d ∈ Finset.Icc 1 D,
              (if g ∣ d then (ArithmeticFunction.moebius g : ℝ) * f d else 0) := by
          refine Finset.sum_congr rfl fun g _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun d _ ↦ ?_
          split_ifs <;> ring
        rw [h1, Finset.sum_comm]
        refine Finset.sum_congr rfl fun d _ ↦ ?_
        rw [Finset.sum_mul, ← Finset.sum_filter]
      rw [hswap]
      have heval :
          (∑ d ∈ Finset.Icc 1 D,
            (∑ g ∈ ((210 : ℕ).divisors).filter (fun g ↦ g ∣ d),
              (ArithmeticFunction.moebius g : ℝ)) * f d) =
          ∑ d ∈ (Finset.Icc 1 D).filter (fun d ↦ Nat.Coprime d 210), f d := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun d hd ↦ ?_
        rw [Finset.mem_Icc] at hd
        rw [sum_moebius_divisors_210_dvd_eq hd.1]
        split_ifs <;> ring
      rw [heval]
      have hsplit1 :
          (Finset.Icc 1 D).filter (fun d ↦ Nat.Coprime d 210) =
            insert 1 ((Finset.Icc 11 D).filter (fun d ↦ Nat.Coprime d 210)) := by
        ext d
        simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert]
        constructor
        · rintro ⟨⟨hd1, hdD⟩, hcop⟩
          by_cases hd_eq1 : d = 1
          · exact Or.inl hd_eq1
          · right
            refine ⟨⟨?_, hdD⟩, hcop⟩
            by_contra hlt11
            have hd2 : 2 ≤ d := by omega
            have hd_le10 : d ≤ 10 := by omega
            interval_cases d <;> exact absurd hcop (by decide)
        · rintro (rfl | ⟨⟨hd11, hdD⟩, hcop⟩)
          · exact ⟨⟨le_refl 1, hD_ge1⟩, Nat.coprime_one_left 210⟩
          · exact ⟨⟨by omega, hdD⟩, hcop⟩
      have h1_not_mem : (1 : ℕ) ∉ (Finset.Icc 11 D).filter (fun d ↦ Nat.Coprime d 210) := by
        simp only [Finset.mem_filter, Finset.mem_Icc]
        omega
      rw [hsplit1, Finset.sum_insert h1_not_mem]
      ring
    rw [← hmob_id]
    have h1 :
        |∑ g ∈ (210 : ℕ).divisors,
          (ArithmeticFunction.moebius g : ℝ) * (∑ e ∈ Finset.Icc 1 (D / g), f (g * e))| ≤
        ∑ g ∈ (210 : ℕ).divisors,
          |(ArithmeticFunction.moebius g : ℝ) * (∑ e ∈ Finset.Icc 1 (D / g), f (g * e))| :=
      Finset.abs_sum_le_sum_abs _ _
    have h2 :
        (∑ g ∈ (210 : ℕ).divisors,
          |(ArithmeticFunction.moebius g : ℝ) * (∑ e ∈ Finset.Icc 1 (D / g), f (g * e))|) ≤
        ∑ _g ∈ (210 : ℕ).divisors, (ε / 16 : ℝ) * (H : ℝ) := by
      refine Finset.sum_le_sum fun g hg ↦ ?_
      rw [abs_mul]
      have hμ : |(ArithmeticFunction.moebius g : ℝ)| ≤ 1 := by
        have : |ArithmeticFunction.moebius g| ≤ 1 := ArithmeticFunction.abs_moebius_le_one
        exact_mod_cast this
      have hg_bd := hN₁ n hn₁ g hg K hK_lo hK_hi
      rw [hpK_eq] at hg_bd
      calc |(ArithmeticFunction.moebius g : ℝ)| * |∑ e ∈ Finset.Icc 1 (D / g), f (g * e)|
          ≤ 1 * ((ε / 16 : ℝ) * (H : ℝ)) :=
            mul_le_mul hμ hg_bd (abs_nonneg _) (by positivity)
        _ = (ε / 16 : ℝ) * (H : ℝ) := one_mul _
    have hcard : (210 : ℕ).divisors.card = 16 := by decide
    rw [Finset.sum_const, hcard, nsmul_eq_mul] at h2
    linarith only [h1, h2]
  -- Now Cesàro-average over D ∈ Finset.Ico D₁ (2 * D₁)
  have hcesaro :
      (∑ d ∈ (Finset.Icc 11 (2 * D₁)).filter (fun d ↦ Nat.Coprime d 210),
          andricaOctaveTaperWeight D₁ d * f d) + f 1 =
        (1 / (D₁ : ℝ)) * ∑ D ∈ Finset.Ico D₁ (2 * D₁),
          ((∑ d ∈ (Finset.Icc 11 D).filter (fun d ↦ Nat.Coprime d 210), f d) + f 1) := by
    have htap_eq :
        (∑ d ∈ (Finset.Icc 11 (2 * D₁)).filter (fun d ↦ Nat.Coprime d 210),
          andricaOctaveTaperWeight D₁ d * f d) =
        (1 / (D₁ : ℝ)) * ∑ D ∈ Finset.Ico D₁ (2 * D₁),
          ∑ d ∈ (Finset.Icc 11 D).filter (fun d ↦ Nat.Coprime d 210), f d := by
      have h1 :
          (∑ d ∈ (Finset.Icc 11 (2 * D₁)).filter (fun d ↦ Nat.Coprime d 210),
            andricaOctaveTaperWeight D₁ d * f d) =
          ∑ d ∈ (Finset.Icc 11 (2 * D₁)).filter (fun d ↦ Nat.Coprime d 210),
            (1 / (D₁ : ℝ)) * ∑ D ∈ Finset.Ico D₁ (2 * D₁),
              (if d ≤ D then f d else 0) := by
        refine Finset.sum_congr rfl fun d _ ↦ ?_
        rw [andricaOctaveTaperWeight_eq_sum_Ico hD1_ge1 d, div_eq_mul_inv, mul_assoc,
          Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun D _ ↦ ?_
        split_ifs <;> ring
      rw [h1, ← Finset.mul_sum, Finset.sum_comm]
      congr 1
      refine Finset.sum_congr rfl fun D hD ↦ ?_
      rw [Finset.mem_Ico] at hD
      rw [← Finset.sum_filter]
      congr 1
      ext d
      simp only [Finset.mem_filter, Finset.mem_Icc]
      omega
    have hf1_eq :
        f 1 = (1 / (D₁ : ℝ)) * ∑ _D ∈ Finset.Ico D₁ (2 * D₁), f 1 := by
      rw [Finset.sum_const, Nat.card_Ico, show 2 * D₁ - D₁ = D₁ by omega, nsmul_eq_mul]
      field_simp [hD1_pos_R.ne']
    rw [htap_eq]
    conv_lhs => rhs; rw [hf1_eq]
    rw [← mul_add, ← Finset.sum_add_distrib]
  have hsum_abs :
      |∑ D ∈ Finset.Ico D₁ (2 * D₁),
          ((∑ d ∈ (Finset.Icc 11 D).filter (fun d ↦ Nat.Coprime d 210), f d) + f 1)| ≤
        ∑ D ∈ Finset.Ico D₁ (2 * D₁), (ε * (H : ℝ)) :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun D hD ↦ hsharp_D D hD)
  rw [Finset.sum_const, Nat.card_Ico, show 2 * D₁ - D₁ = D₁ by omega, nsmul_eq_mul] at hsum_abs
  have hgoal :
      |(∑ d ∈ (Finset.Icc 11 (2 * D₁)).filter (fun d ↦ Nat.Coprime d 210),
          andricaOctaveTaperWeight D₁ d * f d) + f 1| ≤ ε * (H : ℝ) := by
    rw [hcesaro, abs_mul, abs_of_pos (one_div_pos.mpr hD1_pos_R)]
    calc (1 / (D₁ : ℝ)) *
          |∑ D ∈ Finset.Ico D₁ (2 * D₁),
            ((∑ d ∈ (Finset.Icc 11 D).filter (fun d ↦ Nat.Coprime d 210), f d) + f 1)|
        ≤ (1 / (D₁ : ℝ)) * ((D₁ : ℝ) * (ε * (H : ℝ))) :=
          mul_le_mul_of_nonneg_left hsum_abs (one_div_pos.mpr hD1_pos_R).le
      _ = ε * (H : ℝ) := by field_simp [hD1_pos_R.ne']
  have hf1_simp : f 1 = chebyshevPsiRemainder (U : ℝ) - chebyshevPsiRemainder (p : ℝ) := by
    dsimp only [f]
    simp only [Nat.cast_one, div_one]
  rw [hf1_simp] at hgoal
  exact hgoal

/-- **T122.4 (Endgame Gateway `3P⁶'` — Zero-Loss `(19 / 20) * H = 0.95 H` Full-Octave Fejér-Tapered `Wheel-210` Gateway)**:
Upgrades `T121.4` from `(7 / 10) * H` to `(19 / 20) * H = 0.95 H` by recovering 100% of the octave taper penalty via Cesàro averaging. -/
theorem exists_unconditional_wheel210_nine_sixteenths_zeroLoss_octaveTapered_gateway :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      let D₁ := nthPrime n / Nat.floor (((nthPrime n / 210 : ℕ) : ℝ) ^ (9 / 16 : ℝ))
      (∑ d ∈ (Finset.Icc 11 (2 * D₁)).filter (fun d ↦ Nat.Coprime d 210),
        andricaOctaveTaperWeight D₁ d *
          (chebyshevPsiRemainder ((counterexampleUpper n : ℝ) / (d : ℝ)) -
            chebyshevPsiRemainder ((nthPrime n : ℝ) / (d : ℝ)))) ≤
        (19 / 20 : ℝ) * (andricaSpan n : ℝ) →
      AndricaAt n := by
  have hsingle :
      ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 1 ≤ X →
        ∀ K : ℕ, (K : ℝ) ≤ (X : ℝ) ^ (9 / 16 : ℝ) →
          |∑ k ∈ Finset.Icc 2 K,
            ArithmeticFunction.vonMangoldt k * (Int.fract ((X : ℝ) / (k : ℝ)) - 1 / 2)| ≤
            C * (X : ℝ) ^ (1 / 2 - (3 / 2000 : ℝ) : ℝ) := by
    have hexp : (1 / 2 - (3 / 2000 : ℝ) : ℝ) = 997 / 2000 := by norm_num
    rw [hexp]
    exact exists_abs_sum_vonMangoldt_fract_nine_sixteenths
  obtain ⟨N₁, hN₁⟩ := exists_wheel210_octaveTaper_abs_add_chebyshevPsiRemainder_le_of_single
    (θ := 9 / 16) (δ := 3 / 2000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hsingle (ε := 1 / 80) (by norm_num)
  have hp_atTop : Filter.Tendsto (fun n : ℕ ↦ (nthPrime n : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop.comp
      (Nat.nth_strictMono Nat.infinite_setOfPred_prime).tendsto_atTop
  have hp14_atTop : Filter.Tendsto (fun n : ℕ ↦ (nthPrime n : ℝ) ^ (1 / 4 : ℝ))
      Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp hp_atTop
  have hev : ∀ᶠ n in Filter.atTop,
      (16 : ℝ) ≤ (nthPrime n : ℝ) ∧
      (20480 : ℝ) ≤ (nthPrime n : ℝ) ^ (1 / 4 : ℝ) :=
    (hp_atTop.eventually_ge_atTop 16).and (hp14_atTop.eventually_ge_atTop 20480)
  obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp hev
  refine ⟨max N₁ N₂, fun n hn htap ↦ ?_⟩
  by_contra hnot
  have hn₁ : N₁ ≤ n := le_trans (le_max_left _ _) hn
  have hn₂ : N₂ ≤ n := le_trans (le_max_right _ _) hn
  rcases hN₂ n hn₂ with ⟨hp16, hp14_ge⟩
  set p := nthPrime n
  set U := counterexampleUpper n
  set H := andricaSpan n
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith only [hp16]
  have hsqrt_pos : 0 < Real.sqrt (p : ℝ) := Real.sqrt_pos.mpr hp_pos
  have hsqrt_ge4 : 4 ≤ Real.sqrt (p : ℝ) := by
    have : (4 : ℝ) ^ 2 ≤ (p : ℝ) := by linarith only [hp16]
    simpa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)] using Real.sqrt_le_sqrt this
  set η : ℝ := 1 / Real.sqrt (p : ℝ)
  have hη0 : 0 < η := one_div_pos.mpr hsqrt_pos
  have hη_le : η ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hsqrt_ge4
  have hmul_sq_eq : (p : ℝ) * (1 + η) ^ 2 = (Real.sqrt (p : ℝ) + 1) ^ 2 := by
    dsimp only [η]
    calc (p : ℝ) * (1 + 1 / Real.sqrt (p : ℝ)) ^ 2
        = (Real.sqrt (p : ℝ)) ^ 2 * (1 + 1 / Real.sqrt (p : ℝ)) ^ 2 := by
            rw [Real.sq_sqrt hp_pos.le]
      _ = (Real.sqrt (p : ℝ) * (1 + 1 / Real.sqrt (p : ℝ))) ^ 2 := by ring
      _ = (Real.sqrt (p : ℝ) + 1) ^ 2 := by
            rw [mul_add, mul_one, mul_one_div_cancel hsqrt_pos.ne']
  have hno_primes : ∀ q : ℕ, q.Prime →
      ¬((p : ℝ) < (q : ℝ) ∧ (q : ℝ) ≤ (p : ℝ) * (1 + η) ^ 2) := by
    intro q hq ⟨hpq, hq_le⟩
    rw [hmul_sq_eq] at hq_le
    have hpq_nat : p < q := Nat.cast_lt.mp hpq
    have hq_le_U : q ≤ U := Nat.le_floor hq_le
    have hq_mem : q ∈ counterexampleInterval n := by
      rw [counterexampleInterval, Finset.mem_Ioc]
      exact ⟨hpq_nat, hq_le_U⟩
    exact not_prime_of_mem_counterexampleInterval hnot hq_mem hq
  have hpsi_bd := psi_sub_psi_le_of_primeFree_mul_sq (by linarith only [hp16]) hη0 hη_le hno_primes
  have hU_le_mul_sq : (U : ℝ) ≤ (p : ℝ) * (1 + η) ^ 2 := by
    rw [hmul_sq_eq]
    exact Nat.floor_le (by positivity)
  have hpsi_U_sub_p :
      Chebyshev.psi (U : ℝ) - Chebyshev.psi (p : ℝ) ≤
        4 * (Real.log (8 * (p : ℝ))) ^ 2 := by
    have hmono : Chebyshev.psi (U : ℝ) ≤ Chebyshev.psi ((p : ℝ) * (1 + η) ^ 2) :=
      Chebyshev.psi_mono hU_le_mul_sq
    have hη_sqrt : η * Real.sqrt (p : ℝ) = 1 := by
      dsimp only [η]
      exact one_div_mul_cancel hsqrt_pos.ne'
    have h2u_le : 2 * (p : ℝ) * (1 + η) ^ 2 ≤ 8 * (p : ℝ) := by
      rw [mul_assoc, hmul_sq_eq]
      have h1_le_sqrt : 1 ≤ Real.sqrt (p : ℝ) := by linarith only [hsqrt_ge4]
      have hsq : (Real.sqrt (p : ℝ) + 1) ^ 2 ≤ (2 * Real.sqrt (p : ℝ)) ^ 2 := by
        gcongr
        linarith only [h1_le_sqrt]
      rw [mul_pow, Real.sq_sqrt hp_pos.le] at hsq
      linarith only [hsq]
    have h2u_pos : 0 < 2 * (p : ℝ) * (1 + η) ^ 2 := by positivity
    have h2u_ge1 : 1 ≤ 2 * (p : ℝ) * (1 + η) ^ 2 := by
      have h1 : 1 ≤ (1 + η) ^ 2 := by nlinarith only [hη0]
      nlinarith only [hp16, h1]
    have hlog_le : Real.log (2 * (p : ℝ) * (1 + η) ^ 2) ≤ Real.log (8 * (p : ℝ)) :=
      Real.log_le_log h2u_pos h2u_le
    have hlog_sq_le : (Real.log (2 * (p : ℝ) * (1 + η) ^ 2)) ^ 2 ≤ (Real.log (8 * (p : ℝ))) ^ 2 := by
      have hlog_nn : 0 ≤ Real.log (2 * (p : ℝ) * (1 + η) ^ 2) := Real.log_nonneg h2u_ge1
      gcongr
    rw [hη_sqrt] at hpsi_bd
    linarith only [hmono, hpsi_bd, hlog_sq_le]
  have hlog8p_sq : 4 * (Real.log (8 * (p : ℝ))) ^ 2 ≤ (1 / 80 : ℝ) * (H : ℝ) := by
    have h8p_pos : 0 < 8 * (p : ℝ) := by positivity
    have h8p18_pos : 0 < (8 * (p : ℝ)) ^ (1 / 8 : ℝ) := Real.rpow_pos_of_pos h8p_pos _
    have hlog_le : Real.log (8 * (p : ℝ)) ≤ 8 * (8 * (p : ℝ)) ^ (1 / 8 : ℝ) := by
      have hA : Real.log (8 * (p : ℝ)) = 8 * Real.log ((8 * (p : ℝ)) ^ (1 / 8 : ℝ)) := by
        rw [Real.log_rpow h8p_pos]; ring
      have hB := Real.log_le_sub_one_of_pos h8p18_pos
      linarith only [hA, hB]
    have hlog_nn : 0 ≤ Real.log (8 * (p : ℝ)) := Real.log_nonneg (by linarith only [hp16])
    have hsq1 : (Real.log (8 * (p : ℝ))) ^ 2 ≤ (8 * (8 * (p : ℝ)) ^ (1 / 8 : ℝ)) ^ 2 := by
      gcongr
    have hsq2 : (8 * (8 * (p : ℝ)) ^ (1 / 8 : ℝ)) ^ 2 = 64 * (8 * (p : ℝ)) ^ (1 / 4 : ℝ) := by
      rw [mul_pow, ← Real.rpow_natCast ((8 * (p : ℝ)) ^ (1 / 8 : ℝ)) 2,
        ← Real.rpow_mul h8p_pos.le]
      norm_num
    have h8_14 : (8 : ℝ) ^ (1 / 4 : ℝ) ≤ 2 := by
      have h1 : (8 : ℝ) ^ (1 / 4 : ℝ) ≤ (16 : ℝ) ^ (1 / 4 : ℝ) :=
        Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
      have h2 : (16 : ℝ) ^ (1 / 4 : ℝ) = ((2 : ℝ) ^ (4 : ℕ)) ^ (1 / 4 : ℝ) := by norm_num
      rw [h2, ← Real.rpow_natCast (2 : ℝ) 4, ← Real.rpow_mul (by norm_num)] at h1
      norm_num at h1
      exact h1
    have h8p14 : (8 * (p : ℝ)) ^ (1 / 4 : ℝ) ≤ 2 * (p : ℝ) ^ (1 / 4 : ℝ) := by
      rw [Real.mul_rpow (by norm_num) hp_pos.le]
      exact mul_le_mul_of_nonneg_right h8_14 (Real.rpow_nonneg hp_pos.le _)
    have hp14_pos : 0 < (p : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hp_pos _
    have h512_le : 512 * (p : ℝ) ^ (1 / 4 : ℝ) ≤ (1 / 40 : ℝ) * Real.sqrt (p : ℝ) := by
      have h1 : (512 : ℝ) ≤ (1 / 40 : ℝ) * (p : ℝ) ^ (1 / 4 : ℝ) := by linarith only [hp14_ge]
      have h2 : 512 * (p : ℝ) ^ (1 / 4 : ℝ) ≤
          ((1 / 40 : ℝ) * (p : ℝ) ^ (1 / 4 : ℝ)) * (p : ℝ) ^ (1 / 4 : ℝ) :=
        mul_le_mul_of_nonneg_right h1 hp14_pos.le
      have h3 : ((1 / 40 : ℝ) * (p : ℝ) ^ (1 / 4 : ℝ)) * (p : ℝ) ^ (1 / 4 : ℝ) =
          (1 / 40 : ℝ) * Real.sqrt (p : ℝ) := by
        rw [mul_assoc, ← Real.rpow_add hp_pos, Real.sqrt_eq_rpow]
        norm_num
      linarith only [h2, h3]
    have hH_gt : 2 * Real.sqrt (p : ℝ) < (H : ℝ) := by
      have hH_def : H = 1 + ⌊2 * Real.sqrt (p : ℝ)⌋₊ := rfl
      rw [hH_def]
      push_cast
      linarith only [Nat.lt_floor_add_one (2 * Real.sqrt (p : ℝ))]
    linarith only [hsq1, hsq2, h8p14, h512_le, hH_gt]
  have hU_eq : U = p + H := by
    dsimp only [U, p, H]
    rw [counterexampleUpper_eq]
    unfold andricaSpan
    omega
  have hrem_le :
      chebyshevPsiRemainder (U : ℝ) - chebyshevPsiRemainder (p : ℝ) ≤
        -(79 / 80 : ℝ) * (H : ℝ) := by
    have hUp_R : (U : ℝ) = (p : ℝ) + (H : ℝ) := by exact_mod_cast hU_eq
    unfold chebyshevPsiRemainder
    linarith only [hpsi_U_sub_p, hlog8p_sq, hUp_R]
  set D₁ := p / Nat.floor (((p / 210 : ℕ) : ℝ) ^ (9 / 16 : ℝ))
  have hS_bd :
      |(∑ d ∈ (Finset.Icc 11 (2 * D₁)).filter (fun d ↦ Nat.Coprime d 210),
          andricaOctaveTaperWeight D₁ d *
            (chebyshevPsiRemainder ((U : ℝ) / (d : ℝ)) -
              chebyshevPsiRemainder ((p : ℝ) / (d : ℝ)))) +
        (chebyshevPsiRemainder (U : ℝ) - chebyshevPsiRemainder (p : ℝ))| ≤
        (1 / 80 : ℝ) * (H : ℝ) := hN₁ n hn₁
  have hS_low := (abs_le.mp hS_bd).1
  have htap' :
      (∑ d ∈ (Finset.Icc 11 (2 * D₁)).filter (fun d ↦ Nat.Coprime d 210),
        andricaOctaveTaperWeight D₁ d *
          (chebyshevPsiRemainder ((U : ℝ) / (d : ℝ)) -
            chebyshevPsiRemainder ((p : ℝ) / (d : ℝ)))) ≤
        (19 / 20 : ℝ) * (H : ℝ) := htap
  have hH_pos : (0 : ℝ) < (H : ℝ) := by
    have hH_def : H = 1 + ⌊2 * Real.sqrt (p : ℝ)⌋₊ := rfl
    rw [hH_def]
    positivity
  linarith only [hS_low, htap', hrem_le, hH_pos]

end Andrica
