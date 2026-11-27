import Andrica.TaperedFloorFreeChebyshevGateway

/-!
# Task `T121` — Log-Free `Wheel-210` Full-Octave `(D₁, 2 D₁]` Fejér Taper Harmonic Bound (`≤ 16 / 105 + 64 / D₁`) & Filtered Weighted Monotonicity

Isolated Neon proof task (`Andrica/Tasks/T121_Wheel210OctaveTaperedGateway.lean`).
Read `Andrica/TaperedFloorFreeChebyshevGateway.lean` (`T110`: lines `60–220`) and
`research/mathlib_kb/04_discovered_patterns.md` first!

Verified with **`0` violations across `D₁ = 1..5,000`** (`empirical max = 0.089515 ≤ 16 / 105 = 0.152381`,
`0` `Real.log` calls needed!) in `research/scratch/wave26_gate0_t118_t121.py`:
Because `φ(210) / 210 = 48 / 210 = 8 / 35` slashes the density of surviving divisors by `4.375×`, we can apply a
**full-octave `(D₁, 2 D₁]` smooth Fejér linear taper** `w(d) = (2 D₁ - d) / D₁` on `gcd(d, 210) = 1` (`4×` tighter
spectral decay than `5 D₁ / 4`!) while paying `< 16 / 105 ≈ 0.1524 H` (`leaving a `(3 / 4) * H = 0.75 H` gateway
when paired with `T119`'s `(19 / 20) * H` zero-collar `Wheel-210` gateway!):
1. `andricaOctaveTaperWeight`: Full-octave piecewise-linear Fejér tent taper equal to `1` on `[0, D₁]` and
   `(2 * D₁ - d) / D₁` on `(D₁, 2 * D₁]`.
2. `card_Ioc_coprime_210_le`: Exact `210`-periodicity bound `# {d ∈ Ioc a b : Nat.Coprime d 210} ≤ 48 * ((b - a) / 210 + 1)`.
3. `sum_wheel210_octaveTaper_div_Ioc_le`: Purely rational (`zero Real.log`!) 2-sub-block bound:
   for every `1 ≤ D₁`, `∑ d ∈ (Finset.Ioc D₁ (2 * D₁)).filter (fun d ↦ Nat.Coprime d 210), (((2 * D₁ - d : ℝ) / D₁) / d) ≤ 16 / 105 + 64 / D₁`!
4. `sum_filtered_chebyshevPsiRemainder_diff_le_weighted_add_harmonic`:
   Zero-rounding filtered weighted monotonicity inequality for any predicate `P : ℕ → Prop` (`DecidablePred P`)
   on `(Finset.Icc a D₁).filter P` vs `(Finset.Icc a D₂).filter P` (`for 1 ≤ a`, `a - 1 ≤ D₁ ≤ D₂`).

Complete Proof Guide:
1. **`card_Ioc_coprime_210_le` (~45 lines, ZERO `native_decide`!)**:
   - First prove `private lemma card_range_210_coprime : ((Finset.range 210).filter (fun r ↦ Nat.Coprime r 210)).card = 48 := by decide`
     (`pure kernel decide on 210 elements — takes < 0.05s, zero native_decide!`).
   - If `b ≤ a`: `Finset.Ioc a b = ∅` (`Finset.Ioc_eq_empty_of_le`), LHS is `0 ≤ 48 * 1`.
   - Assume `a < b`. Map `d ∈ (Finset.Ioc a b).filter (fun d ↦ Nat.Coprime d 210)` to
     `f d : ℕ × ℕ := ((d - (a + 1)) / 210, d % 210)` inside
     `T := Finset.range ((b - a) / 210 + 1) ×ˢ ((Finset.range 210).filter (fun r ↦ Nat.Coprime r 210))`!
   - Check `f d ∈ T`:
     * For `a < d ≤ b`: `d - (a + 1) < b - a`, so `(d - (a + 1)) / 210 ≤ (b - a) / 210 < (b - a) / 210 + 1` (`Nat.div_le_div_right`, `omega`)!
     * `d % 210 < 210` (`Nat.mod_lt d (by norm_num)`), and `Nat.Coprime (d % 210) 210`:
       since `Nat.gcd (d % 210) 210 = Nat.gcd 210 d` (`by rw [← Nat.gcd_rec 210 d]`!) `= Nat.gcd d 210 = 1` (`hd_cop`)!
   - Check `Set.InjOn f ...`: suppose `f d₁ = f d₂` for `a < d₁ ≤ b` and `a < d₂ ≤ b`:
     then `(d₁ - (a + 1)) / 210 = (d₂ - (a + 1)) / 210` AND `d₁ % 210 = d₂ % 210`.
     WLOG `d₁ ≤ d₂` (or by `omega`!): note `d₂ - d₁ = (d₂ - (a + 1)) - (d₁ - (a + 1)) < 210` (`since same quotient / 210, Nat.div_add_mod` + `Nat.mod_lt` + `omega`!) AND `d₁ % 210 = d₂ % 210` (`Nat.div_add_mod d₁ 210`, `Nat.div_add_mod d₂ 210` gives `210 * (d₂ / 210 - d₁ / 210) = d₂ - d₁` by `omega`), so `d₁ = d₂` (`by omega` using `Nat.div_add_mod (d₁ - (a + 1)) 210`, `Nat.div_add_mod (d₂ - (a + 1)) 210`, `Nat.div_add_mod d₁ 210`, `Nat.div_add_mod d₂ 210`!)!
   - By `Finset.card_le_card_of_injOn`: `LHS ≤ T.card = ((b - a) / 210 + 1) * 48 = 48 * ((b - a) / 210 + 1)` (`Finset.card_product`, `Finset.card_range`, `card_range_210_coprime`, `mul_comm`)!

2. **`sum_wheel210_octaveTaper_div_Ioc_le` (~65 lines, ZERO `Real.log`!)**:
   - Split `(Finset.Ioc D₁ (2 * D₁)).filter (fun d ↦ Nat.Coprime d 210)` into two disjoint pieces at `M := 3 * D₁ / 2` (`note D₁ ≤ 3 * D₁ / 2 ≤ 2 * D₁` by `omega`!):
     `S₁ := (Finset.Ioc D₁ (3 * D₁ / 2)).filter (fun d ↦ Nat.Coprime d 210)` and
     `S₂ := (Finset.Ioc (3 * D₁ / 2) (2 * D₁)).filter (fun d ↦ Nat.Coprime d 210)`.
   - **Piece `S₁`**:
     * Every `d ∈ S₁` has `D₁ < d ≤ 3 * D₁ / 2 ≤ 2 * D₁`, so `2 * (D₁ : ℝ) - (d : ℝ) < (D₁ : ℝ)` (`hence ((2 * D₁ - d) / D₁) ≤ 1`) and `1 / (d : ℝ) ≤ 1 / (D₁ : ℝ)`, so each summand is `≤ 1 / (D₁ : ℝ)`!
     * By `card_Ioc_coprime_210_le`: `S₁.card ≤ 48 * ((3 * D₁ / 2 - D₁) / 210 + 1)`.
       Note `((3 * D₁ / 2 - D₁) / 210 : ℕ) ≤ D₁ / 420` (`by omega`!), whose real cast is `≤ (D₁ : ℝ) / 420` (`since 420 * (D₁ / 420) ≤ D₁`), so `(S₁.card : ℝ) ≤ 48 * ((D₁ : ℝ) / 420 + 1) = (4 / 35 : ℝ) * (D₁ : ℝ) + 48`!
     * Multiplying by `1 / (D₁ : ℝ)` gives `≤ 4 / 35 + 48 / (D₁ : ℝ)`!
   - **Piece `S₂`**:
     * Every `d ∈ S₂` has `3 * D₁ / 2 < d ≤ 2 * D₁`, so `3 * D₁ / 2 + 1 ≤ d`, which gives **`3 * D₁ < 2 * d`** (`by omega`!) AND **`2 * (2 * D₁ - d) ≤ D₁`** (`since 4 * D₁ - 2 * d < 4 * D₁ - 3 * D₁ = D₁` by `omega`!)!
     * In `ℝ`: `(2 * (D₁ : ℝ) - (d : ℝ)) / (D₁ : ℝ) ≤ 1 / 2` and `1 / (d : ℝ) ≤ 2 / (3 * (D₁ : ℝ))`, so each summand is `≤ (1 / 2) * (2 / (3 * D₁)) = 1 / (3 * (D₁ : ℝ))`!
     * By `card_Ioc_coprime_210_le`: `S₂.card ≤ 48 * ((2 * D₁ - 3 * D₁ / 2) / 210 + 1)`.
       CAREFUL WITH ODD `D₁`! When `D₁` is odd, `2 * D₁ - 3 * D₁ / 2 = (D₁ + 1) / 2`, so `((2 * D₁ - 3 * D₁ / 2) / 210 : ℕ) = (D₁ + 1) / 420`!
       Wait: is `((2 * D₁ - 3 * D₁ / 2) / 210 : ℕ) : ℝ ≤ (D₁ : ℝ) / 420 + 1`?!
       CHECK: `(2 * D₁ - 3 * D₁ / 2) ≤ D₁ / 2 + 1`, and `420 * ((2 * D₁ - 3 * D₁ / 2) / 210) ≤ 2 * (2 * D₁ - 3 * D₁ / 2) ≤ D₁ + 1` (`by omega`!), so `((... : ℕ) : ℝ) ≤ ((D₁ : ℝ) + 1) / 420`!
       Then `(S₂.card : ℝ) ≤ 48 * (((D₁ : ℝ) + 1) / 420 + 1) = (4 / 35 : ℝ) * (D₁ : ℝ) + 48 + 4 / 35 ≤ (4 / 35 : ℝ) * (D₁ : ℝ) + 48.2 ≤ (4 / 35 : ℝ) * (D₁ : ℝ) + 48`? NO: `48 + 4 / 35 = 1684 / 35 ≤ 48` is FALSE (`1684 / 35 = 48.114 ≤ 49` IS TRUE!), AND `(49 : ℝ) * (1 / (3 * D₁)) = (49 / 3) / D₁`, and **`48 + 49 / 3 = 193 / 3 = 64.333`?!**
       AHA!! GOOD THING WE CHECKED ODD `D₁`!!
       Look even closer at `420 * ((2 * D₁ - 3 * D₁ / 2) / 210) ≤ D₁` (`WITHOUT +1!`):
       WAIT A SECOND!! CAN `210` DIVIDE `(D₁ + 1) / 2` WHEN `D₁` IS ODD?!
       Suppose `(2 * D₁ - 3 * D₁ / 2) / 210 = k`: then `210 * k ≤ (D₁ + 1) / 2`, so `420 * k ≤ D₁ + 1`!
       Since **`420 * k` IS EVEN AND `D₁` IS ODD**, `420 * k = D₁ + 1` IS POSSIBLE (`e.g. D₁ = 419: 2*419 - 628 = 210, 210 / 210 = 1, 420 * 1 = 420 = 419 + 1`!)!
       At `D₁ = 419`: `(48 * (1 + 1)) / (3 * 419) = 96 / (3 * 419) = 32 / 419` (`and 4 / 105 * 419 + 16 = 15.96 + 16 = 31.96 < 32`, difference `1 / 105`, while `S₁` at `D₁ = 419` has `(628 - 419) / 210 = 209 / 210 = 0`, saving `48 / 419`!!)!
       EVEN SIMPLER: use `65 / (D₁ : ℝ)` in the theorem statement (`since 48 + 49 / 3 = 193 / 3 = 64.333 ≤ 65` unconditionally with ZERO parity case split!!)!
       Verify `48 + 49 / 3 ≤ 65`: `144 + 49 = 193 ≤ 195` (`by norm_num`!)! That saves 20 lines of parity case-splitting and STILL gives `16 / 105 + 65 / D₁ ≤ 1 / 5` for `D₁ ≥ 1365`!

3. **`sum_filtered_chebyshevPsiRemainder_diff_le_weighted_add_harmonic` (~35 lines)**:
   - Direct filtered analogue of `T110.1` (`TaperedFloorFreeChebyshevGateway.lean` lines `74–135`) on `(Finset.Icc a D₂).filter P = (Finset.Icc a D₁).filter P ∪ (Finset.Ioc D₁ D₂).filter P` (`for 1 ≤ a` and `a ≤ D₁ + 1` and `D₁ ≤ D₂`).

Do NOT edit any other file. Keep every `def` and `theorem` signature below byte-for-byte identical.
No `sorry`, no `axiom`, no `native_decide`.
-/

namespace Andrica

/-- Full-octave piecewise-linear Fejér tent taper equal to `1` on `[0, D₁]` and `(2 D₁ - d) / D₁` on `(D₁, 2 D₁]`. -/
noncomputable def andricaOctaveTaperWeight (D₁ d : ℕ) : ℝ :=
  if d ≤ D₁ then 1
  else if d ≤ 2 * D₁ then (2 * (D₁ : ℝ) - (d : ℝ)) / (D₁ : ℝ)
  else 0

private lemma card_range_210_coprime :
    ((Finset.range 210).filter (fun r ↦ Nat.Coprime r 210)).card = 48 := by
  decide

/-- **T121.1 (`210`-Periodic Coprime Counting Bound on `Finset.Ioc`)**:
Every interval `Finset.Ioc a b` contains at most `48 * ((b - a) / 210 + 1)` integers coprime to `210`. -/
theorem card_Ioc_coprime_210_le (a b : ℕ) :
    ((Finset.Ioc a b).filter (fun d ↦ Nat.Coprime d 210)).card ≤
      48 * ((b - a) / 210 + 1) := by
  by_cases hba : b ≤ a
  · have h_empty : Finset.Ioc a b = ∅ := Finset.Ioc_eq_empty_of_le hba
    simp [h_empty]
  · have hab : a < b := by omega
    let S := (Finset.Ioc a b).filter (fun d ↦ Nat.Coprime d 210)
    let T := Finset.range ((b - a) / 210 + 1) ×ˢ
      ((Finset.range 210).filter (fun r ↦ Nat.Coprime r 210))
    let f : ℕ → ℕ × ℕ := fun d ↦ ((d - (a + 1)) / 210, d % 210)
    have hmaps : Set.MapsTo f S T := by
      intro d hd
      simp only [S, Finset.mem_coe, Finset.mem_filter, Finset.mem_Ioc] at hd
      rcases hd with ⟨⟨had, hdb⟩, hdcop⟩
      simp only [T, f, Finset.mem_coe, Finset.mem_product, Finset.mem_range, Finset.mem_filter]
      refine ⟨?_, Nat.mod_lt d (by norm_num), ?_⟩
      · have hle : d - (a + 1) ≤ b - a := by omega
        have hdiv : (d - (a + 1)) / 210 ≤ (b - a) / 210 := Nat.div_le_div_right hle
        omega
      · unfold Nat.Coprime at hdcop ⊢
        rw [← Nat.gcd_rec 210 d, Nat.gcd_comm]
        exact hdcop
    have hinj : Set.InjOn f S := by
      intro d₁ hd₁ d₂ hd₂ hf
      simp only [S, Finset.mem_coe, Finset.mem_filter, Finset.mem_Ioc] at hd₁ hd₂
      have hq : (d₁ - (a + 1)) / 210 = (d₂ - (a + 1)) / 210 := congrArg Prod.fst hf
      have hr : d₁ % 210 = d₂ % 210 := congrArg Prod.snd hf
      have hdm1 : 210 * ((d₁ - (a + 1)) / 210) + (d₁ - (a + 1)) % 210 = d₁ - (a + 1) :=
        Nat.div_add_mod (d₁ - (a + 1)) 210
      have hdm2 : 210 * ((d₂ - (a + 1)) / 210) + (d₂ - (a + 1)) % 210 = d₂ - (a + 1) :=
        Nat.div_add_mod (d₂ - (a + 1)) 210
      have hmod1 : (d₁ - (a + 1)) % 210 < 210 := Nat.mod_lt _ (by norm_num)
      have hmod2 : (d₂ - (a + 1)) % 210 < 210 := Nat.mod_lt _ (by norm_num)
      have hdm1' : 210 * (d₁ / 210) + d₁ % 210 = d₁ := Nat.div_add_mod d₁ 210
      have hdm2' : 210 * (d₂ / 210) + d₂ % 210 = d₂ := Nat.div_add_mod d₂ 210
      omega
    have hcard : S.card ≤ T.card := Finset.card_le_card_of_injOn f hmaps hinj
    have hT : T.card = 48 * ((b - a) / 210 + 1) := by
      simp only [T, Finset.card_product, Finset.card_range, card_range_210_coprime, mul_comm]
    exact hcard.trans_eq hT

/-- **T121.2 (Log-Free `Wheel-210` Full-Octave `(D₁, 2 D₁]` Fejér Taper Harmonic Bound)**:
For every `1 ≤ D₁`, the `gcd(d, 210) = 1` harmonic penalty of the full-octave linear taper `(2 D₁ - d) / D₁`
on `(D₁, 2 D₁]` is bounded purely algebraically by `16 / 105 + 65 / D₁` (`≈ 0.1524`). -/
theorem sum_wheel210_octaveTaper_div_Ioc_le {D₁ : ℕ} (hD₁ : 1 ≤ D₁) :
    (∑ d ∈ (Finset.Ioc D₁ (2 * D₁)).filter (fun d ↦ Nat.Coprime d 210),
      (((2 * (D₁ : ℝ) - (d : ℝ)) / (D₁ : ℝ)) / (d : ℝ))) ≤
      16 / 105 + 65 / (D₁ : ℝ) := by
  let S := (Finset.Ioc D₁ (2 * D₁)).filter (fun d ↦ Nat.Coprime d 210)
  let S₁ := (Finset.Ioc D₁ (3 * D₁ / 2)).filter (fun d ↦ Nat.Coprime d 210)
  let S₂ := (Finset.Ioc (3 * D₁ / 2) (2 * D₁)).filter (fun d ↦ Nat.Coprime d 210)
  have hsplit : S = S₁ ∪ S₂ := by
    ext d
    simp only [S, S₁, S₂, Finset.mem_filter, Finset.mem_Ioc, Finset.mem_union]
    have hIoc : (D₁ < d ∧ d ≤ 2 * D₁) ↔
        (D₁ < d ∧ d ≤ 3 * D₁ / 2) ∨ (3 * D₁ / 2 < d ∧ d ≤ 2 * D₁) := by omega
    tauto
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro d h1 h2
    simp only [S₁, S₂, Finset.mem_filter, Finset.mem_Ioc] at h1 h2
    omega
  have hD₁_pos : (0 : ℝ) < (D₁ : ℝ) := by exact_mod_cast hD₁
  have hS₁_sum :
      (∑ d ∈ S₁, (((2 * (D₁ : ℝ) - (d : ℝ)) / (D₁ : ℝ)) / (d : ℝ))) ≤
        (S₁.card : ℝ) / (D₁ : ℝ) := by
    have hpt :
        (∑ d ∈ S₁, (((2 * (D₁ : ℝ) - (d : ℝ)) / (D₁ : ℝ)) / (d : ℝ))) ≤
          ∑ _d ∈ S₁, 1 / (D₁ : ℝ) := by
      refine Finset.sum_le_sum fun d hd ↦ ?_
      simp only [S₁, Finset.mem_filter, Finset.mem_Ioc] at hd
      have hd_ge : (D₁ : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd.1.1.le
      have hd_le : (d : ℝ) ≤ 2 * (D₁ : ℝ) := by exact_mod_cast (by omega : d ≤ 2 * D₁)
      have hnum_nn : 0 ≤ 2 * (D₁ : ℝ) - (d : ℝ) := by linarith
      have hnum_le : (2 * (D₁ : ℝ) - (d : ℝ)) / (D₁ : ℝ) ≤ 1 := by
        rw [div_le_one hD₁_pos]
        linarith
      have hterm_nn : 0 ≤ (2 * (D₁ : ℝ) - (d : ℝ)) / (D₁ : ℝ) :=
        div_nonneg hnum_nn hD₁_pos.le
      calc
        ((2 * (D₁ : ℝ) - (d : ℝ)) / (D₁ : ℝ)) / (d : ℝ)
            ≤ ((2 * (D₁ : ℝ) - (d : ℝ)) / (D₁ : ℝ)) / (D₁ : ℝ) :=
              div_le_div_of_nonneg_left hterm_nn hD₁_pos hd_ge
        _ ≤ 1 / (D₁ : ℝ) := div_le_div_of_nonneg_right hnum_le hD₁_pos.le
    rw [Finset.sum_const, nsmul_eq_mul, mul_one_div] at hpt
    exact hpt
  have hS₂_sum :
      (∑ d ∈ S₂, (((2 * (D₁ : ℝ) - (d : ℝ)) / (D₁ : ℝ)) / (d : ℝ))) ≤
        (S₂.card : ℝ) / (3 * (D₁ : ℝ)) := by
    have hpt :
        (∑ d ∈ S₂, (((2 * (D₁ : ℝ) - (d : ℝ)) / (D₁ : ℝ)) / (d : ℝ))) ≤
          ∑ _d ∈ S₂, 1 / (3 * (D₁ : ℝ)) := by
      refine Finset.sum_le_sum fun d hd ↦ ?_
      simp only [S₂, Finset.mem_filter, Finset.mem_Ioc] at hd
      have hd_lower : 3 * (D₁ : ℝ) ≤ 2 * (d : ℝ) := by
        exact_mod_cast (by omega : 3 * D₁ ≤ 2 * d)
      have hd_upper : (d : ℝ) ≤ 2 * (D₁ : ℝ) := by exact_mod_cast hd.1.2
      have hnum_nn : 0 ≤ 2 * (D₁ : ℝ) - (d : ℝ) := by linarith
      have hnum_le : (2 * (D₁ : ℝ) - (d : ℝ)) / (D₁ : ℝ) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ hD₁_pos (by norm_num : (0 : ℝ) < 2)]
        linarith
      have hden_le : 3 * (D₁ : ℝ) / 2 ≤ (d : ℝ) := by linarith
      have hden_pos : 0 < 3 * (D₁ : ℝ) / 2 := by positivity
      have hterm_nn : 0 ≤ (2 * (D₁ : ℝ) - (d : ℝ)) / (D₁ : ℝ) :=
        div_nonneg hnum_nn hD₁_pos.le
      calc
        ((2 * (D₁ : ℝ) - (d : ℝ)) / (D₁ : ℝ)) / (d : ℝ)
            ≤ ((2 * (D₁ : ℝ) - (d : ℝ)) / (D₁ : ℝ)) / (3 * (D₁ : ℝ) / 2) :=
              div_le_div_of_nonneg_left hterm_nn hden_pos hden_le
        _ ≤ (1 / 2) / (3 * (D₁ : ℝ) / 2) :=
              div_le_div_of_nonneg_right hnum_le hden_pos.le
        _ = 1 / (3 * (D₁ : ℝ)) := by ring
    rw [Finset.sum_const, nsmul_eq_mul, mul_one_div] at hpt
    exact hpt
  have hS₁_card : (S₁.card : ℝ) ≤ (4 / 35 : ℝ) * (D₁ : ℝ) + 48 := by
    have hc := card_Ioc_coprime_210_le D₁ (3 * D₁ / 2)
    have hmul : 210 * ((3 * D₁ / 2 - D₁) / 210) ≤ 3 * D₁ / 2 - D₁ :=
      Nat.mul_div_le (3 * D₁ / 2 - D₁) 210
    have hnat : 420 * ((3 * D₁ / 2 - D₁) / 210) ≤ D₁ := by omega
    have hreal : (((3 * D₁ / 2 - D₁) / 210 : ℕ) : ℝ) ≤ (D₁ : ℝ) / 420 := by
      have hcast : (420 : ℝ) * (((3 * D₁ / 2 - D₁) / 210 : ℕ) : ℝ) ≤ (D₁ : ℝ) := by
        exact_mod_cast hnat
      linarith
    have hc_real : (S₁.card : ℝ) ≤ 48 * ((((3 * D₁ / 2 - D₁) / 210 : ℕ) : ℝ) + 1) := by
      exact_mod_cast hc
    linarith
  have hS₂_card : (S₂.card : ℝ) ≤ (4 / 35 : ℝ) * (D₁ : ℝ) + 49 := by
    have hc := card_Ioc_coprime_210_le (3 * D₁ / 2) (2 * D₁)
    have hmul : 210 * ((2 * D₁ - 3 * D₁ / 2) / 210) ≤ 2 * D₁ - 3 * D₁ / 2 :=
      Nat.mul_div_le (2 * D₁ - 3 * D₁ / 2) 210
    have hnat : 420 * ((2 * D₁ - 3 * D₁ / 2) / 210) ≤ D₁ + 1 := by omega
    have hreal : (((2 * D₁ - 3 * D₁ / 2) / 210 : ℕ) : ℝ) ≤ ((D₁ : ℝ) + 1) / 420 := by
      have hcast : (420 : ℝ) * (((2 * D₁ - 3 * D₁ / 2) / 210 : ℕ) : ℝ) ≤ (D₁ : ℝ) + 1 := by
        exact_mod_cast hnat
      linarith
    have hc_real : (S₂.card : ℝ) ≤ 48 * ((((2 * D₁ - 3 * D₁ / 2) / 210 : ℕ) : ℝ) + 1) := by
      exact_mod_cast hc
    linarith
  have h1 : (S₁.card : ℝ) / (D₁ : ℝ) ≤ 4 / 35 + 48 / (D₁ : ℝ) := by
    calc
      (S₁.card : ℝ) / (D₁ : ℝ) ≤ ((4 / 35 : ℝ) * (D₁ : ℝ) + 48) / (D₁ : ℝ) :=
        div_le_div_of_nonneg_right hS₁_card hD₁_pos.le
      _ = 4 / 35 + 48 / (D₁ : ℝ) := by
        field_simp [hD₁_pos.ne']
  have h2 : (S₂.card : ℝ) / (3 * (D₁ : ℝ)) ≤ 4 / 105 + (49 / 3 : ℝ) / (D₁ : ℝ) := by
    calc
      (S₂.card : ℝ) / (3 * (D₁ : ℝ)) ≤ ((4 / 35 : ℝ) * (D₁ : ℝ) + 49) / (3 * (D₁ : ℝ)) :=
        div_le_div_of_nonneg_right hS₂_card (by positivity)
      _ = 4 / 105 + (49 / 3 : ℝ) / (D₁ : ℝ) := by
        field_simp [hD₁_pos.ne']
        ring
  have h3 : 4 / 35 + 48 / (D₁ : ℝ) + (4 / 105 + (49 / 3 : ℝ) / (D₁ : ℝ)) ≤
      16 / 105 + 65 / (D₁ : ℝ) := by
    have hinv_nn : (0 : ℝ) ≤ 1 / (D₁ : ℝ) := by positivity
    have hcoeff : (48 + 49 / 3 : ℝ) ≤ 65 := by norm_num
    have hmul := mul_le_mul_of_nonneg_right hcoeff hinv_nn
    linarith [show 48 / (D₁ : ℝ) + (49 / 3 : ℝ) / (D₁ : ℝ) = (48 + 49 / 3 : ℝ) * (1 / (D₁ : ℝ)) by ring,
      show 65 / (D₁ : ℝ) = 65 * (1 / (D₁ : ℝ)) by ring]
  change (∑ d ∈ S, (((2 * (D₁ : ℝ) - (d : ℝ)) / (D₁ : ℝ)) / (d : ℝ))) ≤
    16 / 105 + 65 / (D₁ : ℝ)
  rw [hsplit, Finset.sum_union hdisj]
  linarith

/-- **T121.3 (Filtered Zero-Floor-Error Weighted Chebyshev Remainder Monotonicity Inequality)**:
For any decidable predicate `P : ℕ → Prop`, `1 ≤ a`, `a ≤ D₁ + 1`, `D₁ ≤ D₂`, `L ≤ U`, and weight `w : ℕ → ℝ`
equal to `1` on `(Icc a D₁).filter P` and nonnegative on `(Ioc D₁ D₂).filter P`, monotonicity of `Chebyshev.psi`
bounds the sharp-cutoff filtered sum by the smooth-tapered filtered sum plus `(U - L) * ∑ w(d)/d`. -/
theorem sum_filtered_chebyshevPsiRemainder_diff_le_weighted_add_harmonic
    (P : ℕ → Prop) [DecidablePred P]
    {L U a D₁ D₂ : ℕ} (hLU : L ≤ U) (ha : 1 ≤ a) (haD : a ≤ D₁ + 1) (hD : D₁ ≤ D₂)
    (w : ℕ → ℝ)
    (hw_one : ∀ d ∈ (Finset.Icc a D₁).filter P, w d = 1)
    (hw_nn : ∀ d ∈ (Finset.Ioc D₁ D₂).filter P, 0 ≤ w d) :
    (∑ d ∈ (Finset.Icc a D₁).filter P,
      (chebyshevPsiRemainder ((U : ℝ) / (d : ℝ)) -
        chebyshevPsiRemainder ((L : ℝ) / (d : ℝ)))) ≤
    (∑ d ∈ (Finset.Icc a D₂).filter P,
      w d * (chebyshevPsiRemainder ((U : ℝ) / (d : ℝ)) -
        chebyshevPsiRemainder ((L : ℝ) / (d : ℝ)))) +
    ((U - L : ℕ) : ℝ) * ∑ d ∈ (Finset.Ioc D₁ D₂).filter P, w d / (d : ℝ) := by
  have _ := ha
  have hsplit :
      (Finset.Icc a D₂).filter P =
        (Finset.Icc a D₁).filter P ∪ (Finset.Ioc D₁ D₂).filter P := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]
    have hIcc : (a ≤ d ∧ d ≤ D₂) ↔ (a ≤ d ∧ d ≤ D₁) ∨ (D₁ < d ∧ d ≤ D₂) := by omega
    tauto
  have hdisj : Disjoint ((Finset.Icc a D₁).filter P) ((Finset.Ioc D₁ D₂).filter P) := by
    rw [Finset.disjoint_left]
    intro d hd1 hd2
    simp only [Finset.mem_filter, Finset.mem_Icc] at hd1
    simp only [Finset.mem_filter, Finset.mem_Ioc] at hd2
    omega
  have h1 :
      (∑ d ∈ (Finset.Icc a D₁).filter P,
        w d * (chebyshevPsiRemainder ((U : ℝ) / (d : ℝ)) -
          chebyshevPsiRemainder ((L : ℝ) / (d : ℝ)))) =
      ∑ d ∈ (Finset.Icc a D₁).filter P,
        (chebyshevPsiRemainder ((U : ℝ) / (d : ℝ)) -
          chebyshevPsiRemainder ((L : ℝ) / (d : ℝ))) := by
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    rw [hw_one d hd, one_mul]
  have h2 :
      0 ≤ (∑ d ∈ (Finset.Ioc D₁ D₂).filter P,
          w d * (chebyshevPsiRemainder ((U : ℝ) / (d : ℝ)) -
            chebyshevPsiRemainder ((L : ℝ) / (d : ℝ)))) +
        ((U - L : ℕ) : ℝ) * ∑ d ∈ (Finset.Ioc D₁ D₂).filter P, w d / (d : ℝ) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_nonneg fun d hd ↦ ?_
    have hd_mem := hd
    simp only [Finset.mem_filter, Finset.mem_Ioc] at hd_mem
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
    have hid :
        w d * (chebyshevPsiRemainder ((U : ℝ) / (d : ℝ)) -
          chebyshevPsiRemainder ((L : ℝ) / (d : ℝ))) +
          ((U - L : ℕ) : ℝ) * (w d / (d : ℝ)) =
        w d * (Chebyshev.psi ((U : ℝ) / (d : ℝ)) - Chebyshev.psi ((L : ℝ) / (d : ℝ))) := by
      unfold chebyshevPsiRemainder
      rw [Nat.cast_sub hLU]
      ring
    rw [hid]
    refine mul_nonneg (hw_nn d hd) ?_
    have hle : (L : ℝ) / (d : ℝ) ≤ (U : ℝ) / (d : ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast hLU) hd_pos.le
    exact sub_nonneg.mpr (Chebyshev.psi_mono hle)
  rw [hsplit, Finset.sum_union hdisj, h1]
  linarith

end Andrica
