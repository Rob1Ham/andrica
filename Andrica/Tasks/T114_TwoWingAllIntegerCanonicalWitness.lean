import Andrica.SingleBaseAndCoprimeDiscriminant
import Andrica.ZoneKInjectivityAndCanonicalBijection

/-!
# Task `T114` — Unfiltered All-Integer Two-Wing `(s + 1)^2` Canonical Bijection, Sharp `c ≥ -(2k - 1)` Bound, Global `(k, w)` Injectivity & Gateway `3T''`

Isolated Neon proof task (`Andrica/Tasks/T114_TwoWingAllIntegerCanonicalWitness.lean`).
Read `Andrica/ZoneKInjectivityAndCanonicalBijection.lean` (`T109`: lines `228–723`),
`Andrica/CanonicalRootLinearBoundAndInjectivity.lean` (`T113`: lines `61–167`), and
`Andrica/SingleBaseAndCoprimeDiscriminant.lean` (`T108`: `succ_sqrt_sq_mem_and_both_halves_nonempty`) first!

Verified with **`0` violations across `28,792` exhaustive `(A, δ)` pairs (`111,086` witnesses, `0` brute-force mismatches) and `11,436,271` shifts up to `p_n = 4,652,353`** in `research/scratch/wave25_gate0_t114_t117.py` and `research/scratch/wave25_twowing_and_depth2_hyperbola.py`:
Drops `Wheel-210` (`gcd(m, 210) = 1`) **completely** AND covers **both wings** `δ < 0` and `δ > 0` around `A^2 = (s + 1)^2` for **every** `5 ≤ nthPrime n` (`3 ≤ A`) by replacing `0 < B - w ≤ 2 k^2 A` with the division-free strict proper-divisor inequalities `2 k^2 < B - w < k^2 (B + w)` (`⇔ 2 ≤ d < q`):
1. `allIntTwoWingWitnessSet`: Division-free canonical witness set on `(k, c, w) ∈ [1, A/2] × [-A, A] × [-2A, 2A]`.
2. `allIntTwoWingWitness_bounds_and_dvd`: Sharp lower bound `-(2 * (k : ℤ) - 1) ≤ c` (`from d * (c + 2k) = (u - 1)^2 + (δ + 2A - 1) ≥ 1`), `(2 * k : ℤ) ∣ (c - w)`, and `|w| ≤ 2 * A`.
3. `two_mul_card_allIntTwoWingWitnessSet_add_two_eq`: Exact `2 * |W_all(A, δ)| + 2 = τ((A^2 + δ).toNat)` bijection across **all** integers `δ ∈ [-(2A - 2), 2A] \ {0}` (`even, divisible by 3, 5, 7, pronic A(A-1), everything!`).
4. `allIntTwoWingWitness_kw_injective`: Global `(k, w) ↦ (δ, c)` strict injectivity across ANY window `Finset.Ioc Δ₀ (Δ₀ + 2 * A)` with `-(2A - 1) ≤ Δ₀` (`exact +1 slack: k(δ₂ - δ₁) ≥ (2A - 1)k + 1 > (2A - 1)k`).
5. `prime_iff_allIntTwoWingWitnessSet_eq_empty` & `andricaAt_iff_exists_twoWing_witnessSet_empty` (**Endgame Gateway `3T''`, exact `↔` for ALL `5 ≤ nthPrime n`**): Unfiltered division-free single-base `AndricaAt` equivalence!

Complete Proof Guide:
1. **Core Forward Lemma (`allIntFwd_spec`)**:
   - Define `allIntFwd (A : ℕ) (p : ℕ × ℤ × ℤ) : ℕ := ((2 * (A : ℤ) * (p.1 : ℤ) + p.2.1 - p.2.2) / (2 * (p.1 : ℤ) ^ 2)).toNat`.
   - Given `(k, c, w) ∈ allIntTwoWingWitnessSet A δ` (`with 3 ≤ A` and `-(2 * (A : ℤ) - 2) ≤ δ`):
     * Set `B : ℤ := 2 * (A : ℤ) * k + c`, `dZ : ℤ := (B - w) / (2 * k^2)`. Since `(2 * k^2) ∣ (B - w)`, `B - w = 2 * k^2 * dZ`.
     * From `2 * k^2 < B - w` and `1 ≤ k`, `2 ≤ dZ` (`nlinarith` / `omega`)!
     * Set `qZ : ℤ := k^2 * dZ + w`, so `B + w = 2 * qZ`.
     * From `B - w < k^2 * (B + w)`: `2 * k^2 * dZ < 2 * k^2 * qZ`, so `dZ < qZ` (`since 1 ≤ k`)!
     * From `B^2 - 4 * k^2 * (A^2 + δ) = w^2`: `(2 * k^2 * dZ) * (2 * qZ) = (B - w) * (B + w) = 4 * k^2 * (A^2 + δ)`, cancelling `4 * k^2 > 0` gives **`dZ * qZ = (A : ℤ)^2 + δ`**!
     * Let `u : ℤ := (A : ℤ) - k * dZ`. Note `w - c = B - 2 * k^2 * dZ - c = 2 * k * u`, so `(2 * (k : ℤ)) ∣ (c - w)` (`witness -u`) and `-dZ < 2 * u ≤ dZ` (`cancelling 2 * k^2 > 0` from `-(B - w) < 2 * k * (w - c) ≤ B - w`).
     * Check `dZ * c = u^2 + δ`: since `2 * qZ = B + w = 2 * A * k + c + (2 * k * u + c) = 2 * k * (k * dZ + 2 * u) + 2 * c` (`using A = k * dZ + u`), `qZ = k^2 * dZ + 2 * k * u + c`, so `(A : ℤ)^2 + δ = dZ * qZ = (k * dZ + u)^2 - u^2 + dZ * c = (A : ℤ)^2 - u^2 + dZ * c`, hence **`dZ * c = u^2 + δ`** (`by linarith` / `ring`)!
     * Now **`dZ * (c + 2 * (k : ℤ)) = dZ * c + 2 * k * dZ = (u^2 + δ) + 2 * ((A : ℤ) - u) = (u - 1)^2 + (δ + 2 * (A : ℤ) - 1) ≥ 1`** (`since -(2 * A - 2) ≤ δ` and `0 ≤ (u - 1)^2`)! Since `2 ≤ dZ`, `1 ≤ c + 2 * k`, i.e., **`-(2 * (k : ℤ) - 1) ≤ c`**!
     * And `|w| ≤ 2 * (A : ℤ)` follows immediately from `w ∈ Finset.Icc (-(2 * A)) (2 * A)` in the filter domain (`abs_le.mpr`)!
     * If also `δ ≤ 2 * (A : ℤ)`: could `A + 1 ≤ dZ`? Then `A + 2 ≤ qZ`, so `(A : ℤ)^2 + δ = dZ * qZ ≥ (A + 1) * (A + 2) = A^2 + 3 * A + 2 > A^2 + 2 * A`, contradiction! Thus `2 ≤ d ≤ A` and `d < m / d` (`where m := ((A : ℤ)^2 + δ).toNat`, `(m : ℤ) = A^2 + δ ≥ 5`)!
2. **Core Backward Lemma (`allIntBwd_spec`)**:
   - Given `3 ≤ A`, `-(2 * (A : ℤ) - 2) ≤ δ ≤ 2 * (A : ℤ)`, `δ ≠ 0`, `m := ((A : ℤ)^2 + δ).toNat`, and `d ∈ m.divisors.filter (fun d ↦ 1 < d ∧ d < m / d)`:
     * Note `(m : ℤ) = (A : ℤ)^2 + δ ≥ (A - 1)^2 + 1 ≥ 5`, `2 ≤ d`, `q := m / d` has `d * q = m` and `d < q`. Since `m ≤ A^2 + 2 * A < (A + 1) * (A + 2)`, we have `d ≤ A`!
     * Define `rem := (A : ℤ) % d`, `q0 := (A : ℤ) / d`, `kZ := if 2 * rem ≤ d then q0 else q0 + 1`, `u := if 2 * rem ≤ d then rem else rem - d`.
     * Check `1 ≤ kZ ≤ A / 2`:
       - `2 * kZ * d = 2 * A - 2 * u ≥ 2 * A - d ≥ A ≥ 3 > 0 ⟹ 1 ≤ kZ`.
       - If `d = 2`: `rem = (A : ℤ) % 2 ∈ {0, 1}` (`Int.emod_nonneg`, `Int.emod_lt_of_pos`), so `2 * rem ≤ 2`, hence `kZ = (A : ℤ) / 2 = ((A / 2 : ℕ) : ℤ)`!
       - If `3 ≤ d`: `6 * kZ ≤ 2 * kZ * d = 2 * A - 2 * u ≤ 2 * A + (d - 1) ≤ 3 * A - 1` (`since -d < 2 * u` in `ℤ` means `-2 * u ≤ d - 1`!), so `2 * kZ < A`, hence `kZ.toNat ≤ A / 2` (`omega`)!
     * Since `d ∣ m` (`(A : ℤ)^2 + δ = d * q`), `(d : ℤ) ∣ u^2 + δ` (`witness q - k^2 * d - 2 * k * u`). Set `c : ℤ := (u^2 + δ) / d`, so `d * c = u^2 + δ`.
     * Bounds on `c`:
       - Lower: `d * (c + 2 * k) = (u - 1)^2 + (δ + 2 * A - 1) ≥ 1 ⟹ -(2 * k - 1) ≤ c`, and since `2 * k ≤ A`, `-A ≤ c`!
       - Upper: `4 * u^2 ≤ d^2` and `δ ≤ 2 * A`, so `4 * d * c = 4 * u^2 + 4 * δ ≤ d^2 + 8 * A`. Now note `4 * d * (A + 1) - (d^2 + 8 * A) = (d - 2) * (4 * A - d + 2) + 4 ≥ 4 > 0` (`for 2 ≤ d ≤ A`), so `4 * d * c < 4 * d * (A + 1)`, hence `c ≤ A`!
     * Set `w : ℤ := 2 * k * u + c`. Bounds on `w`:
       - If `0 ≤ u`: `-2 * A ≤ -A ≤ c ≤ w ≤ 2 * k * u + c ≤ k * d + c = (A - u) + c ≤ A + A = 2 * A`!
       - If `u < 0`: `w ≤ c ≤ A ≤ 2 * A`; and `-2 * u ≤ d - 1 ⟹ -2 * k * u ≤ k * d - k`, plus `-c ≤ 2 * k - 1`, so `-w ≤ k * d + k - 1`. Multiply by `2`: `2 * (-w) ≤ 2 * k * d + 2 * k - 2 = (2 * A - 2 * u) + 2 * k - 2 ≤ 2 * A + (d - 1) + A - 2 ≤ 4 * A - 3 < 4 * A`, so `-2 * A ≤ w`!
     * Check `B - w = 2 * k^2 * d` (`> 2 * k^2` since `2 ≤ d`) and `B + w = 2 * q` (`so B - w = 2 * k^2 * d < 2 * k^2 * q = k^2 * (B + w)` since `d < q`!).
3. **Divisor Card Lemma (`2 * D_lt.card + 2 = m.divisors.card`)**:
   - Note `(A - 1)^2 < m < (A + 1)^2` and `m ≠ A^2` (`since δ ≠ 0`), so **`d * d ≠ m` for every `d : ℕ`** (`if d ≤ A - 1, d^2 ≤ (A-1)^2 < m; if d = A, d^2 = A^2 ≠ m; if A + 1 ≤ d, (A+1)^2 ≤ d^2`, contradiction!).
   - Hence `m.divisors` partitions cleanly into `{1, m}` (`card 2` since `5 ≤ m`), `D_lt := m.divisors.filter (fun d ↦ 1 < d ∧ d < m / d)`, and `D_gt := m.divisors.filter (fun d ↦ d < m ∧ m / d < d)`, with `d ↦ m / d` bijecting `D_lt` and `D_gt`!
4. **Global `(k, w)` Injectivity (`allIntTwoWingWitness_kw_injective`)**:
   - Note `Δ₀ + 1 ≤ δ_i` and `-(2 * A - 1) ≤ Δ₀` gives `-(2 * A - 2) ≤ δ_i`, so `allIntTwoWingWitness_bounds_and_dvd` gives `-(2 * k - 1) ≤ c_i` and `(2 * k : ℤ) ∣ (c_i - w)`!
   - Thus `(2 * k : ℤ) ∣ (c₂ - c₁)`. If `c₁ ≠ c₂`, WLOG `c₁ < c₂` (by symmetry), write `c₂ - c₁ = 2 * k * t` with `1 ≤ t : ℤ`!
   - Subtracting the two square equations gives `4 * k^2 * (δ₂ - δ₁) = B₂^2 - B₁^2 = 4 * k * t * (2 * A * k + c₁ + k * t)`, so `k * (δ₂ - δ₁) = t * (2 * A * k + c₁ + k * t)`!
   - Since `1 ≤ t`, `1 ≤ k`, `3 ≤ A`, and `-(2 * k - 1) ≤ c₁`, we have `2 * A * k + c₁ + k * t ≥ 2 * A * k - (2 * k - 1) + k = (2 * A - 1) * k + 1 > 0`, so `t * (2 * A * k + c₁ + k * t) ≥ (2 * A - 1) * k + 1`!
   - Meanwhile `δ₁, δ₂ ∈ Finset.Ioc Δ₀ (Δ₀ + 2 * A)` gives `δ₂ - δ₁ ≤ 2 * A - 1`, so `k * (δ₂ - δ₁) ≤ (2 * A - 1) * k`, contradiction by `nlinarith`!
   - Once `c₁ = c₂`, `4 * k^2 * (δ₂ - δ₁) = 0 ⟹ δ₁ = δ₂`!
5. **Primality & `AndricaAt` Equivalence (`Gateway 3T''`)**:
   - `m ≥ 5`: `m.Prime ↔ m.divisors.card = 2` (`prove in 10 lines via Nat.Prime.divisors` and `Nat.minFac_prime`: if `¬m.Prime`, `1 < m.minFac < m` so `{1, m.minFac, m} ⊆ m.divisors` has card `≥ 3`!). Combine with `2 * card + 2 = m.divisors.card` and `Finset.card_eq_zero`!
   - For `5 ≤ nthPrime n`: set `p := nthPrime n`, `U := counterexampleUpper n`, `s := Nat.sqrt p`, `A := s + 1`.
     * By `succ_sqrt_sq_mem_and_both_halves_nonempty` (`T108.1`), `p + 1 < A^2 ∧ A^2 + 1 ≤ U` (`so A^2 ∈ counterexampleInterval n` and `0 ∈ Icc ((p : ℤ) + 1 - A^2) ((U : ℤ) - A^2)`!).
     * Since `5 ≤ p`, `2 ≤ s` (`Nat.le_sqrt`), `3 ≤ A`, and `p ≠ s^2` (`since p.Prime` and `¬Nat.Prime (s * s)` by `Nat.not_prime_mul`), so `s^2 + 1 ≤ p`, giving `-(2 * A - 2) ≤ (p : ℤ) + 1 - A^2`!
     * By `oppermann_span_and_upper_dichotomy` (`T101.1`), `U ≤ p + 2 * s + 2`, and `p ≤ A^2 - 1`, so `(U : ℤ) - A^2 ≤ 2 * A - 1 ≤ 2 * A`!
     * Since `¬Nat.Prime (A ^ 2)` (`A ^ 2 = A * A`, `3 ≤ A`, `Nat.not_prime_mul`), `AndricaAt n ↔ ∃ m ∈ counterexampleInterval n, m.Prime ↔ ∃ m ∈ (counterexampleInterval n).erase (A ^ 2), m.Prime`, which bijects via `δ = (m : ℤ) - A^2` (`m = (A^2 + δ).toNat`) with `(Finset.Icc ((p : ℤ) + 1 - A^2) ((U : ℤ) - A^2)).erase 0`!

Do NOT edit any other file. Keep every `def` and `theorem` signature below byte-for-byte identical.
No `sorry`, no `axiom`, no `native_decide`.
-/

namespace Andrica

/-- Unfiltered division-free canonical signed discriminant witness set for `m = A^2 + δ` across BOTH wings
`δ ∈ [-(2A - 2), 2A] \ {0}` (`requiring ZERO gcd(m, 210) = 1 hypothesis`). -/
def allIntTwoWingWitnessSet (A : ℕ) (δ : ℤ) : Finset (ℕ × ℤ × ℤ) :=
  ((Finset.Icc 1 (A / 2)) ×ˢ
    ((Finset.Icc (-(A : ℤ)) (A : ℤ)) ×ˢ
      (Finset.Icc (-(2 * (A : ℤ))) (2 * (A : ℤ))))).filter
    (fun p ↦
      let k := p.1
      let c := p.2.1
      let w := p.2.2
      let B : ℤ := 2 * (A : ℤ) * (k : ℤ) + c
      B ^ 2 - 4 * (k : ℤ) ^ 2 * ((A : ℤ) ^ 2 + δ) = w ^ 2 ∧
      2 * (k : ℤ) ^ 2 < B - w ∧
      B - w < (k : ℤ) ^ 2 * (B + w) ∧
      (2 * (k : ℤ) ^ 2) ∣ (B - w) ∧
      -(B - w) < 2 * (k : ℤ) * (w - c) ∧
      2 * (k : ℤ) * (w - c) ≤ B - w)

private def allIntFwd (A : ℕ) (p : ℕ × ℤ × ℤ) : ℕ :=
  ((2 * (A : ℤ) * (p.1 : ℤ) + p.2.1 - p.2.2) / (2 * (p.1 : ℤ) ^ 2)).toNat

private def allIntBwd (A : ℕ) (δ : ℤ) (d : ℕ) : ℕ × ℤ × ℤ :=
  let dZ : ℤ := (d : ℤ)
  let AZ : ℤ := (A : ℤ)
  let rem : ℤ := AZ % dZ
  let q0 : ℤ := AZ / dZ
  let kZ : ℤ := if 2 * rem ≤ dZ then q0 else q0 + 1
  let u : ℤ := if 2 * rem ≤ dZ then rem else rem - dZ
  let c : ℤ := (u ^ 2 + δ) / dZ
  let k : ℕ := kZ.toNat
  let w : ℤ := 2 * (k : ℤ) * u + c
  (k, c, w)

private lemma allIntFwd_spec {A k : ℕ} {δ c w : ℤ}
    (hA : 3 ≤ A) (hδ_lo : -(2 * (A : ℤ) - 2) ≤ δ)
    (hp : (k, c, w) ∈ allIntTwoWingWitnessSet A δ) :
    let d := allIntFwd A (k, c, w)
    1 < d ∧
    (d : ℤ) ∣ ((A : ℤ) ^ 2 + δ) ∧
    (∃ q : ℕ, d * q = ((A : ℤ) ^ 2 + δ).toNat ∧ d < q) ∧
    2 * (A : ℤ) * (k : ℤ) + c - w = 2 * (k : ℤ) ^ 2 * (d : ℤ) ∧
    -(d : ℤ) < 2 * ((A : ℤ) - (k : ℤ) * (d : ℤ)) ∧
    2 * ((A : ℤ) - (k : ℤ) * (d : ℤ)) ≤ (d : ℤ) ∧
    1 ≤ k ∧
    -(2 * (k : ℤ) - 1) ≤ c ∧
    (2 * (k : ℤ)) ∣ (c - w) ∧
    |w| ≤ 2 * (A : ℤ) := by
  dsimp only
  rw [allIntTwoWingWitnessSet, Finset.mem_filter, Finset.mem_product,
    Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc, Finset.mem_Icc] at hp
  rcases hp with ⟨⟨⟨hk1, _hk_le⟩, ⟨⟨_hc_lo, _hc_hi⟩, hw_box⟩⟩,
    hsq, hBw_gt, hBw_lt, hdvd_Bw, hmid_lo, hmid_hi⟩
  dsimp only at hk1 hw_box hsq hBw_gt hBw_lt hdvd_Bw hmid_lo hmid_hi
  set B : ℤ := 2 * (A : ℤ) * (k : ℤ) + c
  set dZ : ℤ := (B - w) / (2 * (k : ℤ) ^ 2)
  have hBw_eq : B - w = 2 * (k : ℤ) ^ 2 * dZ := (Int.mul_ediv_cancel' hdvd_Bw).symm
  have hkZ1 : (1 : ℤ) ≤ (k : ℤ) := by exact_mod_cast hk1
  have h2k2_pos : 0 < 2 * (k : ℤ) ^ 2 := by nlinarith only [hkZ1]
  have hdZ_ge2 : 2 ≤ dZ := by
    by_contra hlt
    have hle1 : dZ ≤ 1 := by omega
    have hmul : 2 * (k : ℤ) ^ 2 * dZ ≤ 2 * (k : ℤ) ^ 2 := by nlinarith only [h2k2_pos, hle1]
    linarith only [hBw_gt, hBw_eq, hmul]
  have hd_eq : (allIntFwd A (k, c, w) : ℤ) = dZ := by
    have hd_nn : 0 ≤ dZ := by omega
    exact Int.toNat_of_nonneg hd_nn
  set d : ℕ := allIntFwd A (k, c, w)
  have hd_gt1 : 1 < d := by omega
  set qZ : ℤ := (k : ℤ) ^ 2 * dZ + w
  have hBpw : B + w = 2 * qZ := by
    dsimp [qZ]
    linarith only [hBw_eq]
  have hdZ_lt_qZ : dZ < qZ := by
    have hk2_pos : (0 : ℤ) < (k : ℤ) ^ 2 := by nlinarith only [hkZ1]
    have hmul_lt : 2 * (k : ℤ) ^ 2 * dZ < 2 * (k : ℤ) ^ 2 * qZ := by
      calc
        2 * (k : ℤ) ^ 2 * dZ = B - w := hBw_eq.symm
        _ < (k : ℤ) ^ 2 * (B + w) := hBw_lt
        _ = 2 * (k : ℤ) ^ 2 * qZ := by rw [hBpw]; ring
    by_contra hle
    have hle' : qZ ≤ dZ := by omega
    have hmul_le : 2 * (k : ℤ) ^ 2 * qZ ≤ 2 * (k : ℤ) ^ 2 * dZ := by nlinarith only [h2k2_pos, hle']
    linarith only [hmul_lt, hmul_le]
  have hB2_w2 : B ^ 2 - w ^ 2 = 4 * (k : ℤ) ^ 2 * ((A : ℤ) ^ 2 + δ) := by
    linarith only [hsq]
  have hmul_Z : 4 * (k : ℤ) ^ 2 * (dZ * qZ - ((A : ℤ) ^ 2 + δ)) = 0 := by
    calc
      4 * (k : ℤ) ^ 2 * (dZ * qZ - ((A : ℤ) ^ 2 + δ))
        = (2 * (k : ℤ) ^ 2 * dZ) * (2 * qZ) - 4 * (k : ℤ) ^ 2 * ((A : ℤ) ^ 2 + δ) := by ring
      _ = (B - w) * (B + w) - (B ^ 2 - w ^ 2) := by rw [← hBw_eq, ← hBpw, ← hB2_w2]
      _ = 0 := by ring
  have hdq_eq : dZ * qZ = (A : ℤ) ^ 2 + δ := by
    by_contra hne
    have h4k2_pos : 0 < 4 * (k : ℤ) ^ 2 := by nlinarith only [hkZ1]
    have hne' : dZ * qZ - ((A : ℤ) ^ 2 + δ) ≠ 0 := sub_ne_zero.mpr hne
    have hprod_ne : 4 * (k : ℤ) ^ 2 * (dZ * qZ - ((A : ℤ) ^ 2 + δ)) ≠ 0 :=
      mul_ne_zero (ne_of_gt h4k2_pos) hne'
    exact hprod_ne hmul_Z
  have hm_ge5 : 5 ≤ (A : ℤ) ^ 2 + δ := by
    have hAZ3 : (3 : ℤ) ≤ (A : ℤ) := by exact_mod_cast hA
    nlinarith only [hAZ3, hδ_lo]
  set m : ℕ := ((A : ℤ) ^ 2 + δ).toNat
  have hm_eq : (m : ℤ) = (A : ℤ) ^ 2 + δ := Int.toNat_of_nonneg (by omega)
  set q : ℕ := qZ.toNat
  have hq_eq : (q : ℤ) = qZ := Int.toNat_of_nonneg (by omega)
  have hd_mul_q : d * q = m := by
    have hZ : ((d * q : ℕ) : ℤ) = (m : ℤ) := by
      push_cast
      rw [hd_eq, hq_eq, hdq_eq, hm_eq]
    exact Nat.cast_injective hZ
  have hd_lt_q : d < q := by omega
  have hd_dvd_Z : (d : ℤ) ∣ ((A : ℤ) ^ 2 + δ) := ⟨qZ, by rw [hd_eq]; exact hdq_eq.symm⟩
  set u : ℤ := (A : ℤ) - (k : ℤ) * dZ
  have hwc_eq : w - c = 2 * (k : ℤ) * u := by
    have hB : B - w = 2 * (k : ℤ) ^ 2 * dZ := hBw_eq
    dsimp [B] at hB
    dsimp [u]
    linarith only [hB]
  have hdvd_cw : (2 * (k : ℤ)) ∣ (c - w) := by
    refine ⟨-u, ?_⟩
    linarith only [hwc_eq]
  have hmid_eq : 2 * (k : ℤ) * (w - c) = 2 * (k : ℤ) ^ 2 * (2 * u) := by
    rw [hwc_eq]
    ring
  have hu_lo : -dZ < 2 * u := by
    rw [hBw_eq, hmid_eq] at hmid_lo
    nlinarith only [h2k2_pos, hmid_lo]
  have hu_hi : 2 * u ≤ dZ := by
    rw [hBw_eq, hmid_eq] at hmid_hi
    nlinarith only [h2k2_pos, hmid_hi]
  have hq_exp : qZ = (k : ℤ) ^ 2 * dZ + 2 * (k : ℤ) * u + c := by
    have h2q : 2 * qZ = 2 * ((k : ℤ) ^ 2 * dZ + 2 * (k : ℤ) * u + c) := by
      have hA_eq : (A : ℤ) = (k : ℤ) * dZ + u := by dsimp [u]; ring
      calc
        2 * qZ = B + w := hBpw.symm
        _ = 2 * (A : ℤ) * (k : ℤ) + c + (2 * (k : ℤ) * u + c) := by
          dsimp [B]; linarith only [hwc_eq]
        _ = 2 * ((k : ℤ) * dZ + u) * (k : ℤ) + c + (2 * (k : ℤ) * u + c) := by rw [hA_eq]
        _ = 2 * ((k : ℤ) ^ 2 * dZ + 2 * (k : ℤ) * u + c) := by ring
    linarith only [h2q]
  have hdc_eq : dZ * c = u ^ 2 + δ := by
    have hA_eq : (A : ℤ) = (k : ℤ) * dZ + u := by dsimp [u]; ring
    have h1 : dZ * qZ = (A : ℤ) ^ 2 + δ := hdq_eq
    rw [hq_exp, hA_eq] at h1
    linarith only [h1]
  have h_c_lo : -(2 * (k : ℤ) - 1) ≤ c := by
    have hprod : dZ * (c + 2 * (k : ℤ)) = (u - 1) ^ 2 + (δ + 2 * (A : ℤ) - 1) := by
      have hkd : (k : ℤ) * dZ = (A : ℤ) - u := by dsimp [u]; ring
      calc
        dZ * (c + 2 * (k : ℤ)) = dZ * c + 2 * ((k : ℤ) * dZ) := by ring
        _ = (u ^ 2 + δ) + 2 * ((A : ℤ) - u) := by rw [hdc_eq, hkd]
        _ = (u - 1) ^ 2 + (δ + 2 * (A : ℤ) - 1) := by ring
    have hsq_nn : 0 ≤ (u - 1) ^ 2 := sq_nonneg (u - 1)
    have hpos : 1 ≤ dZ * (c + 2 * (k : ℤ)) := by linarith only [hprod, hsq_nn, hδ_lo]
    by_contra hlt
    have hle0 : c + 2 * (k : ℤ) ≤ 0 := by omega
    have hmul_le0 : dZ * (c + 2 * (k : ℤ)) ≤ 0 := by nlinarith only [hdZ_ge2, hle0]
    linarith only [hpos, hmul_le0]
  have hw_abs : |w| ≤ 2 * (A : ℤ) := abs_le.mpr hw_box
  refine ⟨hd_gt1, hd_dvd_Z, ⟨q, hd_mul_q, hd_lt_q⟩, ?_, ?_, ?_, hk1, h_c_lo, hdvd_cw, hw_abs⟩
  · rw [hd_eq]; exact hBw_eq
  · rw [hd_eq]; exact hu_lo
  · rw [hd_eq]; exact hu_hi

/-- **T114.1 (Sharp `c ≥ -(2k - 1)` Lower Bound, Mod-`2k` Congruence & Uniform `|w| ≤ 2 A` Root Bound)**:
Every witness `(k, c, w) ∈ allIntTwoWingWitnessSet A δ` (`3 ≤ A`, `-(2A - 2) ≤ δ`) satisfies
`-(2 * k - 1) ≤ c`, `(2 * k : ℤ) ∣ (c - w)`, and `|w| ≤ 2 * A`. -/
theorem allIntTwoWingWitness_bounds_and_dvd {A k : ℕ} {δ c w : ℤ}
    (hA : 3 ≤ A) (hδ_lo : -(2 * (A : ℤ) - 2) ≤ δ)
    (hp : (k, c, w) ∈ allIntTwoWingWitnessSet A δ) :
    -(2 * (k : ℤ) - 1) ≤ c ∧ (2 * (k : ℤ)) ∣ (c - w) ∧ |w| ≤ 2 * (A : ℤ) := by
  obtain ⟨_, _, _, _, _, _, _, hc_lo, hdvd_cw, hw_abs⟩ := allIntFwd_spec hA hδ_lo hp
  exact ⟨hc_lo, hdvd_cw, hw_abs⟩

private lemma allIntBwd_spec {A d : ℕ} {δ : ℤ}
    (hA : 3 ≤ A) (hδ_lo : -(2 * (A : ℤ) - 2) ≤ δ) (hδ_hi : δ ≤ 2 * (A : ℤ)) (_hδ_ne : δ ≠ 0)
    (hd : d ∈ (((A : ℤ) ^ 2 + δ).toNat).divisors.filter
      (fun d ↦ 1 < d ∧ d < (((A : ℤ) ^ 2 + δ).toNat) / d)) :
    let p := allIntBwd A δ d
    p ∈ allIntTwoWingWitnessSet A δ ∧
    2 * (A : ℤ) * (p.1 : ℤ) + p.2.1 - p.2.2 = 2 * (p.1 : ℤ) ^ 2 * (d : ℤ) ∧
    -(d : ℤ) < 2 * ((A : ℤ) - (p.1 : ℤ) * (d : ℤ)) ∧
    2 * ((A : ℤ) - (p.1 : ℤ) * (d : ℤ)) ≤ (d : ℤ) ∧
    1 ≤ p.1 := by
  dsimp only [allIntBwd]
  set m : ℕ := ((A : ℤ) ^ 2 + δ).toNat
  have hm_ge5_Z : 5 ≤ (A : ℤ) ^ 2 + δ := by
    have hAZ3 : (3 : ℤ) ≤ (A : ℤ) := by exact_mod_cast hA
    nlinarith only [hAZ3, hδ_lo]
  have hm_eq : (m : ℤ) = (A : ℤ) ^ 2 + δ := Int.toNat_of_nonneg (by omega)
  simp only [Finset.mem_filter, Nat.mem_divisors] at hd
  rcases hd with ⟨⟨hd_dvd, hm_ne0⟩, hd_gt1, hd_lt_q⟩
  set q : ℕ := m / d
  have hmul_N : d * q = m := Nat.mul_div_cancel' hd_dvd
  have hd_leA : d ≤ A := by
    by_contra hgt
    have hd_ge : A + 1 ≤ d := by omega
    have hq_ge : A + 2 ≤ q := by omega
    have hm_ge : (A + 1) * (A + 2) ≤ m := by
      rw [← hmul_N]
      exact Nat.mul_le_mul hd_ge hq_ge
    have hm_ge_Z : ((A : ℤ) + 1) * ((A : ℤ) + 2) ≤ (m : ℤ) := by exact_mod_cast hm_ge
    linarith only [hm_eq, hm_ge_Z, hδ_hi]
  set dZ : ℤ := (d : ℤ)
  set AZ : ℤ := (A : ℤ)
  have hdZ_ge2 : 2 ≤ dZ := by dsimp [dZ]; exact_mod_cast hd_gt1
  have hdZ_pos : 0 < dZ := by omega
  have hdZ_leAZ : dZ ≤ AZ := by dsimp [dZ, AZ]; exact_mod_cast hd_leA
  have hqZ_gt : dZ < (q : ℤ) := by dsimp [dZ]; exact_mod_cast hd_lt_q
  set rem : ℤ := AZ % dZ
  set q0 : ℤ := AZ / dZ
  have hdiv_mod : AZ = q0 * dZ + rem := by
    have h := Int.mul_ediv_add_emod AZ dZ
    dsimp [q0, rem]
    linarith only [h]
  have hrem_nn : 0 ≤ rem := Int.emod_nonneg AZ (ne_of_gt hdZ_pos)
  have hrem_lt : rem < dZ := Int.emod_lt_of_pos AZ hdZ_pos
  set kZ : ℤ := if 2 * rem ≤ dZ then q0 else q0 + 1
  set u : ℤ := if 2 * rem ≤ dZ then rem else rem - dZ
  have hA_eq : AZ = kZ * dZ + u := by
    dsimp [kZ, u]
    split_ifs <;> linarith only [hdiv_mod]
  have hu_lo : -dZ < 2 * u := by
    dsimp [u]
    split_ifs <;> omega
  have hu_hi : 2 * u ≤ dZ := by
    dsimp [u]
    split_ifs <;> omega
  have hu_abs : 2 * |u| ≤ dZ := by
    have h2u : |2 * u| ≤ dZ := abs_le.mpr ⟨by linarith only [hu_lo], hu_hi⟩
    rw [abs_mul, abs_of_pos (by decide : (0 : ℤ) < 2)] at h2u
    exact h2u
  have hkZ1 : 1 ≤ kZ := by
    have h2kd_eq : 2 * kZ * dZ = 2 * AZ - 2 * u := by linarith only [hA_eq]
    have hAZ3 : (3 : ℤ) ≤ AZ := by dsimp [AZ]; exact_mod_cast hA
    have hkd_pos : 0 < 2 * kZ * dZ := by linarith only [h2kd_eq, hu_hi, hdZ_leAZ, hAZ3]
    by_contra hk_le
    have hle0 : kZ ≤ 0 := by omega
    have hmul : 2 * kZ * dZ ≤ 0 := by nlinarith only [hle0, hdZ_pos]
    linarith only [hkd_pos, hmul]
  have h2kZ_leA : 2 * kZ ≤ AZ := by
    rcases eq_or_lt_of_le (by omega : 2 ≤ d) with hd2 | hd3
    · have hdZ2 : dZ = 2 := by dsimp [dZ]; exact_mod_cast hd2.symm
      have hkZ_eq : kZ = q0 := by
        dsimp [kZ]
        split_ifs
        · rfl
        · omega
      have hdiv2 : AZ = q0 * 2 + rem := by rw [← hdZ2]; exact hdiv_mod
      linarith only [hkZ_eq, hdiv2, hrem_nn]
    · have hdZ3 : 3 ≤ dZ := by dsimp [dZ]; exact_mod_cast hd3
      have hneg2u : -2 * u ≤ dZ - 1 := by omega
      have h2kd : 2 * kZ * dZ ≤ 3 * AZ - 1 := by
        have h2kd_eq : 2 * kZ * dZ = 2 * AZ - 2 * u := by linarith only [hA_eq]
        linarith only [h2kd_eq, hneg2u, hdZ_leAZ]
      have h6k : 6 * kZ ≤ 2 * kZ * dZ := by nlinarith only [hkZ1, hdZ3]
      omega
  set k : ℕ := kZ.toNat
  have hk_eq : (k : ℤ) = kZ := Int.toNat_of_nonneg (by omega)
  have hk1 : 1 ≤ k := by omega
  have hk_le : k ≤ A / 2 := by
    have h2kN : 2 * k ≤ A := by
      have : 2 * (k : ℤ) ≤ AZ := by rw [← hk_eq] at h2kZ_leA; exact h2kZ_leA
      dsimp [AZ] at this
      omega
    omega
  have hA_eq' : AZ = (k : ℤ) * dZ + u := by rw [hk_eq]; exact hA_eq
  have hm_dq_Z : AZ ^ 2 + δ = dZ * (q : ℤ) := by
    have hcast : ((d * q : ℕ) : ℤ) = (m : ℤ) := by exact_mod_cast hmul_N
    push_cast at hcast
    rw [hm_eq] at hcast
    dsimp [dZ, AZ]
    linarith only [hcast]
  have hdvd_ud : dZ ∣ u ^ 2 + δ := by
    refine ⟨(q : ℤ) - ((k : ℤ) ^ 2 * dZ + 2 * (k : ℤ) * u), ?_⟩
    have hsq : AZ ^ 2 = ((k : ℤ) * dZ + u) ^ 2 := by rw [hA_eq']
    linarith only [hm_dq_Z, hsq]
  set c : ℤ := (u ^ 2 + δ) / dZ
  have hc_mul : dZ * c = u ^ 2 + δ := Int.mul_ediv_cancel' hdvd_ud
  have hc_lo_k : -(2 * (k : ℤ) - 1) ≤ c := by
    have hprod : dZ * (c + 2 * (k : ℤ)) = (u - 1) ^ 2 + (δ + 2 * AZ - 1) := by
      have hkd : (k : ℤ) * dZ = AZ - u := by linarith only [hA_eq']
      calc
        dZ * (c + 2 * (k : ℤ)) = dZ * c + 2 * ((k : ℤ) * dZ) := by ring
        _ = (u ^ 2 + δ) + 2 * (AZ - u) := by rw [hc_mul, hkd]
        _ = (u - 1) ^ 2 + (δ + 2 * AZ - 1) := by ring
    have hsq_nn : 0 ≤ (u - 1) ^ 2 := sq_nonneg (u - 1)
    have hpos : 1 ≤ dZ * (c + 2 * (k : ℤ)) := by
      dsimp [AZ] at hprod
      linarith only [hprod, hsq_nn, hδ_lo]
    by_contra hlt
    have hle0 : c + 2 * (k : ℤ) ≤ 0 := by omega
    have hmul : dZ * (c + 2 * (k : ℤ)) ≤ 0 := by nlinarith only [hdZ_pos, hle0]
    linarith only [hpos, hmul]
  have hc_lo : -AZ ≤ c := by
    have : 2 * (k : ℤ) ≤ AZ := by rw [hk_eq]; exact h2kZ_leA
    linarith only [hc_lo_k, this]
  have hc_hi : c ≤ AZ := by
    have hu2 : 4 * u ^ 2 ≤ dZ ^ 2 := by
      have h1 : (2 * |u|) ^ 2 ≤ dZ ^ 2 := pow_le_pow_left₀ (by positivity) hu_abs 2
      rw [mul_pow, sq_abs] at h1
      linarith only [h1]
    have h4dc_le : 4 * dZ * c ≤ dZ ^ 2 + 8 * AZ := by
      dsimp [AZ] at hδ_hi ⊢
      linarith only [hc_mul, hu2, hδ_hi]
    have hquad : 0 ≤ (dZ - 2) * (4 * AZ - dZ + 2) := by
      have h1 : 0 ≤ dZ - 2 := by linarith only [hdZ_ge2]
      have h2 : 0 ≤ 4 * AZ - dZ + 2 := by linarith only [hdZ_leAZ, hdZ_ge2]
      nlinarith only [h1, h2]
    have h4dc_lt : 4 * dZ * c < 4 * dZ * (AZ + 1) := by
      have hdiff : 4 * dZ * (AZ + 1) - (dZ ^ 2 + 8 * AZ) = (dZ - 2) * (4 * AZ - dZ + 2) + 4 := by
        ring
      linarith only [h4dc_le, hquad, hdiff]
    by_contra hlt
    have hge : AZ + 1 ≤ c := by omega
    have hmul : 4 * dZ * (AZ + 1) ≤ 4 * dZ * c := by nlinarith only [hdZ_pos, hge]
    linarith only [h4dc_lt, hmul]
  set w : ℤ := 2 * (k : ℤ) * u + c
  have hw_box : -2 * AZ ≤ w ∧ w ≤ 2 * AZ := by
    have hkZ1' : (1 : ℤ) ≤ (k : ℤ) := by exact_mod_cast hk1
    have h2k_le : 2 * (k : ℤ) ≤ AZ := by rw [hk_eq]; exact h2kZ_leA
    by_cases hu : 0 ≤ u
    · have hku_nn : 0 ≤ 2 * (k : ℤ) * u := by nlinarith only [hkZ1', hu]
      have hku_le : 2 * (k : ℤ) * u ≤ (k : ℤ) * dZ := by nlinarith only [hkZ1', hu_hi]
      have hkd_le : (k : ℤ) * dZ ≤ AZ := by linarith only [hA_eq', hu]
      constructor <;> dsimp [w] <;> linarith only [hc_lo, hc_hi, hku_nn, hku_le, hkd_le]
    · have hu_neg : u < 0 := lt_of_not_ge hu
      have hku_np : 2 * (k : ℤ) * u ≤ 0 := by nlinarith only [hkZ1', hu_neg]
      have hneg2u : -2 * u ≤ dZ - 1 := by omega
      have h2ku_lo : -(k : ℤ) * (dZ - 1) ≤ 2 * (k : ℤ) * u := by nlinarith only [hkZ1', hneg2u]
      have h2kd_eq : 2 * (k : ℤ) * dZ = 2 * AZ - 2 * u := by linarith only [hA_eq']
      have h2w_lo : -4 * AZ < 2 * w := by
        have hw2 : 2 * w = 4 * (k : ℤ) * u + 2 * c := by dsimp [w]; ring
        have hc2 : -(4 * (k : ℤ) - 2) ≤ 2 * c := by linarith only [hc_lo_k]
        have hku2 : -2 * (k : ℤ) * dZ + 2 * (k : ℤ) ≤ 4 * (k : ℤ) * u := by
          linarith only [h2ku_lo]
        linarith only [hw2, hc2, hku2, h2kd_eq, hneg2u, h2k_le, hdZ_leAZ]
      constructor <;> dsimp [w] <;> linarith only [hc_hi, hku_np, h2w_lo]
  set B : ℤ := 2 * AZ * (k : ℤ) + c
  have hBw_eq : B - w = 2 * (k : ℤ) ^ 2 * dZ := by
    dsimp [B, w]
    rw [hA_eq']
    ring
  have hq_exp : (q : ℤ) = (k : ℤ) ^ 2 * dZ + 2 * (k : ℤ) * u + c := by
    have hmul : dZ * (q : ℤ) = dZ * ((k : ℤ) ^ 2 * dZ + 2 * (k : ℤ) * u + c) := by
      have hsq : AZ ^ 2 = ((k : ℤ) * dZ + u) ^ 2 := by rw [hA_eq']
      have hδ_eq : δ = dZ * c - u ^ 2 := by linarith only [hc_mul]
      calc
        dZ * (q : ℤ) = AZ ^ 2 + δ := hm_dq_Z.symm
        _ = ((k : ℤ) * dZ + u) ^ 2 + (dZ * c - u ^ 2) := by rw [hsq, hδ_eq]
        _ = dZ * ((k : ℤ) ^ 2 * dZ + 2 * (k : ℤ) * u + c) := by ring
    exact mul_left_cancel₀ (ne_of_gt hdZ_pos) hmul
  have hBpw : B + w = 2 * (q : ℤ) := by
    dsimp [B, w]
    rw [hA_eq', hq_exp]
    ring
  have hsq : B ^ 2 - 4 * (k : ℤ) ^ 2 * (AZ ^ 2 + δ) = w ^ 2 := by
    have h1 : B ^ 2 - w ^ 2 = 4 * (k : ℤ) ^ 2 * (AZ ^ 2 + δ) := by
      calc
        B ^ 2 - w ^ 2 = (B - w) * (B + w) := by ring
        _ = (2 * (k : ℤ) ^ 2 * dZ) * (2 * (q : ℤ)) := by rw [hBw_eq, hBpw]
        _ = 4 * (k : ℤ) ^ 2 * (dZ * (q : ℤ)) := by ring
        _ = 4 * (k : ℤ) ^ 2 * (AZ ^ 2 + δ) := by rw [hm_dq_Z]
    linarith only [h1]
  have hkZ1' : (1 : ℤ) ≤ (k : ℤ) := by exact_mod_cast hk1
  have h2k2_pos : 0 < 2 * (k : ℤ) ^ 2 := by nlinarith only [hkZ1']
  have hBw_gt : 2 * (k : ℤ) ^ 2 < B - w := by
    rw [hBw_eq]
    nlinarith only [h2k2_pos, hdZ_ge2]
  have hBw_lt : B - w < (k : ℤ) ^ 2 * (B + w) := by
    rw [hBw_eq, hBpw]
    have : 2 * (k : ℤ) ^ 2 * dZ < 2 * (k : ℤ) ^ 2 * (q : ℤ) := by
      nlinarith only [h2k2_pos, hqZ_gt]
    linarith only [this]
  have hdvd_Bw : (2 * (k : ℤ) ^ 2) ∣ (B - w) := ⟨dZ, hBw_eq⟩
  have hmid_eq : 2 * (k : ℤ) * (w - c) = 2 * (k : ℤ) ^ 2 * (2 * u) := by
    dsimp [w]
    ring
  have hmid_lo : -(B - w) < 2 * (k : ℤ) * (w - c) := by
    rw [hBw_eq, hmid_eq]
    nlinarith only [h2k2_pos, hu_lo]
  have hmid_hi : 2 * (k : ℤ) * (w - c) ≤ B - w := by
    rw [hBw_eq, hmid_eq]
    nlinarith only [h2k2_pos, hu_hi]
  have hmem : (k, c, w) ∈ allIntTwoWingWitnessSet A δ := by
    rw [allIntTwoWingWitnessSet, Finset.mem_filter, Finset.mem_product,
      Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc, Finset.mem_Icc]
    refine ⟨⟨⟨hk1, hk_le⟩, ⟨⟨hc_lo, hc_hi⟩, ⟨by linarith only [hw_box.1], by linarith only [hw_box.2]⟩⟩⟩,
      hsq, hBw_gt, hBw_lt, hdvd_Bw, hmid_lo, hmid_hi⟩
  refine ⟨hmem, hBw_eq, ?_, ?_, hk1⟩
  · have : AZ - (k : ℤ) * dZ = u := by linarith only [hA_eq']
    rw [this]
    exact hu_lo
  · have : AZ - (k : ℤ) * dZ = u := by linarith only [hA_eq']
    rw [this]
    exact hu_hi

private lemma two_mul_card_D_lt_add_two_eq {A : ℕ} {δ : ℤ}
    (hA : 3 ≤ A) (hδ_lo : -(2 * (A : ℤ) - 2) ≤ δ) (hδ_hi : δ ≤ 2 * (A : ℤ)) (hδ_ne : δ ≠ 0) :
    let m := ((A : ℤ) ^ 2 + δ).toNat
    2 * (m.divisors.filter (fun d ↦ 1 < d ∧ d < m / d)).card + 2 = m.divisors.card := by
  dsimp only
  set m : ℕ := ((A : ℤ) ^ 2 + δ).toNat
  have hm_ge5_Z : 5 ≤ (A : ℤ) ^ 2 + δ := by
    have hAZ3 : (3 : ℤ) ≤ (A : ℤ) := by exact_mod_cast hA
    nlinarith only [hAZ3, hδ_lo]
  have hm_eq : (m : ℤ) = (A : ℤ) ^ 2 + δ := Int.toNat_of_nonneg (by omega)
  have hm_ge5 : 5 ≤ m := by omega
  have hm_ne0 : m ≠ 0 := by omega
  have h_no_sq : ∀ d : ℕ, d * d ≠ m := by
    intro d hdd
    have hdd_Z : (d : ℤ) * (d : ℤ) = (A : ℤ) ^ 2 + δ := by
      have : ((d * d : ℕ) : ℤ) = (m : ℤ) := by exact_mod_cast hdd
      push_cast at this
      linarith only [this, hm_eq]
    rcases lt_trichotomy d A with hlt | heq | hgt
    · have hle : (d : ℤ) ≤ (A : ℤ) - 1 := by omega
      have hd_nn : (0 : ℤ) ≤ (d : ℤ) := Nat.cast_nonneg d
      have hsq_le : (d : ℤ) * (d : ℤ) ≤ ((A : ℤ) - 1) ^ 2 := by nlinarith only [hle, hd_nn]
      linarith only [hdd_Z, hsq_le, hδ_lo]
    · have hsq_eq : (d : ℤ) * (d : ℤ) = (A : ℤ) ^ 2 := by rw [heq]; ring
      apply hδ_ne
      linarith only [hdd_Z, hsq_eq]
    · have hge : (A : ℤ) + 1 ≤ (d : ℤ) := by omega
      have hsq_ge : ((A : ℤ) + 1) ^ 2 ≤ (d : ℤ) * (d : ℤ) := by
        have hAZ : (0 : ℤ) ≤ (A : ℤ) + 1 := by omega
        nlinarith only [hge, hAZ]
      linarith only [hdd_Z, hsq_ge, hδ_hi]
  set D_lt := m.divisors.filter (fun d ↦ 1 < d ∧ d < m / d)
  set S_lt := m.divisors.filter (fun d ↦ d < m / d)
  set S_gt := m.divisors.filter (fun d ↦ m / d < d)
  have hpart : S_lt.card + S_gt.card = m.divisors.card := by
    have hgt_eq : m.divisors.filter (fun d ↦ ¬ (d < m / d)) = S_gt := by
      ext d
      simp only [S_gt, Finset.mem_filter, Nat.mem_divisors]
      constructor
      · rintro ⟨⟨hd_dvd, hm0⟩, hnot⟩
        refine ⟨⟨hd_dvd, hm0⟩, ?_⟩
        have hmul : d * (m / d) = m := Nat.mul_div_cancel' hd_dvd
        have hne : d ≠ m / d := by
          intro heq
          apply h_no_sq d
          rw [← hmul, ← heq]
        omega
      · rintro ⟨⟨hd_dvd, hm0⟩, hlt⟩
        exact ⟨⟨hd_dvd, hm0⟩, by omega⟩
    rw [← hgt_eq]
    exact Finset.card_filter_add_card_filter_not (s := m.divisors) (fun d ↦ d < m / d)
  have hS_lt_ins : S_lt = insert 1 D_lt := by
    ext d
    simp only [S_lt, D_lt, Finset.mem_insert, Finset.mem_filter, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨hd_dvd, hm0⟩, hlt⟩
      have hd_pos : 1 ≤ d := by
        by_contra h0
        have hd0 : d = 0 := by omega
        subst hd0
        exact hm_ne0 (zero_dvd_iff.mp hd_dvd)
      rcases eq_or_lt_of_le hd_pos with rfl | hgt1
      · exact Or.inl rfl
      · exact Or.inr ⟨⟨hd_dvd, hm0⟩, hgt1, hlt⟩
    · rintro (rfl | ⟨⟨hd_dvd, hm0⟩, _, hlt⟩)
      · exact ⟨⟨one_dvd m, hm_ne0⟩, by omega⟩
      · exact ⟨⟨hd_dvd, hm0⟩, hlt⟩
  have h1_notMem : 1 ∉ D_lt := by simp [D_lt]
  have hS_lt_card : S_lt.card = D_lt.card + 1 := by
    rw [hS_lt_ins, Finset.card_insert_of_notMem h1_notMem]
  have hS_eq : S_lt.card = S_gt.card := by
    refine Finset.card_nbij' (fun d ↦ m / d) (fun d ↦ m / d) ?_ ?_ ?_ ?_
    · intro d hd
      simp only [S_lt, Finset.mem_coe, Finset.mem_filter, Nat.mem_divisors] at hd
      rcases hd with ⟨⟨hd_dvd, _⟩, hlt⟩
      simp only [S_gt, Finset.mem_coe, Finset.mem_filter, Nat.mem_divisors]
      have hd_dvd' : d ∣ m := hd_dvd
      obtain ⟨q, hq⟩ := hd_dvd
      have hd0 : d ≠ 0 := by rintro rfl; simp at hq; exact hm_ne0 hq
      have hq_eq : m / d = q := by rw [hq, Nat.mul_div_cancel_left q (Nat.pos_of_ne_zero hd0)]
      have hq0 : q ≠ 0 := by rintro rfl; simp at hq; exact hm_ne0 hq
      have hmq_eq : m / q = d := by rw [hq, Nat.mul_div_cancel d (Nat.pos_of_ne_zero hq0)]
      refine ⟨⟨Nat.div_dvd_of_dvd hd_dvd', hm_ne0⟩, ?_⟩
      rw [hq_eq, hmq_eq]
      rw [hq_eq] at hlt
      exact hlt
    · intro d hd
      simp only [S_gt, Finset.mem_coe, Finset.mem_filter, Nat.mem_divisors] at hd
      rcases hd with ⟨⟨hd_dvd, _⟩, hlt⟩
      simp only [S_lt, Finset.mem_coe, Finset.mem_filter, Nat.mem_divisors]
      have hd_dvd' : d ∣ m := hd_dvd
      obtain ⟨q, hq⟩ := hd_dvd
      have hd0 : d ≠ 0 := by rintro rfl; simp at hq; exact hm_ne0 hq
      have hq_eq : m / d = q := by rw [hq, Nat.mul_div_cancel_left q (Nat.pos_of_ne_zero hd0)]
      have hq0 : q ≠ 0 := by rintro rfl; simp at hq; exact hm_ne0 hq
      have hmq_eq : m / q = d := by rw [hq, Nat.mul_div_cancel d (Nat.pos_of_ne_zero hq0)]
      refine ⟨⟨Nat.div_dvd_of_dvd hd_dvd', hm_ne0⟩, ?_⟩
      rw [hq_eq, hmq_eq]
      rw [hq_eq] at hlt
      exact hlt
    · intro d hd
      simp only [S_lt, Finset.mem_coe, Finset.mem_filter, Nat.mem_divisors] at hd
      dsimp only
      obtain ⟨q, hq⟩ := hd.1.1
      have hd0 : d ≠ 0 := by rintro rfl; simp at hq; exact hm_ne0 hq
      have hq0 : q ≠ 0 := by rintro rfl; simp at hq; exact hm_ne0 hq
      rw [hq, Nat.mul_div_cancel_left q (Nat.pos_of_ne_zero hd0),
        Nat.mul_div_cancel d (Nat.pos_of_ne_zero hq0)]
    · intro d hd
      simp only [S_gt, Finset.mem_coe, Finset.mem_filter, Nat.mem_divisors] at hd
      dsimp only
      obtain ⟨q, hq⟩ := hd.1.1
      have hd0 : d ≠ 0 := by rintro rfl; simp at hq; exact hm_ne0 hq
      have hq0 : q ≠ 0 := by rintro rfl; simp at hq; exact hm_ne0 hq
      rw [hq, Nat.mul_div_cancel_left q (Nat.pos_of_ne_zero hd0),
        Nat.mul_div_cancel d (Nat.pos_of_ne_zero hq0)]
  omega

/-- **T114.2 (Unfiltered All-Integer Two-Wing `2 * |W_all(A, δ)| + 2 = τ(A^2 + δ)` Bijection)**:
For every `3 ≤ A` and every nonzero `δ ∈ [-(2A - 2), 2A]` (with zero coprimality restriction!),
`2 * (allIntTwoWingWitnessSet A δ).card + 2 = (((A : ℤ)^2 + δ).toNat).divisors.card`. -/
theorem two_mul_card_allIntTwoWingWitnessSet_add_two_eq {A : ℕ} {δ : ℤ}
    (hA : 3 ≤ A) (hδ_lo : -(2 * (A : ℤ) - 2) ≤ δ) (hδ_hi : δ ≤ 2 * (A : ℤ)) (hδ_ne : δ ≠ 0) :
    2 * (allIntTwoWingWitnessSet A δ).card + 2 =
      (((A : ℤ) ^ 2 + δ).toNat).divisors.card := by
  set m : ℕ := ((A : ℤ) ^ 2 + δ).toNat
  have hm_ge5_Z : 5 ≤ (A : ℤ) ^ 2 + δ := by
    have hAZ3 : (3 : ℤ) ≤ (A : ℤ) := by exact_mod_cast hA
    nlinarith only [hAZ3, hδ_lo]
  have hm_eq : (m : ℤ) = (A : ℤ) ^ 2 + δ := Int.toNat_of_nonneg (by omega)
  have hm_ne0 : m ≠ 0 := by omega
  set D_lt := m.divisors.filter (fun d ↦ 1 < d ∧ d < m / d)
  have hcard_bij : (allIntTwoWingWitnessSet A δ).card = D_lt.card := by
    refine Finset.card_nbij' (allIntFwd A) (allIntBwd A δ) ?_ ?_ ?_ ?_
    · intro p hp
      rcases p with ⟨k, c, w⟩
      obtain ⟨hd1, _, ⟨q, hmul_q, hd_lt_q⟩, _⟩ := allIntFwd_spec hA hδ_lo hp
      have hmul_q' : allIntFwd A (k, c, w) * q = m := hmul_q
      have hd_dvd : allIntFwd A (k, c, w) ∣ m := ⟨q, hmul_q'.symm⟩
      have hq_eq : m / allIntFwd A (k, c, w) = q := by
        rw [← hmul_q', Nat.mul_div_cancel_left q (by omega)]
      simp only [D_lt, Finset.mem_coe, Finset.mem_filter, Nat.mem_divisors]
      exact ⟨⟨hd_dvd, hm_ne0⟩, hd1, by rw [hq_eq]; exact hd_lt_q⟩
    · intro d hd
      exact (allIntBwd_spec hA hδ_lo hδ_hi hδ_ne hd).1
    · intro p hp
      rcases p with ⟨k, c, w⟩
      obtain ⟨hd1, _, _, hBw, hk_lo, hk_hi, hk1, _⟩ := allIntFwd_spec hA hδ_lo hp
      set d := allIntFwd A (k, c, w)
      have hd_mem : d ∈ D_lt := by
        obtain ⟨hd1', _, ⟨q, hmul_q, hd_lt_q⟩, _⟩ := allIntFwd_spec hA hδ_lo hp
        have hmul_q' : d * q = m := hmul_q
        have hd_dvd : d ∣ m := ⟨q, hmul_q'.symm⟩
        have hq_eq : m / d = q := by rw [← hmul_q', Nat.mul_div_cancel_left q (by omega)]
        simp only [D_lt, Finset.mem_filter, Nat.mem_divisors]
        exact ⟨⟨hd_dvd, hm_ne0⟩, hd1', by rw [hq_eq]; exact hd_lt_q⟩
      obtain ⟨hp', hBw', hk'_lo, hk'_hi, hk'1⟩ := allIntBwd_spec hA hδ_lo hδ_hi hδ_ne hd_mem
      set p' := allIntBwd A δ d
      have hk_eq : p'.1 = k := by
        have hdZ_pos : (0 : ℤ) < (d : ℤ) := by exact_mod_cast (by omega : 0 < d)
        have hdiff_lo : -(2 * (d : ℤ)) < 2 * ((p'.1 : ℤ) - (k : ℤ)) * (d : ℤ) := by linarith only [hk_lo, hk'_hi]
        have hdiff_hi : 2 * ((p'.1 : ℤ) - (k : ℤ)) * (d : ℤ) < 2 * (d : ℤ) := by linarith only [hk'_lo, hk_hi]
        by_contra hne
        have hneZ : (p'.1 : ℤ) ≠ (k : ℤ) := by exact_mod_cast hne
        rcases lt_or_gt_of_ne hneZ with hlt | hgt
        · have : (p'.1 : ℤ) - (k : ℤ) ≤ -1 := by omega
          nlinarith only [hdZ_pos, hdiff_lo, this]
        · have : 1 ≤ (p'.1 : ℤ) - (k : ℤ) := by omega
          nlinarith only [hdZ_pos, hdiff_hi, this]
      have hsq : (2 * (A : ℤ) * (k : ℤ) + c) ^ 2 -
          4 * (k : ℤ) ^ 2 * ((A : ℤ) ^ 2 + δ) = w ^ 2 := by
        rw [Finset.mem_coe, allIntTwoWingWitnessSet, Finset.mem_filter] at hp
        exact hp.2.1
      have hsq' : (2 * (A : ℤ) * (p'.1 : ℤ) + p'.2.1) ^ 2 -
          4 * (p'.1 : ℤ) ^ 2 * ((A : ℤ) ^ 2 + δ) = p'.2.2 ^ 2 := by
        rw [allIntTwoWingWitnessSet, Finset.mem_filter] at hp'
        exact hp'.2.1
      set B : ℤ := 2 * (A : ℤ) * (k : ℤ) + c
      set B' : ℤ := 2 * (A : ℤ) * (p'.1 : ℤ) + p'.2.1
      have hB_diff_eq : B' - p'.2.2 = B - w := by
        dsimp [B, B']
        rw [hBw', hk_eq, hBw]
      have hBw_pos : 0 < B - w := by
        have hkZ1 : (1 : ℤ) ≤ (k : ℤ) := by exact_mod_cast hk1
        have hdZ1 : (1 : ℤ) < (d : ℤ) := by exact_mod_cast hd1
        dsimp [B]
        rw [hBw]
        nlinarith only [hkZ1, hdZ1]
      have hmul_eq : (B - w) * (B' + p'.2.2 - (B + w)) = 0 := by
        calc
          (B - w) * (B' + p'.2.2 - (B + w))
            = (B' - p'.2.2) * (B' + p'.2.2) - (B - w) * (B + w) := by rw [hB_diff_eq]; ring
          _ = (B' ^ 2 - p'.2.2 ^ 2) - (B ^ 2 - w ^ 2) := by ring
          _ = (4 * (p'.1 : ℤ) ^ 2 * ((A : ℤ) ^ 2 + δ)) -
              (4 * (k : ℤ) ^ 2 * ((A : ℤ) ^ 2 + δ)) := by
            dsimp [B', B]
            rw [← hsq', ← hsq]
            ring
          _ = 0 := by rw [hk_eq]; ring
      have hB_sum_eq : B' + p'.2.2 = B + w := by nlinarith only [hBw_pos, hmul_eq]
      have hw_eq : p'.2.2 = w := by linarith only [hB_diff_eq, hB_sum_eq]
      have hc_eq : p'.2.1 = c := by
        have hB_eq : B' = B := by linarith only [hB_diff_eq, hB_sum_eq]
        dsimp [B', B] at hB_eq
        rw [hk_eq] at hB_eq
        omega
      exact Prod.ext hk_eq (Prod.ext hc_eq hw_eq)
    · intro d hd
      obtain ⟨_, hBw', _, _, hk'1⟩ := allIntBwd_spec hA hδ_lo hδ_hi hδ_ne hd
      dsimp [allIntFwd]
      rw [hBw']
      have h2k2_ne : (2 * ((allIntBwd A δ d).1 : ℤ) ^ 2) ≠ 0 := by
        have : (1 : ℤ) ≤ ((allIntBwd A δ d).1 : ℤ) := by exact_mod_cast hk'1
        positivity
      rw [Int.mul_ediv_cancel_left (d : ℤ) h2k2_ne, Int.toNat_natCast]
  rw [hcard_bij]
  exact two_mul_card_D_lt_add_two_eq hA hδ_lo hδ_hi hδ_ne

/-- **T114.3 (Global Two-Wing `(k, w) ↦ (δ, c)` Strict Injectivity)**:
Across any window `δ ∈ Finset.Ioc Δ₀ (Δ₀ + 2 * A)` with `-(2 * A - 1) ≤ Δ₀` (which covers all of
`counterexampleInterval n`), each `(k, w)` pair witnesses at most one shift `δ` and at most one `c`. -/
theorem allIntTwoWingWitness_kw_injective {A k : ℕ} {Δ₀ δ₁ δ₂ c₁ c₂ w : ℤ}
    (hA : 3 ≤ A) (hΔ₀ : -(2 * (A : ℤ) - 1) ≤ Δ₀)
    (hδ₁ : δ₁ ∈ Finset.Ioc Δ₀ (Δ₀ + 2 * (A : ℤ)))
    (hδ₂ : δ₂ ∈ Finset.Ioc Δ₀ (Δ₀ + 2 * (A : ℤ)))
    (hp₁ : (k, c₁, w) ∈ allIntTwoWingWitnessSet A δ₁)
    (hp₂ : (k, c₂, w) ∈ allIntTwoWingWitnessSet A δ₂) :
    δ₁ = δ₂ ∧ c₁ = c₂ := by
  rw [Finset.mem_Ioc] at hδ₁ hδ₂
  have hδ₁_lo : -(2 * (A : ℤ) - 2) ≤ δ₁ := by omega
  have hδ₂_lo : -(2 * (A : ℤ) - 2) ≤ δ₂ := by omega
  obtain ⟨hc₁_lo, hdvd₁, _⟩ := allIntTwoWingWitness_bounds_and_dvd hA hδ₁_lo hp₁
  obtain ⟨hc₂_lo, hdvd₂, _⟩ := allIntTwoWingWitness_bounds_and_dvd hA hδ₂_lo hp₂
  rw [allIntTwoWingWitnessSet, Finset.mem_filter, Finset.mem_product,
    Finset.mem_product, Finset.mem_Icc] at hp₁ hp₂
  have hk1 : 1 ≤ k := hp₁.1.1.1
  have hkZ1 : (1 : ℤ) ≤ (k : ℤ) := by exact_mod_cast hk1
  have hAZ3 : (3 : ℤ) ≤ (A : ℤ) := by exact_mod_cast hA
  have hsq₁ : (2 * (A : ℤ) * (k : ℤ) + c₁) ^ 2 -
      4 * (k : ℤ) ^ 2 * ((A : ℤ) ^ 2 + δ₁) = w ^ 2 := hp₁.2.1
  have hsq₂ : (2 * (A : ℤ) * (k : ℤ) + c₂) ^ 2 -
      4 * (k : ℤ) ^ 2 * ((A : ℤ) ^ 2 + δ₂) = w ^ 2 := hp₂.2.1
  have hdvd_diff : (2 * (k : ℤ)) ∣ (c₂ - c₁) := by
    have hsub : c₂ - c₁ = (c₂ - w) - (c₁ - w) := by ring
    rw [hsub]
    exact dvd_sub hdvd₂ hdvd₁
  have hnot_lt : ∀ {δa δb ca cb : ℤ},
      δb - δa ≤ 2 * (A : ℤ) - 1 →
      -(2 * (k : ℤ) - 1) ≤ ca →
      (2 * (k : ℤ)) ∣ (cb - ca) →
      (2 * (A : ℤ) * (k : ℤ) + ca) ^ 2 - 4 * (k : ℤ) ^ 2 * ((A : ℤ) ^ 2 + δa) = w ^ 2 →
      (2 * (A : ℤ) * (k : ℤ) + cb) ^ 2 - 4 * (k : ℤ) ^ 2 * ((A : ℤ) ^ 2 + δb) = w ^ 2 →
      ¬ (ca < cb) := by
    intro δa δb ca cb hδ_diff hca_lo hdvd_ba hsqa hsqb hlt
    obtain ⟨t, ht⟩ := hdvd_ba
    have h2k_pos : 0 < 2 * (k : ℤ) := by omega
    have ht_pos : 1 ≤ t := by nlinarith only [h2k_pos, ht, hlt]
    have hcb_eq : cb = ca + 2 * (k : ℤ) * t := by linarith only [ht]
    have hdiff_eq : 4 * (k : ℤ) ^ 2 * (δb - δa) =
        4 * (k : ℤ) * t * (2 * (A : ℤ) * (k : ℤ) + ca + (k : ℤ) * t) := by
      have h1 : (2 * (A : ℤ) * (k : ℤ) + cb) ^ 2 - (2 * (A : ℤ) * (k : ℤ) + ca) ^ 2 =
          4 * (k : ℤ) ^ 2 * (δb - δa) := by linarith only [hsqa, hsqb]
      rw [hcb_eq] at h1
      linarith only [h1]
    have hdiv_4k : (k : ℤ) * (δb - δa) = t * (2 * (A : ℤ) * (k : ℤ) + ca + (k : ℤ) * t) := by
      have h4 : 4 * (k : ℤ) * ((k : ℤ) * (δb - δa) -
          t * (2 * (A : ℤ) * (k : ℤ) + ca + (k : ℤ) * t)) = 0 := by linarith only [hdiff_eq]
      have h4k_pos : 0 < 4 * (k : ℤ) := by omega
      nlinarith only [h4, h4k_pos]
    have hkt_ge : (k : ℤ) ≤ (k : ℤ) * t := by nlinarith only [hkZ1, ht_pos]
    have hlin_ge : (2 * (A : ℤ) - 1) * (k : ℤ) + 1 ≤
        2 * (A : ℤ) * (k : ℤ) + ca + (k : ℤ) * t := by
      linarith only [hca_lo, hkt_ge]
    have hlin_pos : 0 < (2 * (A : ℤ) - 1) * (k : ℤ) + 1 := by nlinarith only [hAZ3, hkZ1]
    have hrhs_ge : (2 * (A : ℤ) - 1) * (k : ℤ) + 1 ≤
        t * (2 * (A : ℤ) * (k : ℤ) + ca + (k : ℤ) * t) := by
      nlinarith only [ht_pos, hlin_ge, hlin_pos]
    have hlhs_le : (k : ℤ) * (δb - δa) ≤ (2 * (A : ℤ) - 1) * (k : ℤ) := by
      nlinarith only [hkZ1, hδ_diff]
    linarith only [hdiv_4k, hrhs_ge, hlhs_le]
  have hc_eq : c₁ = c₂ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hnot_lt (by omega) hc₁_lo hdvd_diff hsq₁ hsq₂ hlt
    · have hdvd_diff' : (2 * (k : ℤ)) ∣ (c₁ - c₂) := by
        have hsub : c₁ - c₂ = -(c₂ - c₁) := by ring
        rw [hsub]
        exact dvd_neg.mpr hdvd_diff
      exact hnot_lt (by omega) hc₂_lo hdvd_diff' hsq₂ hsq₁ hgt
  have hδ_eq : δ₁ = δ₂ := by
    rw [hc_eq] at hsq₁
    have h4k2_pos : 0 < 4 * (k : ℤ) ^ 2 := by nlinarith only [hkZ1]
    have hzero : 4 * (k : ℤ) ^ 2 * (δ₂ - δ₁) = 0 := by linarith only [hsq₁, hsq₂]
    nlinarith only [h4k2_pos, hzero]
  exact ⟨hδ_eq, hc_eq⟩

/-- **T114.4 (Unfiltered Division-Free Primality Equivalence Across Both Wings)**:
For every `3 ≤ A` and nonzero `δ ∈ [-(2A - 2), 2A]`, `((A : ℤ)^2 + δ).toNat` is prime if and only if
`allIntTwoWingWitnessSet A δ = ∅`. -/
theorem prime_iff_allIntTwoWingWitnessSet_eq_empty {A : ℕ} {δ : ℤ}
    (hA : 3 ≤ A) (hδ_lo : -(2 * (A : ℤ) - 2) ≤ δ) (hδ_hi : δ ≤ 2 * (A : ℤ)) (hδ_ne : δ ≠ 0) :
    Nat.Prime (((A : ℤ) ^ 2 + δ).toNat) ↔ allIntTwoWingWitnessSet A δ = ∅ := by
  set m : ℕ := ((A : ℤ) ^ 2 + δ).toNat
  have hm_ge5_Z : 5 ≤ (A : ℤ) ^ 2 + δ := by
    have hAZ3 : (3 : ℤ) ≤ (A : ℤ) := by exact_mod_cast hA
    nlinarith only [hAZ3, hδ_lo]
  have hm_ge5 : 5 ≤ m := by omega
  have hm_prime_iff : Nat.Prime m ↔ m.divisors.card = 2 := by
    constructor
    · intro hm_pr
      rw [hm_pr.divisors, Finset.card_pair (by omega : 1 ≠ m)]
    · intro hcard
      by_contra hm_not
      set q : ℕ := m.minFac
      have hq_pr : Nat.Prime q := Nat.minFac_prime (by omega)
      have hq_dvd : q ∣ m := Nat.minFac_dvd m
      have hq_gt1 : 1 < q := hq_pr.one_lt
      have hq_lt_m : q < m := by
        have hq_le : q ≤ m := Nat.minFac_le (by omega)
        have hq_ne : q ≠ m := fun heq ↦ hm_not (heq ▸ hq_pr)
        omega
      have hsub : ({1, q, m} : Finset ℕ) ⊆ m.divisors := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        simp only [Nat.mem_divisors]
        rcases hx with rfl | rfl | rfl
        · exact ⟨one_dvd m, by omega⟩
        · exact ⟨hq_dvd, by omega⟩
        · exact ⟨dvd_rfl, by omega⟩
      have h3_le : 3 ≤ m.divisors.card := by
        have hcard3 : ({1, q, m} : Finset ℕ).card = 3 := by
          rw [Finset.card_insert_of_notMem, Finset.card_pair (by omega : q ≠ m)]
          simp only [Finset.mem_insert, Finset.mem_singleton]
          omega
        rw [← hcard3]
        exact Finset.card_le_card hsub
      omega
  have htw := two_mul_card_allIntTwoWingWitnessSet_add_two_eq hA hδ_lo hδ_hi hδ_ne
  rw [hm_prime_iff, ← htw, ← Finset.card_eq_zero]
  constructor <;> intro h <;> omega

/-- **T114.5 (Endgame Gateway `3T''` — Unfiltered All-Integer Single-Base Two-Wing `AndricaAt` Equivalence)**:
For every `n : ℕ` with `5 ≤ nthPrime n` (dropping `67 ≤ p_n` and `Wheel-210` completely!), setting
`A := Nat.sqrt (nthPrime n) + 1`, `AndricaAt n` holds iff there exists a nonzero shift `δ` in `counterexampleInterval n`
around `A^2` with `allIntTwoWingWitnessSet A δ = ∅`. -/
theorem andricaAt_iff_exists_twoWing_witnessSet_empty {n : ℕ} (hp : 5 ≤ nthPrime n) :
    let A := Nat.sqrt (nthPrime n) + 1
    AndricaAt n ↔
      ∃ δ ∈ (Finset.Icc ((nthPrime n : ℤ) + 1 - (A : ℤ) ^ 2)
          ((counterexampleUpper n : ℤ) - (A : ℤ) ^ 2)).erase 0,
        allIntTwoWingWitnessSet A δ = ∅ := by
  dsimp only
  set p := nthPrime n
  set U := counterexampleUpper n
  set s := Nat.sqrt p
  set A := s + 1
  have hs2 : 2 ≤ s := Nat.le_sqrt.mpr (by omega)
  have hA3 : 3 ≤ A := by omega
  have hp_pr : Nat.Prime p := nthPrime_prime n
  have hs_sq_le : s ^ 2 ≤ p := Nat.sqrt_le' p
  have hp_ne_sq : p ≠ s ^ 2 := by
    intro heq
    have hnot : ¬ Nat.Prime (s * s) := Nat.not_prime_mul (by omega) (by omega)
    rw [← sq, ← heq] at hnot
    exact hnot hp_pr
  have hs_sq1_le : s ^ 2 + 1 ≤ p := by omega
  obtain ⟨hA2_mem, hp1_lt_A2, hA21_le_U⟩ := succ_sqrt_sq_mem_and_both_halves_nonempty hp
  have hU_le : U ≤ p + 2 * s + 2 := by
    rcases oppermann_span_and_upper_dichotomy hp with ⟨_, _, hU⟩ | ⟨_, _, hU, _⟩
    · have hU' : U = p + 2 * s + 1 := hU
      omega
    · have hU' : U = p + 2 * s + 2 := hU
      omega
  have hU_le_A2 : U ≤ A ^ 2 + 2 * A := by
    have h1 : A ^ 2 = s ^ 2 + 2 * s + 1 := by dsimp [A]; ring
    nlinarith only [hp1_lt_A2, hU_le, h1]
  have hp1_lo_Z : -(2 * (A : ℤ) - 2) ≤ (p : ℤ) + 1 - (A : ℤ) ^ 2 := by
    have h1 : ((s ^ 2 + 1 : ℕ) : ℤ) ≤ (p : ℤ) := by exact_mod_cast hs_sq1_le
    have hA_eq : (A : ℤ) = (s : ℤ) + 1 := by omega
    push_cast at h1
    nlinarith only [h1, hA_eq]
  have hU_hi_Z : (U : ℤ) - (A : ℤ) ^ 2 ≤ 2 * (A : ℤ) := by
    have h1 : (U : ℤ) ≤ (A : ℤ) ^ 2 + 2 * (A : ℤ) := by exact_mod_cast hU_le_A2
    linarith only [h1]
  have hA2_not_prime : ¬ Nat.Prime (A ^ 2) := by
    rw [sq]
    exact Nat.not_prime_mul (by omega) (by omega)
  constructor
  · intro hA_at
    obtain ⟨m, hm_prime, hp_lt_m, hm_lt_sq⟩ := (andricaAt_iff_exists_prime_lt_sq n).mp hA_at
    have hm_le_U : m ≤ U := Nat.le_floor hm_lt_sq.le
    have hm_ne_A2 : m ≠ A ^ 2 := fun heq ↦ hA2_not_prime (heq ▸ hm_prime)
    set δ : ℤ := (m : ℤ) - (A : ℤ) ^ 2
    have hδ_ne : δ ≠ 0 := by
      intro h0
      apply hm_ne_A2
      have hZ : (m : ℤ) = (A : ℤ) ^ 2 := by linarith only [h0]
      exact Nat.cast_injective hZ
    have hδ_mem : δ ∈ (Finset.Icc ((p : ℤ) + 1 - (A : ℤ) ^ 2)
        ((U : ℤ) - (A : ℤ) ^ 2)).erase 0 := by
      rw [Finset.mem_erase, Finset.mem_Icc]
      refine ⟨hδ_ne, ?_, ?_⟩
      · have : (p : ℤ) + 1 ≤ (m : ℤ) := by exact_mod_cast (by omega : p + 1 ≤ m)
        linarith only [this]
      · have : (m : ℤ) ≤ (U : ℤ) := by exact_mod_cast hm_le_U
        linarith only [this]
    have hδ_lo : -(2 * (A : ℤ) - 2) ≤ δ := by
      rw [Finset.mem_erase, Finset.mem_Icc] at hδ_mem
      linarith only [hp1_lo_Z, hδ_mem.2.1]
    have hδ_hi : δ ≤ 2 * (A : ℤ) := by
      rw [Finset.mem_erase, Finset.mem_Icc] at hδ_mem
      linarith only [hU_hi_Z, hδ_mem.2.2]
    have hm_toNat : ((A : ℤ) ^ 2 + δ).toNat = m := by
      have : (A : ℤ) ^ 2 + δ = (m : ℤ) := by dsimp [δ]; ring
      rw [this, Int.toNat_natCast]
    refine ⟨δ, hδ_mem, ?_⟩
    rw [← prime_iff_allIntTwoWingWitnessSet_eq_empty hA3 hδ_lo hδ_hi hδ_ne, hm_toNat]
    exact hm_prime
  · rintro ⟨δ, hδ_mem, hempty⟩
    rw [Finset.mem_erase, Finset.mem_Icc] at hδ_mem
    rcases hδ_mem with ⟨hδ_ne, hδ_lo_I, hδ_hi_I⟩
    have hδ_lo : -(2 * (A : ℤ) - 2) ≤ δ := le_trans hp1_lo_Z hδ_lo_I
    have hδ_hi : δ ≤ 2 * (A : ℤ) := le_trans hδ_hi_I hU_hi_Z
    set m : ℕ := ((A : ℤ) ^ 2 + δ).toNat
    have hm_prime : Nat.Prime m :=
      (prime_iff_allIntTwoWingWitnessSet_eq_empty hA3 hδ_lo hδ_hi hδ_ne).mpr hempty
    have hm_pos_Z : (0 : ℤ) ≤ (A : ℤ) ^ 2 + δ := by
      have : (p : ℤ) + 1 ≤ (A : ℤ) ^ 2 + δ := by linarith only [hδ_lo_I]
      have hp0 : (0 : ℤ) ≤ (p : ℤ) := Nat.cast_nonneg p
      linarith only [this, hp0]
    have hm_eq : (m : ℤ) = (A : ℤ) ^ 2 + δ := Int.toNat_of_nonneg hm_pos_Z
    have hm_mem : m ∈ counterexampleInterval n := by
      rw [counterexampleInterval, Finset.mem_Ioc]
      have hp_lt_Z : (p : ℤ) < (m : ℤ) := by linarith only [hm_eq, hδ_lo_I]
      have hm_le_Z : (m : ℤ) ≤ (U : ℤ) := by linarith only [hm_eq, hδ_hi_I]
      exact ⟨Nat.cast_lt.mp hp_lt_Z, Nat.cast_le.mp hm_le_Z⟩
    by_contra hnot
    exact not_prime_of_mem_counterexampleInterval hnot hm_mem hm_prime

end Andrica
