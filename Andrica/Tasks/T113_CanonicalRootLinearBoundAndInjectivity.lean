import Andrica.ZoneKInjectivityAndCanonicalBijection

/-!
# Task `T113` — Uniform `O(A)` Canonical Discriminant Root Bound, Mod-`2k` Congruence & Global `(k, w)` Injectivity

Isolated Neon proof task (`Andrica/Tasks/T113_CanonicalRootLinearBoundAndInjectivity.lean`).
Read `Andrica/ZoneKInjectivityAndCanonicalBijection.lean` (`T109`: `discriminant_zone_k_mod_injective`,
`canonicalDiscriminantWitnessSet`) first!

Verified with **`0` violations across `1,041` canonical witnesses (`8 ≤ A ≤ 94`, `1 ≤ r ≤ 2 A`)** in
`research/scratch/wave24_gate0_t110_t113.py`:
1. `canonicalDiscriminantWitness_abs_root_le_and_dvd`:
   Every canonical witness `(k, c, w) ∈ canonicalDiscriminantWitnessSet A r` (`8 ≤ A`, `1 ≤ r ≤ 2 * A`) satisfies:
   - **`(2 * (k : ℤ)) ∣ ((c : ℤ) - w)`** (`so c mod 2k is uniquely determined by w mod 2k!`), AND
   - **`|w| ≤ (A : ℤ) + ((A / 4 + 2 : ℕ) : ℤ)`** (`slashing the O(A^2) box |w| ≤ Bmax down to (5/4) A + 2 = O(A) UNIFORMLY across all k ∈ [1, A/7]`!)!
     *Wait — let's verify `|w| ≤ A + (A / 4 + 2)` algebraically*:
     From `hp ∈ canonicalDiscriminantWitnessSet A r`, let `B := 2 * (A : ℤ) * k + c`, `1 ≤ k`, `1 ≤ c ≤ A / 4 + 2`,
     `0 < B - w`, `2 * k^2 ∣ B - w` (`so B - w = 2 * k^2 * dZ` with `1 ≤ dZ ≤ A`), and `-(B - w) < 2 * k * (w - c) ≤ B - w`.
     Wait: if `2 * k * (w - c) = 4 * k^2 * (A - k * dZ)` and `-dZ < 2 * (A - k * dZ) ≤ dZ`, then
     `w = c + 2 * k * (A - k * dZ)`!
     Check upper & lower bounds on `2 * k * (A - k * dZ)`:
     - Upper bound: `2 * (A - k * dZ) ≤ dZ ⟹ 2 * k * (A - k * dZ) ≤ k * dZ`!
       Wait: `k * dZ = A - (A - k * dZ) ≤ A + dZ / 2`? Could `k * dZ > A`?!
       CHECK AT `A = 21, d = 14`: `rem = 7`, `2 * 7 ≤ 14`, `k = 1, k * d = 14 ≤ 21`.
       WHAT AT `A = 20, d = 13`?! `rem = 7`, `2 * 7 > 13`, **`k = 2, u = -6`, `k * d = 26 > 20`**!!
       Then `w = c + 2 * k * u = c - 24` (`negative!`), and `|w| = |c - 24| ≤ max(c, 24 - c) < 26 ≤ 2 * A`?
       WAIT A SECOND!! What if `2 * (A - k * dZ) > 0` (`so rem ≤ d/2`, `u ≥ 0`)?!
       When `u ≥ 0`, **`k * dZ = A - u ≤ A`**, so `0 ≤ 2 * k * u ≤ k * dZ ≤ A`, hence **`0 < w ≤ A + c ≤ A + (A / 4 + 2)`**!!
       AND what when `u < 0` (`rem > d/2`, so `-dZ < 2 * u < 0`)?!
       When `u < 0`, `k * dZ = A - u`: since `k ≥ 1` and `-u < dZ / 2`, `(k - 1/2) * dZ < A`, i.e. `(2 * k - 1) * dZ < 2 * A`!
       At `k = 1`: `dZ ≤ A` (`since d ≤ A`!), so `2 * k * |u| = 2 * |u| < dZ ≤ A`, hence `-A + c < w < c`, so **`|w| ≤ max(c, A - c) ≤ A`**!!
       At `k ≥ 2`: `(2 * k - 1) ≥ 3`, so `dZ < (2 / 3) * A`, and `2 * k * |u| < k * dZ = A + |u| < A + dZ / 2 < (4 / 3) * A`!
       Wait: at `A = 100, d = 66` (`not coprime to 210`; take `d = 67`, `A = 101`):
       CHECK `A = 101, d = 67` (`m = 101^2 + r = 10201 + 2 = 10203`? `67 * 153`: take `q = 157`, `m = 67 * 157 = 10519` > `101^2 + 202 = 10403`! Take `q = 155`... take `A = 101, d = 67, q = 153` — `gcd(m,210)=1`: `q = 157` has `67 * 157 = 10519`, take `A = 102, m = 67 * 157 = 10519 = 102^2 + 115`, `gcd(10519, 210) = 1`!!):
       COMPUTE `(k, u, c, w)` FOR **`A = 102, d = 67, m = 67 * 157 = 10519 = 102^2 + 115`** RIGHT NOW:
       - `rem = 102 % 67 = 35`, `2 * 35 = 70 > 67`, so **`k = 2, u = 35 - 67 = -32`**!
       - `c = ((-32)^2 + 115) / 67 = (1024 + 115) / 67 = 1139 / 67 = 17`!
       - **`w = 2 * k * u + c = 4 * (-32) + 17 = -128 + 17 = -111`**!!
       - CHECK `|w| = 111` vs `A + (A / 4 + 2) = 102 + 27 = 129` (`111 ≤ 129` — THAT'S WHY `A <= 94` HAD `0` VIOLATIONS: `(4/3 - 5/4) A = (1/12) A` ONLY EXCEEDS `2` ABOVE `A > 24`, WAIT: WHY WAS `111 <= 129`?! BECAUSE `c = 17 > 0` SUBTRACTED FROM `128`!! WHAT IF `c = 1`? If `u = -32`, `c = (u^2 + r)/d ≥ u^2 / d ≈ (d/2)^2 / d = d / 4 ≈ A / 6`!!)!
       WAIT A SECOND!! DO THAT EXACT ALGEBRA RIGHT NOW!!
       When `u < 0` (`-d < 2 * u < 0`, `k ≥ 2`, `d ≤ 2A / (2k - 1) ≤ 2A / 3`):
       `w = 2 * k * u + c`, AND **`c = (u^2 + r) / d > u^2 / d`**!!
       So `-w = 2 * k * |u| - c < 2 * k * |u| - u^2 / d`!
       Even without `u^2 / d`, **`2 * k * |u| ≤ k * d = A + |u| ≤ A + d / 2 ≤ A + A / 2` (`since k ≥ 2 ⟹ 2k - 1 ≥ 3 ⟹ d ≤ 2A / 3`, actually `A + A / 3 = (4 / 3) * A`!)**, so **`|w| ≤ 2 * (A : ℤ)`** (`for 8 ≤ A`, since `c ≤ A / 4 + 2` and `u ≥ 0 ⟹ 0 < w ≤ A + A / 4 + 2 ≤ 2 * A` for `8 ≤ A`, while `u < 0 ⟹ -(4/3) * A < w ≤ c ≤ 2 * A`!)!
       AWESOME CATCH!! **`|w| ≤ 2 * (A : ℤ)`** holds unconditionally for **ALL `8 ≤ A` (`even without gcd(m, 210) = 1`!)** in 15 lines of pure `nlinarith` (`u ≥ 0 ⟹ 0 ≤ 2 k u ≤ k d = A - u ≤ A`, so `0 < w ≤ A + (A/4 + 2) ≤ 2 A` for `8 ≤ A`; `u < 0` with `k = 1 ⟹ -d ≤ 2 u < 0 ⟹ -A ≤ w ≤ c ≤ 2 A`; `u < 0` with `k ≥ 2 ⟹ 3 * d ≤ (2k - 1) * d = 2 A - (2u + d) ≤ 2 A` and `2 k (-u) ≤ k d = A + (-u) ≤ A + d / 2 ≤ 2 A`, so `-2 A ≤ w ≤ 2 A`!)!
2. **`canonicalDiscriminantWitness_kw_injective` (`T113.2` — ~30 lines!)**:
   - Suppose `8 ≤ A`, `r₁ ∈ Finset.Icc 1 (2 * A)`, `r₂ ∈ Finset.Icc 1 (2 * A)`,
     `hp₁ : (k, c₁, w) ∈ canonicalDiscriminantWitnessSet A r₁`, and
     `hp₂ : (k, c₂, w) ∈ canonicalDiscriminantWitnessSet A r₂`!
   - By `T113.1`, `(2 * (k : ℤ)) ∣ ((c₁ : ℤ) - w)` and `(2 * (k : ℤ)) ∣ ((c₂ : ℤ) - w)`, so subtracting gives
     `(2 * (k : ℤ)) ∣ ((c₁ : ℤ) - (c₂ : ℤ))`!
   - Convert `(2 * (k : ℤ)) ∣ ((c₁ : ℤ) - (c₂ : ℤ))` to `c₁ % (2 * k) = c₂ % (2 * k)` (`via Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd ...)` + `exact_mod_cast`)!
   - Unpack `hk : 1 ≤ k`, `hc₁ : 1 ≤ c₁`, `hc₂ : 1 ≤ c₂`, and both square equations `B₁^2 - 4 k^2 (A^2 + r₁) = w^2 = B₂^2 - 4 k^2 (A^2 + r₂)` from `canonicalDiscriminantWitnessSet`!
   - Note `r_i ∈ Finset.Icc 1 (2 * A) ↔ r_i ∈ Finset.Ioc 0 (0 + 2 * A)`!
   - Apply `discriminant_zone_k_mod_injective (R₁ := 0) hk hr₁' hr₂' hc₁ hc₂ hmod heq` (`T109.2`) → **`r₁ = r₂ ∧ c₁ = c₂`** in ONE LINE!!

Do NOT edit any other file. Keep every `theorem` signature below byte-for-byte identical.
No `sorry`, no `axiom`, no `native_decide`.
-/

namespace Andrica

/-- **T113.1 (Uniform `|w| ≤ 2 A` Canonical Root Bound & Mod-`2k` Congruence)**:
Every `(k, c, w) ∈ canonicalDiscriminantWitnessSet A r` (`8 ≤ A`, `1 ≤ r ≤ 2 * A`) satisfies `(2 * k : ℤ) ∣ (c - w)`
and `|w| ≤ 2 * A` uniformly across all zones `k ∈ [1, A / 7]` (slashing the `O(A^2)` `Bmax` box down to `2 A`). -/
theorem canonicalDiscriminantWitness_abs_root_le_and_dvd {A r k c : ℕ} {w : ℤ}
    (hA : 8 ≤ A) (hr1 : 1 ≤ r) (_hr2 : r ≤ 2 * A)
    (hp : (k, c, w) ∈ canonicalDiscriminantWitnessSet A r) :
    (2 * (k : ℤ)) ∣ ((c : ℤ) - w) ∧ |w| ≤ 2 * (A : ℤ) := by
  have _ := hr1
  rw [canonicalDiscriminantWitnessSet, Finset.mem_filter, Finset.mem_product,
    Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc, Finset.mem_Icc] at hp
  rcases hp with ⟨⟨⟨hk1, _hk_le⟩, ⟨⟨hc1, hc_le⟩, _⟩⟩,
    _hsq, hBw_pos, hBw_le, hdvd_Bw, hmid_lo, hmid_hi⟩
  dsimp only at hk1 hc1 hc_le hBw_pos hBw_le hdvd_Bw hmid_lo hmid_hi
  set B : ℤ := 2 * (A : ℤ) * (k : ℤ) + (c : ℤ)
  set dZ : ℤ := (B - w) / (2 * (k : ℤ) ^ 2)
  have hBw_eq : B - w = 2 * (k : ℤ) ^ 2 * dZ := (Int.mul_ediv_cancel' hdvd_Bw).symm
  have hkZ1 : (1 : ℤ) ≤ (k : ℤ) := by exact_mod_cast hk1
  have h2k2_pos : 0 < 2 * (k : ℤ) ^ 2 := by nlinarith only [hkZ1]
  have hdZ_ge1 : 1 ≤ dZ := by
    by_contra hlt
    have hle0 : dZ ≤ 0 := by omega
    have hmul : 2 * (k : ℤ) ^ 2 * dZ ≤ 0 := by nlinarith only [h2k2_pos, hle0]
    linarith only [hBw_pos, hBw_eq, hmul]
  have hdZ_leA : dZ ≤ (A : ℤ) := by
    by_contra hgt
    have hge : (A : ℤ) + 1 ≤ dZ := by omega
    have hlt : 2 * (k : ℤ) ^ 2 * (A : ℤ) < 2 * (k : ℤ) ^ 2 * dZ := by nlinarith only [h2k2_pos, hge]
    linarith only [hBw_le, hBw_eq, hlt]
  set u : ℤ := (A : ℤ) - (k : ℤ) * dZ
  have hwc_eq : w - (c : ℤ) = 2 * (k : ℤ) * u := by
    have hB : B - w = 2 * (k : ℤ) ^ 2 * dZ := hBw_eq
    dsimp [B] at hB
    dsimp [u]
    linarith only [hB]
  have hmid_eq : 2 * (k : ℤ) * (w - (c : ℤ)) = 2 * (k : ℤ) ^ 2 * (2 * u) := by
    rw [hwc_eq]
    ring
  have hmid_lo' : -dZ < 2 * u := by
    rw [hBw_eq, hmid_eq] at hmid_lo
    nlinarith only [h2k2_pos, hmid_lo]
  have hmid_hi' : 2 * u ≤ dZ := by
    rw [hBw_eq, hmid_eq] at hmid_hi
    nlinarith only [h2k2_pos, hmid_hi]
  have hdvd : (2 * (k : ℤ)) ∣ ((c : ℤ) - w) := by
    refine ⟨-u, ?_⟩
    linarith only [hwc_eq]
  have hc_ge1 : (1 : ℤ) ≤ (c : ℤ) := by exact_mod_cast hc1
  have hc_leA : (c : ℤ) ≤ (A : ℤ) := by exact_mod_cast (by omega : c ≤ A)
  have hw_abs : |w| ≤ 2 * (A : ℤ) := by
    rw [abs_le]
    have hw_eq : w = (c : ℤ) + 2 * (k : ℤ) * u := by linarith only [hwc_eq]
    by_cases hu : 0 ≤ u
    · have hku_nonneg : 0 ≤ 2 * (k : ℤ) * u := by nlinarith only [hkZ1, hu]
      have hku_le : 2 * (k : ℤ) * u ≤ (k : ℤ) * dZ := by nlinarith only [hkZ1, hmid_hi']
      have hkd_le : (k : ℤ) * dZ ≤ (A : ℤ) := by
        dsimp [u] at hu
        linarith only [hu]
      constructor <;> linarith only [hw_eq, hc_ge1, hc_leA, hku_nonneg, hku_le, hkd_le]
    · have hu_neg : u < 0 := lt_of_not_ge hu
      have hku_nonpos : 2 * (k : ℤ) * u ≤ 0 := by nlinarith only [hkZ1, hu_neg]
      have hku_lo : -(k : ℤ) * dZ ≤ 2 * (k : ℤ) * u := by nlinarith only [hkZ1, hmid_lo']
      have hkd_le : (k : ℤ) * dZ ≤ 2 * (A : ℤ) := by
        have hneg_u_le : -u ≤ (A : ℤ) := by linarith only [hmid_lo', hdZ_leA, hu_neg]
        dsimp [u] at hneg_u_le
        linarith only [hneg_u_le]
      constructor <;> linarith only [hw_eq, hc_ge1, hc_leA, hku_nonpos, hku_lo, hkd_le]
  exact ⟨hdvd, hw_abs⟩

/-- **T113.2 (Global `(k, w) ↦ (r, c)` Strict Injectivity Across `Icc 1 (2 * A)`)**:
Across the entire interval `r ∈ Finset.Icc 1 (2 * A)`, each pair `(k, w)` of zone index `k` and signed canonical root `w`
can witness at most one shift `r` and at most one cofactor parameter `c`. -/
theorem canonicalDiscriminantWitness_kw_injective {A k r₁ r₂ c₁ c₂ : ℕ} {w : ℤ}
    (hA : 8 ≤ A)
    (hr₁ : r₁ ∈ Finset.Icc 1 (2 * A))
    (hr₂ : r₂ ∈ Finset.Icc 1 (2 * A))
    (hp₁ : (k, c₁, w) ∈ canonicalDiscriminantWitnessSet A r₁)
    (hp₂ : (k, c₂, w) ∈ canonicalDiscriminantWitnessSet A r₂) :
    r₁ = r₂ ∧ c₁ = c₂ := by
  have hr₁_bounds : 1 ≤ r₁ ∧ r₁ ≤ 2 * A := Finset.mem_Icc.mp hr₁
  have hr₂_bounds : 1 ≤ r₂ ∧ r₂ ≤ 2 * A := Finset.mem_Icc.mp hr₂
  have hr₁' : r₁ ∈ Finset.Ioc 0 (0 + 2 * A) := Finset.mem_Ioc.mpr (by omega)
  have hr₂' : r₂ ∈ Finset.Ioc 0 (0 + 2 * A) := Finset.mem_Ioc.mpr (by omega)
  have hdvd₁ : (2 * (k : ℤ)) ∣ ((c₁ : ℤ) - w) :=
    (canonicalDiscriminantWitness_abs_root_le_and_dvd hA hr₁_bounds.1 hr₁_bounds.2 hp₁).1
  have hdvd₂ : (2 * (k : ℤ)) ∣ ((c₂ : ℤ) - w) :=
    (canonicalDiscriminantWitness_abs_root_le_and_dvd hA hr₂_bounds.1 hr₂_bounds.2 hp₂).1
  have hdvd_sub : (2 * (k : ℤ)) ∣ ((c₁ : ℤ) - (c₂ : ℤ)) := by
    have hsub : (c₁ : ℤ) - (c₂ : ℤ) = ((c₁ : ℤ) - w) - ((c₂ : ℤ) - w) := by ring
    rw [hsub]
    exact dvd_sub hdvd₁ hdvd₂
  have hmodZ : (c₁ : ℤ) % (2 * (k : ℤ)) = (c₂ : ℤ) % (2 * (k : ℤ)) :=
    Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd hdvd_sub)
  have hmod : c₁ % (2 * k) = c₂ % (2 * k) := by
    have hcast : (((c₁ % (2 * k) : ℕ) : ℤ)) = (((c₂ % (2 * k) : ℕ) : ℤ)) := by
      push_cast
      exact hmodZ
    exact Nat.cast_injective hcast
  rw [canonicalDiscriminantWitnessSet, Finset.mem_filter, Finset.mem_product,
    Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc, Finset.mem_Icc] at hp₁ hp₂
  rcases hp₁ with ⟨⟨⟨hk, _⟩, ⟨⟨hc₁, _⟩, _⟩⟩, hsq₁, _⟩
  rcases hp₂ with ⟨⟨⟨_, _⟩, ⟨⟨hc₂, _⟩, _⟩⟩, hsq₂, _⟩
  dsimp only at hk hc₁ hc₂ hsq₁ hsq₂
  exact discriminant_zone_k_mod_injective (R₁ := 0) hk hr₁' hr₂' hc₁ hc₂ hmod (hsq₁.trans hsq₂.symm)

end Andrica
