import Andrica.QuadraticDiscriminantEquiv

/-!
# Task `T109` — General Zone-`k` Collision Law, Mod-`2k` Strict Injectivity & Exact `2 * |W_canon| + 2 = τ(A^2 + r)` Bijection

Isolated Neon proof task (`Andrica/Tasks/T109_ZoneKInjectivityAndCanonicalBijection.lean`).
Read `Andrica/QuadraticDiscriminantEquiv.lean` (`T106`: `brahmagupta_gauss_discriminant_eq`,
`discriminant_zone_one_injective`, `prime_iff_forall_not_isSquare_discriminant`) and
`Andrica/OppermannSpanAndQuarterCeiling.lean` (`T101.2`: `brahmagupta_gauss_quarter_ceiling_and_linear_cofactor`) first!

Verified with **`0` violations across `124,892` `(A, k, r, c)` collision tuples and `5,730` `Wheel-210` integers**
in `research/scratch/wave24_coupled_discriminant_3t.py`:
1. `discriminant_zone_k_eq_iff`: Exact `1 ≤ t ≤ k - 1` collision characterization for general `k ≥ 1`.
2. `discriminant_zone_k_mod_injective`: Generalizes `T106.2` (`k = 1`) to **all `k ≥ 1`**: `(r, c) ↦ (2 A k + c)^2 - 4 k^2 (A^2 + r)`
   is strictly injective on every residue class of `c` modulo `2 * k` (with zero upper bound on `c`!).
3. `canonicalDiscriminantWitnessSet` & `two_mul_card_canonicalDiscriminantWitnessSet_add_two_eq`:
   **Exact Division-Free `2 * |W_canon(A, r)| + 2 = τ(A^2 + r)` Bijection**: de-parasitizes `Gateway 3T` (`T106`) completely,
   putting signed discriminant roots `(k, c, w)` in `1`-to-`1` bijection with `{d ∈ (A^2 + r).divisors : 1 < d ∧ d ≤ A}`
   (`0` witnesses on primes, **`1` witness on `100%` of semiprimes**, `(τ(m) - 2) / 2` in general — bridging `Gateway 3T`
   directly to `SemiprimeAnnihilatingDivisorEquiv` `T82` and `ExplicitDivisorSevenSixteenths` `T96`!).

Complete Proof Guide:
1. **`discriminant_zone_k_eq_iff`**:
   - `(←)`: Given `t ∈ Finset.Icc 1 (k - 1)` with `c₂ = c₁ + 2 * t` and `hrel : (k : ℤ) * ((k : ℤ) * (r₂ - r₁) - 2 * A * t) = t * (c₁ + t)`:
     substitute `c₂ = c₁ + 2 * t` (`push_cast`), note `(LHS) - (RHS) = 4 * ((k : ℤ) * ((k : ℤ) * (r₂ - r₁) - 2 * A * t) - t * (c₁ + t))`
     (`by ring`), which is `0` by `linarith [hrel]`!
   - `(→)`: Rearrange `heq`: `((c₂ : ℤ) - c₁) * (4 * (A : ℤ) * k + c₁ + c₂) = 4 * (k : ℤ)^2 * (r₂ - r₁)`.
     * Parity (`same trick as T106.2 lines 125–140`): if `((c₂ : ℤ) - c₁) % 2 ≠ 0`, write `c₂ - c₁ = 2 * q + 1` via
       `Int.mul_ediv_add_emod`; then LHS is `2 * (...) + 1` (odd) while RHS is `4 * (...)` (even), contradiction by `omega`!
     * Since `c₁ < c₂` and `2 ∣ c₂ - c₁`, set `t : ℕ := (c₂ - c₁) / 2`. Then `1 ≤ t` and `c₂ = c₁ + 2 * t` (`omega`).
     * Substitute `c₂ = c₁ + 2 * t` into `hfact`: `4 * (t : ℤ) * (2 * (A : ℤ) * k + c₁ + t) = 4 * (k : ℤ)^2 * (r₂ - r₁)`,
       so `(t : ℤ) * (2 * (A : ℤ) * k + c₁ + t) = (k : ℤ)^2 * (r₂ - r₁)` (`linarith`), giving `hrel` (`by linarith` after expanding)!
     * Bound `t ≤ k - 1`: suppose `k ≤ t`. Since `r₁, r₂ ∈ Ioc R₁ (R₁ + 2 * A)`, `(r₂ : ℤ) - r₁ ≤ 2 * (A : ℤ) - 1`.
       Then RHS `≤ (k : ℤ)^2 * (2 * A - 1) = 2 * A * k^2 - k^2`, whereas LHS `= t * (2 * A * k + c₁ + t) ≥ k * (2 * A * k + 1 + k)
       = 2 * A * k^2 + k^2 + k`, impossible since `1 ≤ k` (`by nlinarith`)!
2. **`discriminant_zone_k_mod_injective`**:
   - First show `c₁ = c₂`: by contradiction, WLOG / `rcases lt_or_gt_of_ne hc_ne with hlt | hgt`:
     * If `c₁ < c₂`: `discriminant_zone_k_eq_iff` gives `t ∈ Icc 1 (k - 1)` (`so 1 ≤ 2 * t < 2 * k`) with `c₂ = c₁ + 2 * t`,
       contradicting `c₁ % (2 * k) = c₂ % (2 * k)` (`by omega` / `Nat.add_mod`)!
     * If `c₂ < c₁`: apply `discriminant_zone_k_eq_iff` to `heq.symm`!
   - Once `c₁ = c₂`, `4 * (k : ℤ)^2 * (r₂ - r₁) = 0` with `1 ≤ k`, so `r₁ = r₂` (`nlinarith` + `omega`)!
3. **`two_mul_card_canonicalDiscriminantWitnessSet_add_two_eq`**:
   - Let `m := A ^ 2 + r` (`8 ≤ A`, `1 ≤ r ≤ 2 * A`, `gcd(m, 210) = 1`), and let
     `D_small := m.divisors.filter (fun d ↦ 1 < d ∧ d ≤ A)`.
   - **Step A (`(canonicalDiscriminantWitnessSet A r).card = D_small.card` via `Finset.card_bij'`)**:
     * **Forward map `fwd (p : ℕ × ℕ × ℤ) : ℕ := ((2 * (A : ℤ) * p.1 + p.2.1 - p.2.2) / (2 * (p.1 : ℤ) ^ 2)).toNat`**:
       For `p = (k, c, w) ∈ canonicalDiscriminantWitnessSet A r`, let `B : ℤ := 2 * (A : ℤ) * k + c`.
       We have `1 ≤ k ≤ A / 7`, `1 ≤ c ≤ A / 4 + 2`, `B^2 - 4 * k^2 * m = w^2`, `0 < B - w ≤ 2 * k^2 * A`,
       `2 * k^2 ∣ B - w`, and `-(B - w) < 2 * k * (w - c) ≤ B - w`.
       Let `dZ : ℤ := (B - w) / (2 * k^2)`, so `B - w = 2 * k^2 * dZ` (`Int.mul_ediv_cancel'`) and `1 ≤ dZ ≤ A`,
       hence `d := dZ.toNat` has `(d : ℤ) = dZ` and `1 ≤ d ≤ A`!
       Notice `B + w = (B - w) + 2 * w = 2 * (k^2 * dZ + w)`! Set `qZ : ℤ := k^2 * dZ + w`, so `B + w = 2 * qZ`.
       From `4 * k^2 * m = B^2 - w^2 = (B - w) * (B + w) = (2 * k^2 * dZ) * (2 * qZ) = 4 * k^2 * (dZ * qZ)`,
       cancelling `4 * k^2 > 0` (`nlinarith`) gives **`dZ * qZ = (m : ℤ)`** (`so qZ > 0` and `d ∣ m` in `ℕ`!)!
       Could `d = 1`? If `d = 1`, then `qZ = m = A^2 + r`, so `B = k^2 * 1 + qZ ≥ A^2 + 2`, whereas
       `28 * B = 28 * (2 * A * k + c) ≤ 8 * A^2 + 7 * A + 56 < 28 * A^2` (`for 8 ≤ A`, `nlinarith`!), contradiction!
       Hence `1 < d ∧ d ≤ A` and `d ∈ D_small`!
       Moreover, compute `2 * k * (w - c)` using `w = B - 2 * k^2 * dZ = 2 * A * k + c - 2 * k^2 * dZ`:
       `2 * k * (w - c) = 4 * k^2 * (A - k * dZ)` (`by ring`)!
       Cancelling `2 * k^2 > 0` in `-(2 * k^2 * dZ) < 4 * k^2 * (A - k * dZ) ≤ 2 * k^2 * dZ` gives
       **`-dZ < 2 * ((A : ℤ) - k * dZ) ≤ dZ`**!
     * **Backward map `bwd (d : ℕ) : ℕ × ℕ × ℤ`**:
       Given `d ∈ D_small` (`d ∣ m`, `1 < d ≤ A`): since `m` is coprime to `2, 3, 5, 7`, `d.minFac` is prime (`d > 1`)
       and divides `m`, so `d.minFac ≥ 11` (`interval_cases`), hence **`11 ≤ d ≤ A`**!
       Construct `(kZ, u, c, q)` explicitly as in `OppermannSpanAndQuarterCeiling.lean` (`lines 145–195`):
       `rem := (A : ℤ) % d`, `q0 := (A : ℤ) / d`, `kZ := if 2 * rem ≤ d then q0 else q0 + 1`,
       `u := if 2 * rem ≤ d then rem else rem - d`!
       OBSERVE: `if 2 * rem ≤ d`, `0 ≤ 2 * u ≤ d`, so **`-d < 2 * u ≤ d`** (`since d ≥ 11 > 0`);
       `if ¬(2 * rem ≤ d)`, `d < 2 * rem < 2 * d`, so `-d < 2 * (rem - d) < 0 ≤ d`, again **`-d < 2 * u ≤ d`**!!
       As in `T101.2` + `T106.3`, `k := kZ.toNat ∈ Finset.Icc 1 (A / 7)`, `c := ((u^2 + r) / d).toNat ∈ Finset.Icc 1 (A / 4 + 2)`,
       and set **`w : ℤ := 2 * (k : ℤ) * u + (c : ℤ)`**!
       Verify:
       - `B - w = (2 * A * k + c) - (2 * k * u + c) = 2 * k * (A - u) = 2 * k^2 * d` (`since A = k * d + u`)!
       - `B^2 - 4 * k^2 * m = w^2` (`by T106.1`: `(2 * A * k + c)^2 - 4 * k^2 * (A^2 + r) = (2 * k * u + c)^2`)!
       - Since `B^2 - w^2 = 4 * k^2 * m > 0` and `B > 0`, `|w| < B ≤ 2 * A * (A / 7) + (A / 4 + 2)`, so `w` is in the `Icc` box!
       - `2 * k * (w - c) = 4 * k^2 * u`, and multiplying `-d < 2 * u ≤ d` by `2 * k^2 > 0` gives `-(B - w) < 2 * k * (w - c) ≤ B - w`!
     * **Left & Right Inverses**:
       - `fwd (bwd d) = d`: since `B - w = 2 * k^2 * d`, `(2 * k^2 * d) / (2 * k^2) = d`!
       - `bwd (fwd (k, c, w)) = (k, c, w)`: both `k` and `k'` satisfy `-d < 2 * (A - k * d) ≤ d` and `-d < 2 * (A - k' * d) ≤ d`;
         subtracting gives `-2 * d < 2 * (k' - k) * d < 2 * d`, so `k' = k` (`nlinarith`)!
         Then `B' + w' = 2 * (m / d) = B + w` and `B' - w' = 2 * k^2 * d = B - w`, so `B' = B` (`hence c' = c`) and `w' = w`!
   - **Step B (`2 * D_small.card + 2 = m.divisors.card`)**:
     * Partition `m.divisors` into `S_le := m.divisors.filter (fun d ↦ d ≤ A)` and `S_gt := m.divisors.filter (fun d ↦ A < d)`.
     * Note `S_le = insert 1 D_small` (`since 1 ∈ m.divisors`, `1 ≤ A`, and `1 ∉ D_small`), so `S_le.card = D_small.card + 1`!
     * Biject `S_le` with `S_gt` via `d ↦ m / d` (`involutive via Nat.div_div_self hd_dvd hm_ne0`!):
       - If `d ∣ m` and `d ≤ A`, then since `m = A^2 + r > A^2 ≥ A * d`, `A < m / d`!
       - If `d ∣ m` and `A < d`, then `A + 1 ≤ d`; if `A + 1 ≤ m / d`, then `m = d * (m / d) ≥ (A + 1)^2 > A^2 + 2 * A ≥ m`,
         contradiction! Hence `m / d ≤ A`!
     * Thus `m.divisors.card = S_le.card + S_gt.card = 2 * S_le.card = 2 * D_small.card + 2`!

Do NOT edit any other file. Keep every `def` and `theorem` signature below byte-for-byte identical.
No `sorry`, no `axiom`, no `native_decide`.
-/

namespace Andrica

/-- **T109.1 (General Zone-`k` Exact Collision Equivalence)**:
Generalizes `discriminant_zone_one_injective` (`T106.2`) to all `k ≥ 1` (with zero upper bound on `c₁, c₂`):
on `Finset.Ioc R₁ (R₁ + 2 * A)`, two pairs `(r₁, c₁)` and `(r₂, c₂)` (`c₁ < c₂`) have equal zone-`k` discriminant
iff `c₂ = c₁ + 2 * t` for some `1 ≤ t ≤ k - 1` with `k * (k * (r₂ - r₁) - 2 * A * t) = t * (c₁ + t)`. -/
theorem discriminant_zone_k_eq_iff {A k R₁ r₁ r₂ c₁ c₂ : ℕ}
    (hk : 1 ≤ k)
    (hr₁ : r₁ ∈ Finset.Ioc R₁ (R₁ + 2 * A))
    (hr₂ : r₂ ∈ Finset.Ioc R₁ (R₁ + 2 * A))
    (hc₁ : 1 ≤ c₁) (hc₂ : c₁ < c₂) :
    (2 * (A : ℤ) * (k : ℤ) + (c₁ : ℤ)) ^ 2 - 4 * (k : ℤ) ^ 2 * ((A : ℤ) ^ 2 + (r₁ : ℤ)) =
      (2 * (A : ℤ) * (k : ℤ) + (c₂ : ℤ)) ^ 2 - 4 * (k : ℤ) ^ 2 * ((A : ℤ) ^ 2 + (r₂ : ℤ)) ↔
      ∃ t ∈ Finset.Icc 1 (k - 1),
        c₂ = c₁ + 2 * t ∧
        (k : ℤ) * ((k : ℤ) * ((r₂ : ℤ) - (r₁ : ℤ)) - 2 * (A : ℤ) * (t : ℤ)) =
          (t : ℤ) * ((c₁ : ℤ) + (t : ℤ)) := by
  constructor
  · intro heq
    rw [Finset.mem_Ioc] at hr₁ hr₂
    have hfact : ((c₂ : ℤ) - (c₁ : ℤ)) * (4 * (A : ℤ) * (k : ℤ) + (c₁ : ℤ) + (c₂ : ℤ)) =
        4 * (k : ℤ) ^ 2 * ((r₂ : ℤ) - (r₁ : ℤ)) := by
      linear_combination -heq
    have hpar : ((c₂ : ℤ) - (c₁ : ℤ)) % 2 = 0 := by
      have hrem_nn : 0 ≤ ((c₂ : ℤ) - (c₁ : ℤ)) % 2 := Int.emod_nonneg _ (by decide)
      have hrem_lt : ((c₂ : ℤ) - (c₁ : ℤ)) % 2 < 2 := Int.emod_lt_of_pos _ (by decide)
      by_contra hne
      have hrem1 : ((c₂ : ℤ) - (c₁ : ℤ)) % 2 = 1 := by omega
      set q : ℤ := ((c₂ : ℤ) - (c₁ : ℤ)) / 2
      have hdiv : (c₂ : ℤ) - (c₁ : ℤ) = 2 * q + 1 := by
        have h := Int.mul_ediv_add_emod ((c₂ : ℤ) - (c₁ : ℤ)) 2
        dsimp [q]
        linarith
      have hc2_eq : (c₂ : ℤ) = (c₁ : ℤ) + 2 * q + 1 := by linarith
      have hodd : 2 * (2 * (k : ℤ) ^ 2 * ((r₂ : ℤ) - (r₁ : ℤ))) =
          2 * (q * (4 * (A : ℤ) * (k : ℤ) + 2 * (c₁ : ℤ) + 2 * q + 1) +
            2 * (A : ℤ) * (k : ℤ) + (c₁ : ℤ) + q) + 1 := by
        calc
          2 * (2 * (k : ℤ) ^ 2 * ((r₂ : ℤ) - (r₁ : ℤ)))
            = 4 * (k : ℤ) ^ 2 * ((r₂ : ℤ) - (r₁ : ℤ)) := by ring
          _ = ((c₂ : ℤ) - (c₁ : ℤ)) * (4 * (A : ℤ) * (k : ℤ) + (c₁ : ℤ) + (c₂ : ℤ)) := hfact.symm
          _ = 2 * (q * (4 * (A : ℤ) * (k : ℤ) + 2 * (c₁ : ℤ) + 2 * q + 1) +
                2 * (A : ℤ) * (k : ℤ) + (c₁ : ℤ) + q) + 1 := by
            rw [hdiv, hc2_eq]
            ring
      omega
    have hparN : (c₂ - c₁) % 2 = 0 := by
      have hc_sub : ((c₂ - c₁ : ℕ) : ℤ) = (c₂ : ℤ) - (c₁ : ℤ) := Nat.cast_sub hc₂.le
      rw [← hc_sub] at hpar
      exact_mod_cast hpar
    set t : ℕ := (c₂ - c₁) / 2
    have ht1 : 1 ≤ t := by omega
    have hc2_eq : c₂ = c₁ + 2 * t := by omega
    have hc2_Z : (c₂ : ℤ) = (c₁ : ℤ) + 2 * (t : ℤ) := by exact_mod_cast hc2_eq
    have hprod : 4 * (t : ℤ) * (2 * (A : ℤ) * (k : ℤ) + (c₁ : ℤ) + (t : ℤ)) =
        4 * (k : ℤ) ^ 2 * ((r₂ : ℤ) - (r₁ : ℤ)) := by
      rw [hc2_Z] at hfact
      linear_combination hfact
    have h4 : 4 * ((k : ℤ) * ((k : ℤ) * ((r₂ : ℤ) - (r₁ : ℤ)) - 2 * (A : ℤ) * (t : ℤ)) -
        (t : ℤ) * ((c₁ : ℤ) + (t : ℤ))) = 0 := by
      linear_combination -hprod
    have hrel : (k : ℤ) * ((k : ℤ) * ((r₂ : ℤ) - (r₁ : ℤ)) - 2 * (A : ℤ) * (t : ℤ)) =
        (t : ℤ) * ((c₁ : ℤ) + (t : ℤ)) := by linarith
    have ht_le : t ≤ k - 1 := by
      by_contra hgt
      have hkt : (k : ℤ) ≤ (t : ℤ) := by exact_mod_cast (by omega : k ≤ t)
      have hkZ : (1 : ℤ) ≤ (k : ℤ) := by exact_mod_cast hk
      have hc1Z : (1 : ℤ) ≤ (c₁ : ℤ) := by exact_mod_cast hc₁
      have hr_diff : (r₂ : ℤ) - (r₁ : ℤ) ≤ 2 * (A : ℤ) - 1 := by omega
      have hlhs : 4 * (k : ℤ) * (2 * (A : ℤ) * (k : ℤ) + (c₁ : ℤ) + (k : ℤ)) ≤
          4 * (t : ℤ) * (2 * (A : ℤ) * (k : ℤ) + (c₁ : ℤ) + (t : ℤ)) := by
        have hpos : 0 ≤ 2 * (A : ℤ) * (k : ℤ) + (c₁ : ℤ) + (t : ℤ) := by nlinarith
        nlinarith
      have hrhs : 4 * (k : ℤ) ^ 2 * ((r₂ : ℤ) - (r₁ : ℤ)) ≤
          4 * (k : ℤ) ^ 2 * (2 * (A : ℤ) - 1) := by
        nlinarith
      nlinarith
    exact ⟨t, Finset.mem_Icc.mpr ⟨ht1, ht_le⟩, hc2_eq, hrel⟩
  · rintro ⟨t, _, hc2_eq, hrel⟩
    subst hc2_eq
    push_cast
    have hdiff : ((2 * (A : ℤ) * (k : ℤ) + (c₁ : ℤ)) ^ 2 -
          4 * (k : ℤ) ^ 2 * ((A : ℤ) ^ 2 + (r₁ : ℤ))) -
        ((2 * (A : ℤ) * (k : ℤ) + ((c₁ : ℤ) + 2 * (t : ℤ))) ^ 2 -
          4 * (k : ℤ) ^ 2 * ((A : ℤ) ^ 2 + (r₂ : ℤ))) =
        4 * ((k : ℤ) * ((k : ℤ) * ((r₂ : ℤ) - (r₁ : ℤ)) - 2 * (A : ℤ) * (t : ℤ)) -
          (t : ℤ) * ((c₁ : ℤ) + (t : ℤ))) := by ring
    rw [hrel, sub_self, mul_zero] at hdiff
    linarith

/-- **T109.2 (General Zone-`k` Strict Injectivity Modulo `2 * k`)**:
For every `k ≥ 1`, `(r, c) ↦ (2 A k + c)^2 - 4 k^2 (A^2 + r)` is strictly injective on each residue class
of `c` modulo `2 * k` across `Finset.Ioc R₁ (R₁ + 2 * A) × ℕ_+` (recovering `T106.2` at `k = 1`). -/
theorem discriminant_zone_k_mod_injective {A k R₁ r₁ r₂ c₁ c₂ : ℕ}
    (hk : 1 ≤ k)
    (hr₁ : r₁ ∈ Finset.Ioc R₁ (R₁ + 2 * A))
    (hr₂ : r₂ ∈ Finset.Ioc R₁ (R₁ + 2 * A))
    (hc₁ : 1 ≤ c₁) (hc₂ : 1 ≤ c₂)
    (hmod : c₁ % (2 * k) = c₂ % (2 * k))
    (heq : (2 * (A : ℤ) * (k : ℤ) + (c₁ : ℤ)) ^ 2 - 4 * (k : ℤ) ^ 2 * ((A : ℤ) ^ 2 + (r₁ : ℤ)) =
      (2 * (A : ℤ) * (k : ℤ) + (c₂ : ℤ)) ^ 2 - 4 * (k : ℤ) ^ 2 * ((A : ℤ) ^ 2 + (r₂ : ℤ))) :
    r₁ = r₂ ∧ c₁ = c₂ := by
  have hc_eq : c₁ = c₂ := by
    by_contra hc_ne
    have hdiv1 := Nat.div_add_mod c₁ (2 * k)
    have hdiv2 := Nat.div_add_mod c₂ (2 * k)
    rcases lt_or_gt_of_ne hc_ne with hlt | hgt
    · obtain ⟨t, ht_mem, hc2_eq, _⟩ := (discriminant_zone_k_eq_iff hk hr₁ hr₂ hc₁ hlt).mp heq
      rw [Finset.mem_Icc] at ht_mem
      have hq_lt : c₁ / (2 * k) < c₂ / (2 * k) := by
        by_contra hge
        have hle : c₂ / (2 * k) ≤ c₁ / (2 * k) := Nat.le_of_not_lt hge
        nlinarith
      have hdiff_ge : c₁ + 2 * k ≤ c₂ := by nlinarith
      omega
    · obtain ⟨t, ht_mem, hc1_eq, _⟩ := (discriminant_zone_k_eq_iff hk hr₂ hr₁ hc₂ hgt).mp heq.symm
      rw [Finset.mem_Icc] at ht_mem
      have hq_lt : c₂ / (2 * k) < c₁ / (2 * k) := by
        by_contra hge
        have hle : c₁ / (2 * k) ≤ c₂ / (2 * k) := Nat.le_of_not_lt hge
        nlinarith
      have hdiff_ge : c₂ + 2 * k ≤ c₁ := by nlinarith
      omega
  have hr_eq : r₁ = r₂ := by
    rw [hc_eq] at heq
    have hzero : 4 * (k : ℤ) ^ 2 * ((r₂ : ℤ) - (r₁ : ℤ)) = 0 := by linarith
    have hk2_pos : (0 : ℤ) < 4 * (k : ℤ) ^ 2 := by
      have hkZ : (1 : ℤ) ≤ (k : ℤ) := by exact_mod_cast hk
      nlinarith
    have hrZ : (r₁ : ℤ) = (r₂ : ℤ) := by nlinarith
    omega
  exact ⟨hr_eq, hc_eq⟩

/-- Canonical de-parasitized signed discriminant witness set for `m = A^2 + r`, eliminating 100% of
`t ≥ 2` scale multiples, `s ≥ 2` rational witnesses, and adjacent-`k` rounding shifts. -/
def canonicalDiscriminantWitnessSet (A r : ℕ) : Finset (ℕ × ℕ × ℤ) :=
  let Bmax : ℤ := 2 * (A : ℤ) * ((A / 7 : ℕ) : ℤ) + ((A / 4 + 2 : ℕ) : ℤ)
  ((Finset.Icc 1 (A / 7)) ×ˢ
    ((Finset.Icc 1 (A / 4 + 2)) ×ˢ (Finset.Icc (-Bmax) Bmax))).filter
    (fun p ↦
      let k := p.1
      let c := p.2.1
      let w := p.2.2
      let B : ℤ := 2 * (A : ℤ) * (k : ℤ) + (c : ℤ)
      B ^ 2 - 4 * (k : ℤ) ^ 2 * ((A : ℤ) ^ 2 + (r : ℤ)) = w ^ 2 ∧
      0 < B - w ∧
      B - w ≤ 2 * (k : ℤ) ^ 2 * (A : ℤ) ∧
      (2 * (k : ℤ) ^ 2) ∣ (B - w) ∧
      -(B - w) < 2 * (k : ℤ) * (w - (c : ℤ)) ∧
      2 * (k : ℤ) * (w - (c : ℤ)) ≤ B - w)

private def canonFwd (A : ℕ) (p : ℕ × ℕ × ℤ) : ℕ :=
  ((2 * (A : ℤ) * (p.1 : ℤ) + (p.2.1 : ℤ) - p.2.2) / (2 * (p.1 : ℤ) ^ 2)).toNat

private def canonBwd (A r d : ℕ) : ℕ × ℕ × ℤ :=
  let dZ : ℤ := (d : ℤ)
  let AZ : ℤ := (A : ℤ)
  let rZ : ℤ := (r : ℤ)
  let rem : ℤ := AZ % dZ
  let q0 : ℤ := AZ / dZ
  let kZ : ℤ := if 2 * rem ≤ dZ then q0 else q0 + 1
  let u : ℤ := if 2 * rem ≤ dZ then rem else rem - dZ
  let c : ℕ := ((u ^ 2 + rZ) / dZ).toNat
  let k : ℕ := kZ.toNat
  let w : ℤ := 2 * (k : ℤ) * u + (c : ℤ)
  (k, c, w)

private lemma canonFwd_spec {A r k c : ℕ} {w : ℤ}
    (hA : 8 ≤ A) (hr1 : 1 ≤ r)
    (hp : (k, c, w) ∈ canonicalDiscriminantWitnessSet A r) :
    let d := canonFwd A (k, c, w)
    1 < d ∧ d ≤ A ∧ d ∣ A ^ 2 + r ∧
    2 * (A : ℤ) * (k : ℤ) + (c : ℤ) - w = 2 * (k : ℤ) ^ 2 * (d : ℤ) ∧
    -(d : ℤ) < 2 * ((A : ℤ) - (k : ℤ) * (d : ℤ)) ∧
    2 * ((A : ℤ) - (k : ℤ) * (d : ℤ)) ≤ (d : ℤ) ∧
    1 ≤ k := by
  dsimp only
  rw [canonicalDiscriminantWitnessSet, Finset.mem_filter, Finset.mem_product,
    Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc, Finset.mem_Icc] at hp
  rcases hp with ⟨⟨⟨hk1, hk_le⟩, ⟨⟨hc1, hc_le⟩, _⟩⟩,
    hsq, hBw_pos, hBw_le, hdvd_Bw, hmid_lo, hmid_hi⟩
  dsimp only at hk1 hk_le hc1 hc_le hsq hBw_pos hBw_le hdvd_Bw hmid_lo hmid_hi
  set B : ℤ := 2 * (A : ℤ) * (k : ℤ) + (c : ℤ)
  set dZ : ℤ := (B - w) / (2 * (k : ℤ) ^ 2)
  have hBw_eq : B - w = 2 * (k : ℤ) ^ 2 * dZ := (Int.mul_ediv_cancel' hdvd_Bw).symm
  have hkZ1 : (1 : ℤ) ≤ (k : ℤ) := by exact_mod_cast hk1
  have h2k2_pos : 0 < 2 * (k : ℤ) ^ 2 := by nlinarith
  have hdZ_ge1 : 1 ≤ dZ := by
    by_contra hlt
    have : dZ ≤ 0 := by omega
    have : 2 * (k : ℤ) ^ 2 * dZ ≤ 0 := by nlinarith
    linarith
  have hdZ_leA : dZ ≤ (A : ℤ) := by
    by_contra hgt
    have : (A : ℤ) + 1 ≤ dZ := by omega
    have : 2 * (k : ℤ) ^ 2 * (A : ℤ) < 2 * (k : ℤ) ^ 2 * dZ := by nlinarith
    linarith
  have hd_eq : (canonFwd A (k, c, w) : ℤ) = dZ := by
    have hd_nn : 0 ≤ dZ := by omega
    exact Int.toNat_of_nonneg hd_nn
  set d : ℕ := canonFwd A (k, c, w)
  have hd_leA : d ≤ A := by omega
  have hd_ge1 : 1 ≤ d := by omega
  set qZ : ℤ := (k : ℤ) ^ 2 * dZ + w
  have hBpw : B + w = 2 * qZ := by
    dsimp [qZ]
    linarith [hBw_eq]
  have hB2_w2 : B ^ 2 - w ^ 2 = 4 * (k : ℤ) ^ 2 * ((A : ℤ) ^ 2 + (r : ℤ)) := by
    linarith [hsq]
  have hmul_Z : 4 * (k : ℤ) ^ 2 * (dZ * qZ - ((A : ℤ) ^ 2 + (r : ℤ))) = 0 := by
    calc
      4 * (k : ℤ) ^ 2 * (dZ * qZ - ((A : ℤ) ^ 2 + (r : ℤ)))
        = (2 * (k : ℤ) ^ 2 * dZ) * (2 * qZ) - 4 * (k : ℤ) ^ 2 * ((A : ℤ) ^ 2 + (r : ℤ)) := by ring
      _ = (B - w) * (B + w) - (B ^ 2 - w ^ 2) := by rw [← hBw_eq, ← hBpw, ← hB2_w2]
      _ = 0 := by ring
  have hdq_eq : dZ * qZ = (A : ℤ) ^ 2 + (r : ℤ) := by
    by_contra hne
    have h4k2_pos : 0 < 4 * (k : ℤ) ^ 2 := by nlinarith only [hkZ1]
    have hne' : dZ * qZ - ((A : ℤ) ^ 2 + (r : ℤ)) ≠ 0 := sub_ne_zero.mpr hne
    have hprod_ne : 4 * (k : ℤ) ^ 2 * (dZ * qZ - ((A : ℤ) ^ 2 + (r : ℤ))) ≠ 0 :=
      mul_ne_zero (ne_of_gt h4k2_pos) hne'
    exact hprod_ne hmul_Z
  have hqZ_pos : 0 < qZ := by
    have hmZ_pos : (0 : ℤ) < (A : ℤ) ^ 2 + (r : ℤ) := by
      have : (1 : ℤ) ≤ (r : ℤ) := by exact_mod_cast hr1
      nlinarith only [this]
    nlinarith only [hdZ_ge1, hdq_eq, hmZ_pos]
  set q : ℕ := qZ.toNat
  have hq_eq : (q : ℤ) = qZ := Int.toNat_of_nonneg (by omega)
  have hd_dvd : d ∣ A ^ 2 + r := by
    refine ⟨q, ?_⟩
    have hZ : ((A ^ 2 + r : ℕ) : ℤ) = ((d * q : ℕ) : ℤ) := by
      push_cast
      rw [hd_eq, hq_eq, hdq_eq]
    exact Nat.cast_injective hZ
  have hd_gt1 : 1 < d := by
    by_contra hle
    have hd1 : d = 1 := by omega
    have hdZ1 : dZ = 1 := by omega
    have hqZ_m : qZ = (A : ℤ) ^ 2 + (r : ℤ) := by rw [hdZ1, one_mul] at hdq_eq; exact hdq_eq
    have hB_eq : B = (k : ℤ) ^ 2 * dZ + qZ := by linarith [hBw_eq, hBpw]
    have hk2_ge1 : (1 : ℤ) ≤ (k : ℤ) ^ 2 := by nlinarith only [hkZ1]
    have hB_lo : (A : ℤ) ^ 2 + 2 ≤ B := by
      have hrZ1 : (1 : ℤ) ≤ (r : ℤ) := by exact_mod_cast hr1
      rw [hdZ1, mul_one, hqZ_m] at hB_eq
      linarith
    have hk_bound : 7 * (k : ℤ) ≤ (A : ℤ) := by exact_mod_cast (by omega : 7 * k ≤ A)
    have hc_bound : 4 * (c : ℤ) ≤ (A : ℤ) + 8 := by exact_mod_cast (by omega : 4 * c ≤ A + 8)
    have hB_hi : 28 * B ≤ 8 * (A : ℤ) ^ 2 + 7 * (A : ℤ) + 56 := by
      have h56 : 56 * (A : ℤ) * (k : ℤ) ≤ 8 * (A : ℤ) ^ 2 := by
        nlinarith only [hk_bound, show (0 : ℤ) ≤ (A : ℤ) by omega]
      have h28 : 28 * (c : ℤ) ≤ 7 * (A : ℤ) + 56 := by linarith
      calc
        28 * B = 56 * (A : ℤ) * (k : ℤ) + 28 * (c : ℤ) := by dsimp [B]; ring
        _ ≤ 8 * (A : ℤ) ^ 2 + 7 * (A : ℤ) + 56 := by linarith
    have hAZ8 : (8 : ℤ) ≤ (A : ℤ) := by exact_mod_cast hA
    nlinarith only [hB_lo, hB_hi, hAZ8]
  have hwc_eq : w - (c : ℤ) = 2 * (k : ℤ) * ((A : ℤ) - (k : ℤ) * dZ) := by
    have : B - w = 2 * (k : ℤ) ^ 2 * dZ := hBw_eq
    dsimp [B] at this
    linarith
  have hmid_eq : 2 * (k : ℤ) * (w - (c : ℤ)) =
      2 * (k : ℤ) ^ 2 * (2 * ((A : ℤ) - (k : ℤ) * dZ)) := by
    rw [hwc_eq]
    ring
  have hmid_lo' : -(d : ℤ) < 2 * ((A : ℤ) - (k : ℤ) * (d : ℤ)) := by
    rw [hd_eq]
    rw [hBw_eq, hmid_eq] at hmid_lo
    nlinarith
  have hmid_hi' : 2 * ((A : ℤ) - (k : ℤ) * (d : ℤ)) ≤ (d : ℤ) := by
    rw [hd_eq]
    rw [hBw_eq, hmid_eq] at hmid_hi
    nlinarith
  refine ⟨hd_gt1, hd_leA, hd_dvd, ?_, hmid_lo', hmid_hi', hk1⟩
  rw [hd_eq]
  exact hBw_eq

private lemma canonBwd_spec {A r d : ℕ}
    (hA : 8 ≤ A) (hr1 : 1 ≤ r) (hr2 : r ≤ 2 * A)
    (hd11 : 11 ≤ d) (hdA : d ≤ A) (hd_dvd : d ∣ A ^ 2 + r) :
    let p := canonBwd A r d
    p ∈ canonicalDiscriminantWitnessSet A r ∧
    2 * (A : ℤ) * (p.1 : ℤ) + (p.2.1 : ℤ) - p.2.2 = 2 * (p.1 : ℤ) ^ 2 * (d : ℤ) ∧
    -(d : ℤ) < 2 * ((A : ℤ) - (p.1 : ℤ) * (d : ℤ)) ∧
    2 * ((A : ℤ) - (p.1 : ℤ) * (d : ℤ)) ≤ (d : ℤ) ∧
    1 ≤ p.1 := by
  dsimp only [canonBwd]
  set dZ : ℤ := (d : ℤ)
  set AZ : ℤ := (A : ℤ)
  set rZ : ℤ := (r : ℤ)
  have hdZ_pos : 0 < dZ := by dsimp [dZ]; exact_mod_cast (by omega : 0 < d)
  have hrZ_pos : 0 < rZ := by dsimp [rZ]; exact_mod_cast hr1
  set rem : ℤ := AZ % dZ
  set q0 : ℤ := AZ / dZ
  have hdiv_mod : AZ = q0 * dZ + rem := by
    have h := Int.mul_ediv_add_emod AZ dZ
    dsimp [q0, rem]
    linarith
  have hrem_nn : 0 ≤ rem := Int.emod_nonneg AZ (ne_of_gt hdZ_pos)
  have hrem_lt : rem < dZ := Int.emod_lt_of_pos AZ hdZ_pos
  set kZ : ℤ := if 2 * rem ≤ dZ then q0 else q0 + 1
  set u : ℤ := if 2 * rem ≤ dZ then rem else rem - dZ
  have hA_eq : AZ = kZ * dZ + u := by
    dsimp [kZ, u]
    split_ifs <;> linarith
  have hu_lo : -dZ < 2 * u := by
    dsimp [u]
    split_ifs <;> linarith
  have hu_hi : 2 * u ≤ dZ := by
    dsimp [u]
    split_ifs <;> linarith
  have hu_abs : 2 * |u| ≤ dZ := by
    have h2u : |2 * u| ≤ dZ := abs_le.mpr ⟨by linarith, hu_hi⟩
    rw [abs_mul, abs_of_pos (by decide : (0 : ℤ) < 2)] at h2u
    exact h2u
  have hkZ1 : 1 ≤ kZ := by
    have h2kd_eq : 2 * kZ * dZ = 2 * AZ - 2 * u := by linarith [hA_eq]
    have hdAZ : dZ ≤ AZ := by dsimp [dZ, AZ]; exact_mod_cast hdA
    have hkd_pos : 0 < 2 * kZ * dZ := by linarith
    by_contra hk_le
    have : kZ ≤ 0 := by omega
    have : 2 * kZ * dZ ≤ 0 := by nlinarith
    linarith
  have hkZ_le : kZ ≤ ((A / 7 : ℕ) : ℤ) := by
    by_contra hk_gt
    have hk_ge : ((A / 7 : ℕ) : ℤ) + 1 ≤ kZ := by omega
    have h7k : AZ + 1 ≤ 7 * kZ := by dsimp [AZ]; omega
    have h2kd : 2 * kZ * dZ ≤ 2 * AZ + dZ := by linarith [hA_eq, hu_lo]
    have h14kd : 14 * kZ * dZ ≤ 14 * AZ + 7 * dZ := by linarith
    have hd11Z : (11 : ℤ) ≤ dZ := by dsimp [dZ]; exact_mod_cast hd11
    have hdAZ : dZ ≤ AZ := by dsimp [dZ, AZ]; exact_mod_cast hdA
    have hquad1 : 0 ≤ (dZ - 11) * (AZ - dZ) := mul_nonneg (by linarith) (by linarith)
    nlinarith
  set k : ℕ := kZ.toNat
  have hk_eq : (k : ℤ) = kZ := Int.toNat_of_nonneg (by omega)
  have hk1 : 1 ≤ k := by omega
  have hk_le : k ≤ A / 7 := by omega
  have hA_eq' : AZ = (k : ℤ) * dZ + u := by rw [hk_eq]; exact hA_eq
  obtain ⟨q, hq⟩ := hd_dvd
  have hAq_Z : AZ ^ 2 + rZ = dZ * (q : ℤ) := by
    dsimp [AZ, rZ, dZ]
    exact_mod_cast hq
  have hdvd_ur : dZ ∣ u ^ 2 + rZ := by
    refine ⟨(q : ℤ) - ((k : ℤ) ^ 2 * dZ + 2 * (k : ℤ) * u), ?_⟩
    have hsq : AZ ^ 2 = ((k : ℤ) * dZ + u) ^ 2 := by rw [hA_eq']
    linarith
  set cZ : ℤ := (u ^ 2 + rZ) / dZ
  have hcZ_mul : dZ * cZ = u ^ 2 + rZ := Int.mul_ediv_cancel' hdvd_ur
  have hcZ_pos : 1 ≤ cZ := by
    have hur : 1 ≤ u ^ 2 + rZ := by nlinarith [sq_nonneg u]
    by_contra hc_le
    have : cZ ≤ 0 := by omega
    nlinarith
  set c : ℕ := cZ.toNat
  have hc_eq : (c : ℤ) = cZ := Int.toNat_of_nonneg (by omega)
  have hc1 : 1 ≤ c := by omega
  have hc_le : c ≤ A / 4 + 2 := by
    have h4_Z : 4 * dZ * cZ ≤ dZ ^ 2 + 4 * rZ := by
      have hu2 : 4 * u ^ 2 ≤ dZ ^ 2 := by
        have h1 : (2 * |u|) ^ 2 ≤ dZ ^ 2 := by nlinarith [abs_nonneg u]
        rw [mul_pow, sq_abs] at h1
        linarith
      nlinarith
    have hd8Z : 8 ≤ dZ := by dsimp [dZ]; exact_mod_cast (by omega : 8 ≤ d)
    have hdAZ : dZ ≤ AZ := by dsimp [dZ, AZ]; exact_mod_cast hdA
    have hr2Z : rZ ≤ 2 * AZ := by dsimp [rZ, AZ]; exact_mod_cast hr2
    have hquad : 0 ≤ (dZ - 8) * (AZ - dZ) := mul_nonneg (by omega) (by omega)
    have h4dc_le : 4 * dZ * cZ ≤ dZ * (AZ + 8) := by
      calc
        4 * dZ * cZ ≤ dZ ^ 2 + 4 * rZ := h4_Z
        _ ≤ dZ ^ 2 + 8 * AZ := by linarith only [hr2Z]
        _ = dZ * (AZ + 8) - (dZ - 8) * (AZ - dZ) := by ring
        _ ≤ dZ * (AZ + 8) := by linarith only [hquad]
    have h4c_le : 4 * cZ ≤ AZ + 8 := by nlinarith only [hdZ_pos, h4dc_le]
    dsimp [AZ] at h4c_le
    omega
  set w : ℤ := 2 * (k : ℤ) * u + (c : ℤ)
  set B : ℤ := 2 * AZ * (k : ℤ) + (c : ℤ)
  have hBw_eq : B - w = 2 * (k : ℤ) ^ 2 * dZ := by
    dsimp [B, w]
    rw [hA_eq']
    ring
  have hr_eq : rZ = (c : ℤ) * dZ - u ^ 2 := by
    rw [hc_eq]
    linarith [hcZ_mul]
  have hsq : B ^ 2 - 4 * (k : ℤ) ^ 2 * (AZ ^ 2 + rZ) = w ^ 2 := by
    dsimp [B, w]
    rw [hA_eq', hr_eq]
    ring
  have hBw_pos : 0 < B - w := by
    rw [hBw_eq]
    have hkZ1' : (1 : ℤ) ≤ (k : ℤ) := by exact_mod_cast hk1
    nlinarith only [hkZ1', hdZ_pos]
  have hBw_le : B - w ≤ 2 * (k : ℤ) ^ 2 * AZ := by
    rw [hBw_eq]
    have hdAZ : dZ ≤ AZ := by dsimp [dZ, AZ]; exact_mod_cast hdA
    have hk2_nn : (0 : ℤ) ≤ 2 * (k : ℤ) ^ 2 := by positivity
    nlinarith only [hk2_nn, hdAZ]
  have hdvd_Bw : (2 * (k : ℤ) ^ 2) ∣ (B - w) := ⟨dZ, hBw_eq⟩
  have hmid_eq : 2 * (k : ℤ) * (w - (c : ℤ)) = 2 * (k : ℤ) ^ 2 * (2 * u) := by
    dsimp [w]
    ring
  have hmid_lo : -(B - w) < 2 * (k : ℤ) * (w - (c : ℤ)) := by
    rw [hBw_eq, hmid_eq]
    have hk2_pos : (0 : ℤ) < 2 * (k : ℤ) ^ 2 := by
      have hkZ1' : (1 : ℤ) ≤ (k : ℤ) := by exact_mod_cast hk1
      nlinarith only [hkZ1']
    nlinarith only [hk2_pos, hu_lo]
  have hmid_hi : 2 * (k : ℤ) * (w - (c : ℤ)) ≤ B - w := by
    rw [hBw_eq, hmid_eq]
    have hk2_pos : (0 : ℤ) < 2 * (k : ℤ) ^ 2 := by
      have hkZ1' : (1 : ℤ) ≤ (k : ℤ) := by exact_mod_cast hk1
      nlinarith only [hkZ1']
    nlinarith only [hk2_pos, hu_hi]
  have hw_box : -((2 * AZ * ((A / 7 : ℕ) : ℤ)) + ((A / 4 + 2 : ℕ) : ℤ)) ≤ w ∧
      w ≤ 2 * AZ * ((A / 7 : ℕ) : ℤ) + ((A / 4 + 2 : ℕ) : ℤ) := by
    have hB_nonneg : 0 ≤ B := by
      dsimp [B, AZ]
      positivity
    have hw2_lt : w ^ 2 < B ^ 2 := by
      have hpos : 0 < 4 * (k : ℤ) ^ 2 * (AZ ^ 2 + rZ) := by
        have hkZ1' : (1 : ℤ) ≤ (k : ℤ) := by exact_mod_cast hk1
        nlinarith only [hkZ1', hrZ_pos, show (0 : ℤ) ≤ AZ ^ 2 by positivity]
      linarith only [hsq, hpos]
    have hw_abs : -B ≤ w ∧ w ≤ B := by
      constructor <;> nlinarith only [hB_nonneg, hw2_lt]
    have hB_le : B ≤ 2 * AZ * ((A / 7 : ℕ) : ℤ) + ((A / 4 + 2 : ℕ) : ℤ) := by
      have hkZ_le' : (k : ℤ) ≤ ((A / 7 : ℕ) : ℤ) := by exact_mod_cast hk_le
      have hcZ_le' : (c : ℤ) ≤ ((A / 4 + 2 : ℕ) : ℤ) := by exact_mod_cast hc_le
      have h2AZ_nn : 0 ≤ 2 * AZ := by dsimp [AZ]; positivity
      exact add_le_add (mul_le_mul_of_nonneg_left hkZ_le' h2AZ_nn) hcZ_le'
    constructor <;> linarith only [hw_abs.1, hw_abs.2, hB_le]
  have hmem : (k, c, w) ∈ canonicalDiscriminantWitnessSet A r := by
    rw [canonicalDiscriminantWitnessSet, Finset.mem_filter, Finset.mem_product,
      Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc, Finset.mem_Icc]
    refine ⟨⟨⟨hk1, hk_le⟩, ⟨⟨hc1, hc_le⟩, hw_box⟩⟩,
      hsq, hBw_pos, hBw_le, hdvd_Bw, hmid_lo, hmid_hi⟩
  refine ⟨hmem, hBw_eq, ?_, ?_, hk1⟩
  · have : AZ - (k : ℤ) * dZ = u := by linarith [hA_eq']
    rw [this]
    exact hu_lo
  · have : AZ - (k : ℤ) * dZ = u := by linarith [hA_eq']
    rw [this]
    exact hu_hi

private lemma two_mul_card_small_divisors_add_two_eq {A r : ℕ}
    (hA : 8 ≤ A) (hr1 : 1 ≤ r) (hr2 : r ≤ 2 * A) :
    2 * ((A ^ 2 + r).divisors.filter (fun d ↦ 1 < d ∧ d ≤ A)).card + 2 =
      (A ^ 2 + r).divisors.card := by
  set m : ℕ := A ^ 2 + r
  have hm_ne0 : m ≠ 0 := by dsimp [m]; omega
  set D_small := m.divisors.filter (fun d ↦ 1 < d ∧ d ≤ A)
  set S_le := m.divisors.filter (fun d ↦ d ≤ A)
  set S_gt := m.divisors.filter (fun d ↦ A < d)
  have hpart : S_le.card + S_gt.card = m.divisors.card := by
    have hgt_eq : m.divisors.filter (fun d ↦ ¬ (d ≤ A)) = S_gt := by
      ext d
      simp [S_gt]
    rw [← hgt_eq]
    exact Finset.card_filter_add_card_filter_not (s := m.divisors) (fun d ↦ d ≤ A)
  have hS_le_ins : S_le = insert 1 D_small := by
    ext d
    simp only [S_le, D_small, Finset.mem_insert, Finset.mem_filter, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨hd_dvd, _⟩, hd_leA⟩
      have hd_pos : 1 ≤ d := by
        by_contra h0
        have hd0 : d = 0 := by omega
        subst hd0
        exact hm_ne0 (zero_dvd_iff.mp hd_dvd)
      rcases eq_or_lt_of_le hd_pos with rfl | hgt1
      · exact Or.inl rfl
      · exact Or.inr ⟨⟨hd_dvd, hm_ne0⟩, hgt1, hd_leA⟩
    · rintro (rfl | ⟨⟨hd_dvd, _⟩, _, hd_leA⟩)
      · exact ⟨⟨one_dvd m, hm_ne0⟩, by omega⟩
      · exact ⟨⟨hd_dvd, hm_ne0⟩, hd_leA⟩
  have h1_notMem : 1 ∉ D_small := by simp [D_small]
  have hS_le_card : S_le.card = D_small.card + 1 := by
    rw [hS_le_ins, Finset.card_insert_of_notMem h1_notMem]
  have hS_eq : S_le.card = S_gt.card := by
    refine Finset.card_nbij' (fun d ↦ m / d) (fun d ↦ m / d) ?_ ?_ ?_ ?_
    · intro d hd
      simp only [S_le, Finset.mem_coe, Finset.mem_filter, Nat.mem_divisors] at hd
      rcases hd with ⟨⟨hd_dvd, _⟩, hd_leA⟩
      simp only [S_gt, Finset.mem_coe, Finset.mem_filter, Nat.mem_divisors]
      refine ⟨⟨Nat.div_dvd_of_dvd hd_dvd, hm_ne0⟩, ?_⟩
      by_contra hnot
      have hdiv_le : m / d ≤ A := Nat.le_of_not_lt hnot
      have hmul : d * (m / d) = m := Nat.mul_div_cancel' hd_dvd
      have hm_le : m ≤ A ^ 2 := by nlinarith
      dsimp [m] at hm_le
      omega
    · intro d hd
      simp only [S_gt, Finset.mem_coe, Finset.mem_filter, Nat.mem_divisors] at hd
      rcases hd with ⟨⟨hd_dvd, _⟩, hd_gtA⟩
      simp only [S_le, Finset.mem_coe, Finset.mem_filter, Nat.mem_divisors]
      refine ⟨⟨Nat.div_dvd_of_dvd hd_dvd, hm_ne0⟩, ?_⟩
      by_contra hnot
      have hdiv_gt : A < m / d := Nat.lt_of_not_le hnot
      have hmul : d * (m / d) = m := Nat.mul_div_cancel' hd_dvd
      have hm_ge : (A + 1) ^ 2 ≤ m := by nlinarith
      dsimp [m] at hm_ge
      nlinarith
    · intro d hd
      simp only [S_le, Finset.mem_coe, Finset.mem_filter, Nat.mem_divisors] at hd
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

/-- **T109.3 (Exact Division-Free `2 * |W_canon(A, r)| + 2 = τ(A^2 + r)` Bijection)**:
For `8 ≤ A` and `1 ≤ r ≤ 2 * A` with `gcd(A^2 + r, 210) = 1`, `canonicalDiscriminantWitnessSet A r` is in
exact `1`-to-`1` bijection with `{d ∣ A^2 + r : 1 < d ≤ A}`, yielding `2 * |W_canon(A, r)| + 2 = τ(A^2 + r)`
(`0` witnesses on primes, `1` witness on `100%` of semiprimes). -/
theorem two_mul_card_canonicalDiscriminantWitnessSet_add_two_eq {A r : ℕ}
    (hA : 8 ≤ A) (hr1 : 1 ≤ r) (hr2 : r ≤ 2 * A)
    (h2 : ¬ (2 ∣ A ^ 2 + r)) (h3 : ¬ (3 ∣ A ^ 2 + r))
    (h5 : ¬ (5 ∣ A ^ 2 + r)) (h7 : ¬ (7 ∣ A ^ 2 + r)) :
    2 * (canonicalDiscriminantWitnessSet A r).card + 2 = (A ^ 2 + r).divisors.card := by
  set D_small := (A ^ 2 + r).divisors.filter (fun d ↦ 1 < d ∧ d ≤ A)
  have h11_of_dvd : ∀ {d : ℕ}, 1 < d → d ∣ A ^ 2 + r → 11 ≤ d := by
    intro d hd1 hd_dvd
    have hmf_prime : Nat.Prime d.minFac := Nat.minFac_prime (by omega)
    have hmf_dvd : d.minFac ∣ A ^ 2 + r := dvd_trans (Nat.minFac_dvd d) hd_dvd
    have hmf_le : d.minFac ≤ d := Nat.minFac_le (by omega)
    have hmf11 : 11 ≤ d.minFac := by
      by_contra hlt
      have hmf_lt : d.minFac < 11 := Nat.lt_of_not_le hlt
      have hm2 : d.minFac ≠ 2 := fun heq ↦ h2 (heq ▸ hmf_dvd)
      have hm3 : d.minFac ≠ 3 := fun heq ↦ h3 (heq ▸ hmf_dvd)
      have hm5 : d.minFac ≠ 5 := fun heq ↦ h5 (heq ▸ hmf_dvd)
      have hm7 : d.minFac ≠ 7 := fun heq ↦ h7 (heq ▸ hmf_dvd)
      set q := d.minFac
      interval_cases q <;> norm_num at hmf_prime <;> omega
    omega
  have hcard_bij : (canonicalDiscriminantWitnessSet A r).card = D_small.card := by
    refine Finset.card_nbij' (canonFwd A) (canonBwd A r) ?_ ?_ ?_ ?_
    · intro p hp
      rcases p with ⟨k, c, w⟩
      obtain ⟨hd1, hdA, hd_dvd, _⟩ := canonFwd_spec hA hr1 hp
      simp only [D_small, Finset.mem_coe, Finset.mem_filter, Nat.mem_divisors]
      exact ⟨⟨hd_dvd, by omega⟩, hd1, hdA⟩
    · intro d hd
      simp only [D_small, Finset.mem_coe, Finset.mem_filter, Nat.mem_divisors] at hd
      rcases hd with ⟨⟨hd_dvd, _⟩, hd1, hdA⟩
      have hd11 : 11 ≤ d := h11_of_dvd hd1 hd_dvd
      exact (canonBwd_spec hA hr1 hr2 hd11 hdA hd_dvd).1
    · intro p hp
      rcases p with ⟨k, c, w⟩
      obtain ⟨hd1, hdA, hd_dvd, hBw, hk_lo, hk_hi, hk1⟩ := canonFwd_spec hA hr1 hp
      set d := canonFwd A (k, c, w)
      have hd11 : 11 ≤ d := h11_of_dvd hd1 hd_dvd
      obtain ⟨hp', hBw', hk'_lo, hk'_hi, hk'1⟩ := canonBwd_spec hA hr1 hr2 hd11 hdA hd_dvd
      set p' := canonBwd A r d
      have hk_eq : p'.1 = k := by
        have hdZ_pos : (0 : ℤ) < (d : ℤ) := by exact_mod_cast (by omega : 0 < d)
        have hdiff_lo : -(2 * (d : ℤ)) < 2 * ((p'.1 : ℤ) - (k : ℤ)) * (d : ℤ) := by linarith
        have hdiff_hi : 2 * ((p'.1 : ℤ) - (k : ℤ)) * (d : ℤ) < 2 * (d : ℤ) := by linarith
        by_contra hne
        have hneZ : (p'.1 : ℤ) ≠ (k : ℤ) := by exact_mod_cast hne
        rcases lt_or_gt_of_ne hneZ with hlt | hgt
        · have : (p'.1 : ℤ) - (k : ℤ) ≤ -1 := by omega
          nlinarith
        · have : 1 ≤ (p'.1 : ℤ) - (k : ℤ) := by omega
          nlinarith
      have hsq : (2 * (A : ℤ) * (k : ℤ) + (c : ℤ)) ^ 2 -
          4 * (k : ℤ) ^ 2 * ((A : ℤ) ^ 2 + (r : ℤ)) = w ^ 2 := by
        rw [Finset.mem_coe, canonicalDiscriminantWitnessSet, Finset.mem_filter] at hp
        exact hp.2.1
      have hsq' : (2 * (A : ℤ) * (p'.1 : ℤ) + (p'.2.1 : ℤ)) ^ 2 -
          4 * (p'.1 : ℤ) ^ 2 * ((A : ℤ) ^ 2 + (r : ℤ)) = p'.2.2 ^ 2 := by
        rw [canonicalDiscriminantWitnessSet, Finset.mem_filter] at hp'
        exact hp'.2.1
      set B : ℤ := 2 * (A : ℤ) * (k : ℤ) + (c : ℤ)
      set B' : ℤ := 2 * (A : ℤ) * (p'.1 : ℤ) + (p'.2.1 : ℤ)
      have hB_diff_eq : B' - p'.2.2 = B - w := by
        dsimp [B, B']
        rw [hBw', hk_eq, hBw]
      have hBw_pos : 0 < B - w := by
        have hkZ1 : (1 : ℤ) ≤ (k : ℤ) := by exact_mod_cast hk1
        have hdZ1 : (1 : ℤ) < (d : ℤ) := by exact_mod_cast hd1
        dsimp [B]
        rw [hBw]
        nlinarith
      have hmul_eq : (B - w) * (B' + p'.2.2 - (B + w)) = 0 := by
        calc
          (B - w) * (B' + p'.2.2 - (B + w))
            = (B' - p'.2.2) * (B' + p'.2.2) - (B - w) * (B + w) := by rw [hB_diff_eq]; ring
          _ = (B' ^ 2 - p'.2.2 ^ 2) - (B ^ 2 - w ^ 2) := by ring
          _ = (4 * (p'.1 : ℤ) ^ 2 * ((A : ℤ) ^ 2 + (r : ℤ))) -
              (4 * (k : ℤ) ^ 2 * ((A : ℤ) ^ 2 + (r : ℤ))) := by
            dsimp [B', B]
            rw [← hsq', ← hsq]
            ring
          _ = 0 := by rw [hk_eq]; ring
      have hB_sum_eq : B' + p'.2.2 = B + w := by nlinarith
      have hw_eq : p'.2.2 = w := by linarith
      have hc_eq : p'.2.1 = c := by
        have hB_eq : B' = B := by linarith
        dsimp [B', B] at hB_eq
        rw [hk_eq] at hB_eq
        omega
      exact Prod.ext hk_eq (Prod.ext hc_eq hw_eq)
    · intro d hd
      simp only [D_small, Finset.mem_coe, Finset.mem_filter, Nat.mem_divisors] at hd
      rcases hd with ⟨⟨hd_dvd, _⟩, hd1, hdA⟩
      have hd11 : 11 ≤ d := h11_of_dvd hd1 hd_dvd
      obtain ⟨_, hBw', _, _, hk'1⟩ := canonBwd_spec hA hr1 hr2 hd11 hdA hd_dvd
      dsimp [canonFwd]
      rw [hBw']
      have h2k2_ne : (2 * ((canonBwd A r d).1 : ℤ) ^ 2) ≠ 0 := by
        have : (1 : ℤ) ≤ ((canonBwd A r d).1 : ℤ) := by exact_mod_cast hk'1
        positivity
      rw [Int.mul_ediv_cancel_left (d : ℤ) h2k2_ne, Int.toNat_natCast]
  rw [hcard_bij]
  exact two_mul_card_small_divisors_add_two_eq hA hr1 hr2

end Andrica
