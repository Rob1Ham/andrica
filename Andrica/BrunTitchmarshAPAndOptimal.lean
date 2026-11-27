import Andrica.BrunTitchmarsh

/-!
# Task `T88` — Optimal `N - 1 + Q^2` Large-Sieve Brun–Titchmarsh & Arithmetic-Progression Brun–Titchmarsh

Isolated Neon proof task (`Andrica/Tasks/T88_BrunTitchmarshAPAndOptimal.lean`).
Read `Andrica/BrunTitchmarsh.lean` (`farey_separation`, `card_primes_Ioc_gt_le_of_largeSieve`),
`Andrica/Vendor/LargeSieveMV.lean` (`large_sieve_opt`), `Andrica/Vendor/Montgomery.lean` (`montgomery_ineq`),
and `Andrica/Vendor/SumMuSqPhi.lean` (`log_le_sum_coprime`) first!

Upgrades `Andrica/BrunTitchmarsh.lean` (`T76`) in two directions using our verified `Andrica.Vendor` engine:
1. `card_primes_Ioc_gt_le_of_largeSieve_opt`: Replaces `large_sieve_uniform` (`N + Q^2`) with Selberg /
   Montgomery–Vaughan dilated `large_sieve_opt` (`N - 1 + Q^2`) for all `1 ≤ N, 2 ≤ Q`!
2. `card_primes_modEq_Ioc_gt_le_of_largeSieve`: **Unconditional Montgomery–Vaughan Brun–Titchmarsh in
   Arithmetic Progressions `p ≡ a [MOD q]`**: for any `q ≥ 1`, `a : ℕ`, `M, N : ℕ`, and `Q ≥ 2`, the
   number of primes `p ∈ Finset.Ioc (q * M + a) (q * (M + N) + a)` with `p ≡ a [MOD q]` and `max q Q < p`
   is at most `((N : ℝ) + (Q : ℝ) ^ 2) / (((Nat.totient q : ℝ) / (q : ℝ)) * Real.log (Q : ℝ))`!

Hint for `T88.2`:
- Every `p ∈ S_AP := (Finset.Ioc (q * M + a) (q * (M + N) + a)).filter (fun p ↦ p ≡ a [MOD q] ∧ p.Prime ∧ max q Q < p)`
  has the form `p = q * n + a` for a unique `n ∈ Finset.Ioc M (M + N)`!
- Set `R_set := (Finset.Icc 1 Q).filter (fun r ↦ Squarefree r ∧ Nat.Coprime r q)`.
- For each `r ∈ R_set` and `b` coprime to `r`:
  * Since `p > max q Q ≥ r` and `p` is prime, `Nat.Coprime p r` (`Nat.coprime_of_lt_prime`).
  * `montgomery_ineq` on `S_AP` at `α = 0` gives `(S_AP.card : ℝ) ^ 2 / φ(r) ≤ ∑_{b coprime r} ‖∑_{p ∈ S_AP} e ((b / r) * p)‖ ^ 2`.
  * Rewrite `p = q * n + a`: `e ((b / r) * (q * n + a)) = e ((b / r) * a) * e (((b * q % r : ℕ) / r) * n)` (using `e_add`, `norm_e`, `e_int`!).
  * Since `Nat.Coprime r q`, the map `b ↦ (b * q) % r` is a bijection on `(Finset.range r).filter r.Coprime`!
    (Even simpler: `((b * q) % r : ℝ) / r` is a reduced Farey fraction with denominator `r ≤ Q` because `Nat.Coprime r ((b * q) % r)`, and if `(r₁, (b₁ * q) % r₁) = (r₂, (b₂ * q) % r₂)` then `r₁ = r₂ = r` and `b₁ * q ≡ b₂ * q [MOD r]`, so `Nat.Coprime r q` cancels `q` to give `b₁ = b₂`! Thus `farey_separation` applies directly to `α' ⟨r, b⟩ := (((b * q) % r : ℕ) : ℝ) / r` on `Ioc M (M + N)`!!)
- Sum over `r ∈ R_set`, apply `Andrica.Vendor.Prelim.log_le_sum_coprime hq (R := (Q : ℝ))` on the left and
  `large_sieve_uniform` on `Ioc M (M + N)` on the right!

Do NOT edit any other file. Keep every `theorem` signature below byte-for-byte identical.
No `sorry`, no `axiom`, no `native_decide`.
-/

namespace Andrica

open Finset Complex
open Andrica.Vendor

/-- **T88.1 (Optimal `N - 1 + Q^2` Large-Sieve Short-Interval Brun–Titchmarsh)**:
For all `M, N, Q : ℕ` with `1 ≤ N` and `2 ≤ Q`, the number of primes `> Q` in `(M, M + N]` is at most
`((N : ℝ) - 1 + (Q : ℝ) ^ 2) / Real.log Q`. -/
theorem card_primes_Ioc_gt_le_of_largeSieve_opt (M N Q : ℕ) (hN : 1 ≤ N) (hQ : 2 ≤ Q) :
    (((Finset.Ioc M (M + N)).filter (fun p ↦ p.Prime ∧ Q < p)).card : ℝ) ≤
      ((N : ℝ) - 1 + (Q : ℝ) ^ 2) / Real.log (Q : ℝ) := by
  set S := (Finset.Ioc M (M + N)).filter (fun p ↦ p.Prime ∧ Q < p)
  have hQ1 : 1 ≤ Q := by omega
  have hlogQ : 0 < Real.log (Q : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < Q))
  have hNR : (1 : ℝ) ≤ N := by exact_mod_cast hN
  rcases Nat.eq_zero_or_pos S.card with hS0 | hSpos
  · rw [hS0, Nat.cast_zero]
    exact div_nonneg (by linarith [sq_nonneg (Q : ℝ)]) hlogQ.le
  have hSposR : (0 : ℝ) < S.card := by exact_mod_cast hSpos
  set R_set := (Icc 1 Q).filter Squarefree
  have hmont : ∀ r ∈ R_set,
      (S.card : ℝ) ^ 2 * (1 / (Nat.totient r : ℝ)) ≤
        ∑ b ∈ (range r).filter r.Coprime,
          ‖∑ n ∈ S, (1 : ℂ) * e (((b : ℝ) / r) * n)‖ ^ 2 := by
    intro r hr
    have hr_mem := mem_filter.1 hr
    have ⟨hr1, hrQ⟩ := mem_Icc.1 hr_mem.1
    have hcop : ∀ p ∈ S, Nat.Coprime p r := by
      intro p hp
      have ⟨hp_prime, hQp⟩ := (mem_filter.1 hp).2
      exact Nat.coprime_of_lt_prime (by omega) (by omega) hp_prime
    have hm := montgomery_ineq hr_mem.2 S (fun _ ↦ (1 : ℂ)) hcop 0
    have hLHS : ‖∑ n ∈ S, (1 : ℂ) * e (0 * n)‖ ^ 2 = (S.card : ℝ) ^ 2 := by
      have : ∑ n ∈ S, (1 : ℂ) * e (0 * n) = (S.card : ℂ) := by
        simp [e_zero]
      rw [this, Complex.norm_natCast]
    rw [hLHS] at hm
    have hm' : (S.card : ℝ) ^ 2 ≤ (Nat.totient r : ℝ) *
        ∑ b ∈ (range r).filter r.Coprime, ‖∑ n ∈ S, (1 : ℂ) * e (((b : ℝ) / r) * n)‖ ^ 2 := by
      simpa only [zero_add] using hm
    have hφ : (0 : ℝ) < Nat.totient r := by
      exact_mod_cast Nat.totient_pos.2 (by omega)
    rw [one_div, ← div_eq_mul_inv, div_le_iff₀' hφ]
    exact hm'
  have hsum_mont :
      (S.card : ℝ) ^ 2 * ∑ r ∈ R_set, (1 / (Nat.totient r : ℝ)) ≤
        ∑ r ∈ R_set, ∑ b ∈ (range r).filter r.Coprime,
          ‖∑ n ∈ S, (1 : ℂ) * e (((b : ℝ) / r) * n)‖ ^ 2 := by
    rw [mul_sum]
    exact sum_le_sum hmont
  have hlog_bound : Real.log (Q : ℝ) ≤ ∑ r ∈ R_set, (1 / (Nat.totient r : ℝ)) := by
    have h1 := Andrica.Vendor.Prelim.log_le_sum_coprime (q := 1) (by omega) (R := (Q : ℝ))
      (by positivity)
    simp only [Nat.totient_one, Nat.cast_one, div_one, one_mul, Nat.floor_natCast] at h1
    refine h1.trans (le_of_eq (sum_congr ?_ fun _ _ ↦ rfl))
    ext r
    simp [R_set]
  have hLHS_le : (S.card : ℝ) ^ 2 * Real.log (Q : ℝ) ≤
      (S.card : ℝ) ^ 2 * ∑ r ∈ R_set, (1 / (Nat.totient r : ℝ)) :=
    mul_le_mul_of_nonneg_left hlog_bound (sq_nonneg _)
  set s : Finset (Σ _ : ℕ, ℕ) := R_set.sigma (fun r ↦ (range r).filter r.Coprime)
  set α : (Σ _ : ℕ, ℕ) → ℝ := fun p ↦ (p.2 : ℝ) / p.1
  set a : ℕ → ℂ := fun n ↦ if n ∈ S then 1 else 0
  have ha_sum : ∀ t : ℝ,
      ∑ n ∈ S, (1 : ℂ) * e (t * n) = ∑ n ∈ Ioc M (M + N), a n * e (t * n) := by
    intro t
    have hsub : S ⊆ Ioc M (M + N) := filter_subset _ _
    simp only [a, ite_mul, zero_mul, ← sum_filter, filter_mem_eq_inter, inter_eq_right.2 hsub]
  have ha_norm : ∑ n ∈ Ioc M (M + N), ‖a n‖ ^ 2 = (S.card : ℝ) := by
    have hsub : S ⊆ Ioc M (M + N) := filter_subset _ _
    have hpt : ∀ n : ℕ, ‖a n‖ ^ 2 = if n ∈ S then (1 : ℝ) else 0 := by
      intro n
      simp only [a]
      split_ifs <;> simp
    simp_rw [hpt, ← sum_filter, filter_mem_eq_inter, inter_eq_right.2 hsub, sum_const,
      nsmul_eq_mul, mul_one]
  have hRHS_eq :
      ∑ r ∈ R_set, ∑ b ∈ (range r).filter r.Coprime,
        ‖∑ n ∈ S, (1 : ℂ) * e (((b : ℝ) / r) * n)‖ ^ 2 =
      ∑ p ∈ s, ‖∑ n ∈ Ioc M (M + N), a n * e (α p * n)‖ ^ 2 := by
    rw [sum_sigma']
    refine sum_congr rfl fun p _ ↦ ?_
    rw [ha_sum]
  have hδ : (0 : ℝ) < 1 / (Q : ℝ) ^ 2 := by positivity
  have hδ1 : (1 : ℝ) / (Q : ℝ) ^ 2 ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact_mod_cast (by nlinarith : 1 ≤ Q ^ 2)
  have hsep : ∀ p ∈ s, ∀ q ∈ s, p ≠ q →
      (1 : ℝ) / (Q : ℝ) ^ 2 ≤ |(α p - α q) - round (α p - α q)| := by
    intro ⟨r₁, b₁⟩ hp ⟨r₂, b₂⟩ hq hpq
    simp only [s, mem_sigma, R_set, mem_filter, mem_Icc, mem_range] at hp hq
    have hne : (r₁, b₁) ≠ (r₂, b₂) := by
      intro h
      apply hpq
      cases h
      rfl
    exact farey_separation hQ1 hp.1.1.1 hp.1.1.2 hp.2.1 hp.2.2
      hq.1.1.1 hq.1.1.2 hq.2.1 hq.2.2 hne
  have hLS := Andrica.Vendor.Prelim.LS.large_sieve_opt s α hδ hδ1 hsep M N a
  rw [ha_norm, one_div, inv_inv] at hLS
  have hcomb : (S.card : ℝ) ^ 2 * Real.log (Q : ℝ) ≤
      ((N : ℝ) - 1 + (Q : ℝ) ^ 2) * (S.card : ℝ) :=
    hLHS_le.trans (hsum_mont.trans (hRHS_eq ▸ hLS))
  have hcomb' : (S.card : ℝ) * Real.log (Q : ℝ) ≤ (N : ℝ) - 1 + (Q : ℝ) ^ 2 := by
    have : (S.card : ℝ) * ((S.card : ℝ) * Real.log (Q : ℝ)) ≤
        (S.card : ℝ) * ((N : ℝ) - 1 + (Q : ℝ) ^ 2) := by
      linarith [show (S.card : ℝ) ^ 2 * Real.log (Q : ℝ) =
          (S.card : ℝ) * ((S.card : ℝ) * Real.log (Q : ℝ)) by ring,
        show ((N : ℝ) - 1 + (Q : ℝ) ^ 2) * (S.card : ℝ) =
          (S.card : ℝ) * ((N : ℝ) - 1 + (Q : ℝ) ^ 2) by ring]
    exact le_of_mul_le_mul_left this hSposR
  exact (le_div_iff₀ hlogQ).2 hcomb'

/-- **T88.2 (Montgomery–Vaughan Arithmetic-Progression Brun–Titchmarsh via Large Sieve)**:
For any modulus `q ≥ 1`, residue `a : ℕ`, `M, N : ℕ`, and `Q ≥ 2`, the number of primes `p > max q Q`
in `(q * M + a, q * (M + N) + a]` congruent to `a` mod `q` is at most
`((N : ℝ) + (Q : ℝ) ^ 2) / (((Nat.totient q : ℝ) / (q : ℝ)) * Real.log (Q : ℝ))`. -/
theorem card_primes_modEq_Ioc_gt_le_of_largeSieve (q a M N Q : ℕ) (hq : 1 ≤ q) (hQ : 2 ≤ Q) :
    (((Finset.Ioc (q * M + a) (q * (M + N) + a)).filter
        (fun p ↦ p ≡ a [MOD q] ∧ p.Prime ∧ max q Q < p)).card : ℝ) ≤
      ((N : ℝ) + (Q : ℝ) ^ 2) /
        (((Nat.totient q : ℝ) / (q : ℝ)) * Real.log (Q : ℝ)) := by
  set S_AP := (Finset.Ioc (q * M + a) (q * (M + N) + a)).filter
    (fun p ↦ p ≡ a [MOD q] ∧ p.Prime ∧ max q Q < p)
  have hQ1 : 1 ≤ Q := by omega
  have hlogQ : 0 < Real.log (Q : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < Q))
  have hφq : (0 : ℝ) < Nat.totient q := by exact_mod_cast Nat.totient_pos.2 hq
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hdenom_pos : 0 < ((Nat.totient q : ℝ) / (q : ℝ)) * Real.log (Q : ℝ) := by positivity
  rcases Nat.eq_zero_or_pos S_AP.card with hS0 | hSpos
  · rw [hS0, Nat.cast_zero]
    positivity
  have hSposR : (0 : ℝ) < S_AP.card := by exact_mod_cast hSpos
  set I_idx := (Finset.Ioc M (M + N)).filter (fun n ↦ (q * n + a) ∈ S_AP)
  have hinj : Function.Injective (fun n : ℕ ↦ q * n + a) := by
    intro n₁ n₂ h
    dsimp only at h
    exact Nat.eq_of_mul_eq_mul_left hq (by omega)
  have hS_img : S_AP = I_idx.image (fun n ↦ q * n + a) := by
    ext p
    simp only [mem_image, I_idx, mem_filter, mem_Ioc]
    constructor
    · intro hp
      have hp_mem := (mem_filter.1 hp)
      have ⟨hp1, hp2⟩ := mem_Ioc.1 hp_mem.1
      have hmod := hp_mem.2.1
      obtain ⟨n, hn⟩ := hmod.symm.dvd'
      have hpa : a ≤ p := by omega
      have hpn : p = q * n + a := by omega
      have hMn : M < n := (Nat.mul_lt_mul_left hq).1 (by omega)
      have hnMN : n ≤ M + N := (Nat.mul_le_mul_left_iff hq).1 (by omega)
      exact ⟨n, ⟨⟨hMn, hnMN⟩, hpn ▸ hp⟩, hpn.symm⟩
    · rintro ⟨n, ⟨_, hnS⟩, rfl⟩
      exact hnS
  have hcard_eq : I_idx.card = S_AP.card := by
    rw [hS_img, card_image_of_injective _ hinj]
  set R_set := (Icc 1 Q).filter (fun r ↦ Squarefree r ∧ Nat.Coprime r q)
  have hmont : ∀ r ∈ R_set,
      (S_AP.card : ℝ) ^ 2 * (1 / (Nat.totient r : ℝ)) ≤
        ∑ b ∈ (range r).filter r.Coprime,
          ‖∑ p ∈ S_AP, (1 : ℂ) * e (((b : ℝ) / r) * p)‖ ^ 2 := by
    intro r hr
    have hr_mem := mem_filter.1 hr
    have ⟨hr1, hrQ⟩ := mem_Icc.1 hr_mem.1
    have hcop : ∀ p ∈ S_AP, Nat.Coprime p r := by
      intro p hp
      have ⟨_, hp_prime, hmax_p⟩ := (mem_filter.1 hp).2
      have hrp : r < p := lt_of_le_of_lt (hrQ.trans (le_max_right q Q)) hmax_p
      exact Nat.coprime_of_lt_prime (by omega) hrp hp_prime
    have hm := montgomery_ineq hr_mem.2.1 S_AP (fun _ ↦ (1 : ℂ)) hcop 0
    have hLHS : ‖∑ p ∈ S_AP, (1 : ℂ) * e (0 * p)‖ ^ 2 = (S_AP.card : ℝ) ^ 2 := by
      have : ∑ p ∈ S_AP, (1 : ℂ) * e (0 * p) = (S_AP.card : ℂ) := by
        simp [e_zero]
      rw [this, Complex.norm_natCast]
    rw [hLHS] at hm
    have hm' : (S_AP.card : ℝ) ^ 2 ≤ (Nat.totient r : ℝ) *
        ∑ b ∈ (range r).filter r.Coprime,
          ‖∑ p ∈ S_AP, (1 : ℂ) * e (((b : ℝ) / r) * p)‖ ^ 2 := by
      simpa only [zero_add] using hm
    have hφr : (0 : ℝ) < Nat.totient r := by
      exact_mod_cast Nat.totient_pos.2 (by omega)
    rw [one_div, ← div_eq_mul_inv, div_le_iff₀' hφr]
    exact hm'
  have hsum_mont :
      (S_AP.card : ℝ) ^ 2 * ∑ r ∈ R_set, (1 / (Nat.totient r : ℝ)) ≤
        ∑ r ∈ R_set, ∑ b ∈ (range r).filter r.Coprime,
          ‖∑ p ∈ S_AP, (1 : ℂ) * e (((b : ℝ) / r) * p)‖ ^ 2 := by
    rw [mul_sum]
    exact sum_le_sum hmont
  have hlog_bound : ((Nat.totient q : ℝ) / (q : ℝ)) * Real.log (Q : ℝ) ≤
      ∑ r ∈ R_set, (1 / (Nat.totient r : ℝ)) := by
    have h1 := Andrica.Vendor.Prelim.log_le_sum_coprime hq (R := (Q : ℝ)) (by positivity)
    simpa only [Nat.floor_natCast] using h1
  have hLHS_le : (S_AP.card : ℝ) ^ 2 * (((Nat.totient q : ℝ) / (q : ℝ)) * Real.log (Q : ℝ)) ≤
      (S_AP.card : ℝ) ^ 2 * ∑ r ∈ R_set, (1 / (Nat.totient r : ℝ)) :=
    mul_le_mul_of_nonneg_left hlog_bound (sq_nonneg _)
  set s : Finset (Σ _ : ℕ, ℕ) := R_set.sigma (fun r ↦ (range r).filter r.Coprime)
  set α' : (Σ _ : ℕ, ℕ) → ℝ := fun p ↦ (((p.2 * q) % p.1 : ℕ) : ℝ) / p.1
  set a_seq : ℕ → ℂ := fun n ↦ if n ∈ I_idx then 1 else 0
  have ha_norm : ∑ n ∈ Ioc M (M + N), ‖a_seq n‖ ^ 2 = (S_AP.card : ℝ) := by
    have hsub : I_idx ⊆ Ioc M (M + N) := filter_subset _ _
    have hpt : ∀ n : ℕ, ‖a_seq n‖ ^ 2 = if n ∈ I_idx then (1 : ℝ) else 0 := by
      intro n
      simp only [a_seq]
      split_ifs <;> simp
    simp_rw [hpt, ← sum_filter, filter_mem_eq_inter, inter_eq_right.2 hsub, sum_const,
      nsmul_eq_mul, mul_one, hcard_eq]
  have hnorm_eq : ∀ r ∈ R_set, ∀ b : ℕ,
      ‖∑ p ∈ S_AP, (1 : ℂ) * e (((b : ℝ) / r) * p)‖ =
        ‖∑ n ∈ Ioc M (M + N), a_seq n * e (((((b * q) % r : ℕ) : ℝ) / r) * n)‖ := by
    intro r hr b
    have hr1 : 1 ≤ r := (mem_Icc.1 (mem_filter.1 hr).1).1
    have hr0 : (r : ℝ) ≠ 0 := by exact_mod_cast (by omega : r ≠ 0)
    have hsub : I_idx ⊆ Ioc M (M + N) := filter_subset _ _
    have hrewrite : ∑ p ∈ S_AP, (1 : ℂ) * e (((b : ℝ) / r) * p) =
        e (((b : ℝ) / r) * a) *
          ∑ n ∈ Ioc M (M + N), a_seq n * e (((((b * q) % r : ℕ) : ℝ) / r) * n) := by
      rw [hS_img, sum_image (fun x _ y _ h ↦ hinj h)]
      simp only [a_seq, ite_mul, zero_mul, ← sum_filter, filter_mem_eq_inter, inter_eq_right.2 hsub]
      rw [mul_sum]
      refine sum_congr rfl fun n _ ↦ ?_
      have hdiv : b * q = r * ((b * q) / r) + (b * q) % r := (Nat.div_add_mod (b * q) r).symm
      have hdivR : (b : ℝ) * q = r * (((b * q) / r : ℕ) : ℝ) + (((b * q) % r : ℕ) : ℝ) := by
        exact_mod_cast hdiv
      have harg : ((b : ℝ) / r) * ((q * n + a : ℕ) : ℝ) =
          ((b : ℝ) / r) * a + (((((b * q) / r) * n : ℕ) : ℝ)) +
            (((((b * q) % r : ℕ) : ℝ) / r) * n) := by
        push_cast
        have hbq : (b : ℝ) / r * q = (((b * q) / r : ℕ) : ℝ) + (((b * q) % r : ℕ) : ℝ) / r := by
          field_simp
          linarith
        calc ((b : ℝ) / r) * (q * n + a)
            = ((b : ℝ) / r) * a + (((b : ℝ) / r * q) * n) := by ring
          _ = ((b : ℝ) / r) * a + ((((b * q) / r : ℕ) : ℝ) + (((b * q) % r : ℕ) : ℝ) / r) * n := by
              rw [hbq]
          _ = ((b : ℝ) / r) * a + (((b * q) / r : ℕ) : ℝ) * n +
                ((((b * q) % r : ℕ) : ℝ) / r) * n := by ring
      rw [harg, e_add, e_add]
      have he1 : e (((((b * q) / r) * n : ℕ) : ℝ)) = 1 := by
        have := Andrica.Vendor.Prelim.LS.e_int ((((b * q) / r) * n : ℕ) : ℤ)
        push_cast at this ⊢
        exact this
      rw [he1, mul_one, one_mul, one_mul]
    rw [hrewrite, norm_mul, norm_e, one_mul]
  have hRHS_eq :
      ∑ r ∈ R_set, ∑ b ∈ (range r).filter r.Coprime,
        ‖∑ p ∈ S_AP, (1 : ℂ) * e (((b : ℝ) / r) * p)‖ ^ 2 =
      ∑ p ∈ s, ‖∑ n ∈ Ioc M (M + N), a_seq n * e (α' p * n)‖ ^ 2 := by
    rw [sum_sigma']
    refine sum_congr rfl fun p hp ↦ ?_
    have hr : p.1 ∈ R_set := (mem_sigma.1 hp).1
    rw [hnorm_eq p.1 hr p.2]
  have hδ : (0 : ℝ) < 1 / (Q : ℝ) ^ 2 := by positivity
  have hδ1 : (1 : ℝ) / (Q : ℝ) ^ 2 ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact_mod_cast (by nlinarith : 1 ≤ Q ^ 2)
  have hsep : ∀ p ∈ s, ∀ p' ∈ s, p ≠ p' →
      (1 : ℝ) / (Q : ℝ) ^ 2 ≤ |(α' p - α' p') - round (α' p - α' p')| := by
    intro ⟨r₁, b₁⟩ hp₁ ⟨r₂, b₂⟩ hp₂ hne
    simp only [s, mem_sigma, R_set, mem_filter, mem_Icc, mem_range] at hp₁ hp₂
    rcases hp₁ with ⟨⟨⟨hr₁1, hr₁Q⟩, ⟨_, hcop₁q⟩⟩, hb₁r, hcop₁b⟩
    rcases hp₂ with ⟨⟨⟨hr₂1, hr₂Q⟩, ⟨_, hcop₂q⟩⟩, hb₂r, hcop₂b⟩
    have hlt₁ : (b₁ * q) % r₁ < r₁ := Nat.mod_lt _ (by omega)
    have hlt₂ : (b₂ * q) % r₂ < r₂ := Nat.mod_lt _ (by omega)
    have hcop₁ : r₁.Coprime ((b₁ * q) % r₁) := by
      have hmul : r₁.Coprime (b₁ * q) := hcop₁b.mul_right hcop₁q
      exact (ZMod.coprime_mod_iff_coprime (b₁ * q) r₁).2 hmul.symm |>.symm
    have hcop₂ : r₂.Coprime ((b₂ * q) % r₂) := by
      have hmul : r₂.Coprime (b₂ * q) := hcop₂b.mul_right hcop₂q
      exact (ZMod.coprime_mod_iff_coprime (b₂ * q) r₂).2 hmul.symm |>.symm
    have hne' : (r₁, (b₁ * q) % r₁) ≠ (r₂, (b₂ * q) % r₂) := by
      intro h
      have hr_eq : r₁ = r₂ := congrArg Prod.fst h
      subst hr_eq
      have hmod_eq : b₁ * q ≡ b₂ * q [MOD r₁] := congrArg Prod.snd h
      have hmod_b : b₁ ≡ b₂ [MOD r₁] :=
        Nat.ModEq.cancel_right_of_coprime hcop₁q hmod_eq
      have hb_eq : b₁ = b₂ := by
        simpa [Nat.ModEq, Nat.mod_eq_of_lt hb₁r, Nat.mod_eq_of_lt hb₂r] using hmod_b
      exact hne (by cases hb_eq; rfl)
    exact farey_separation hQ1 hr₁1 hr₁Q hlt₁ hcop₁ hr₂1 hr₂Q hlt₂ hcop₂ hne'
  have hLS := Andrica.Vendor.Prelim.LS.large_sieve_uniform s α' hδ hδ1 hsep M N a_seq
  rw [ha_norm, one_div, inv_inv] at hLS
  have hcomb : (S_AP.card : ℝ) ^ 2 * (((Nat.totient q : ℝ) / (q : ℝ)) * Real.log (Q : ℝ)) ≤
      ((N : ℝ) + (Q : ℝ) ^ 2) * (S_AP.card : ℝ) :=
    hLHS_le.trans (hsum_mont.trans (hRHS_eq ▸ hLS))
  have hcomb' : (S_AP.card : ℝ) * (((Nat.totient q : ℝ) / (q : ℝ)) * Real.log (Q : ℝ)) ≤
      (N : ℝ) + (Q : ℝ) ^ 2 := by
    have : (S_AP.card : ℝ) *
          ((S_AP.card : ℝ) * (((Nat.totient q : ℝ) / (q : ℝ)) * Real.log (Q : ℝ))) ≤
        (S_AP.card : ℝ) * ((N : ℝ) + (Q : ℝ) ^ 2) := by
      linarith [
        show (S_AP.card : ℝ) ^ 2 * (((Nat.totient q : ℝ) / (q : ℝ)) * Real.log (Q : ℝ)) =
          (S_AP.card : ℝ) *
            ((S_AP.card : ℝ) * (((Nat.totient q : ℝ) / (q : ℝ)) * Real.log (Q : ℝ))) by ring,
        show ((N : ℝ) + (Q : ℝ) ^ 2) * (S_AP.card : ℝ) =
          (S_AP.card : ℝ) * ((N : ℝ) + (Q : ℝ) ^ 2) by ring]
    exact le_of_mul_le_mul_left this hSposR
  exact (le_div_iff₀ hdenom_pos).2 hcomb'

end Andrica
