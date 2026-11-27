import Andrica.Vendor.LargeSieveMV
import Andrica.Vendor.Montgomery
import Andrica.Vendor.SumMuSqPhi
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.NumberTheory.Chebyshev

/-!
# Task `T76` — Short-Interval Brun–Titchmarsh Inequality via Montgomery–Vaughan Large Sieve

Uses the Apache-2.0 Montgomery–Vaughan large sieve (`Andrica.Vendor.LargeSieveMV.large_sieve_uniform`),
Montgomery's inequality (`Andrica.Vendor.montgomery_ineq`), and the squarefree totient lower bound
(`Andrica.Vendor.Prelim.log_le_sum_coprime`) to prove the unconditional short-interval
Brun–Titchmarsh prime-counting and Chebyshev `θ` upper bounds for all `M, N, Q : ℕ` with `2 ≤ Q`.

Do NOT edit any other file. Keep every `theorem` signature below byte-for-byte identical.
No `sorry`, no `axiom`, no `native_decide`.
-/

namespace Andrica

open Finset Complex
open Andrica.Vendor

/-- Distinct reduced Farey fractions `b₁ / r₁` and `b₂ / r₂` with `1 ≤ r₁, r₂ ≤ Q` are separated
modulo `1` by at least `1 / Q^2`. -/
theorem farey_separation {Q : ℕ} (hQ : 1 ≤ Q) {r₁ b₁ r₂ b₂ : ℕ}
    (hr₁ : 1 ≤ r₁) (hr₁Q : r₁ ≤ Q) (hb₁ : b₁ < r₁) (hcop₁ : r₁.Coprime b₁)
    (hr₂ : 1 ≤ r₂) (hr₂Q : r₂ ≤ Q) (hb₂ : b₂ < r₂) (hcop₂ : r₂.Coprime b₂)
    (hne : (r₁, b₁) ≠ (r₂, b₂)) :
    (1 : ℝ) / (Q : ℝ) ^ 2 ≤
      |((b₁ : ℝ) / r₁ - (b₂ : ℝ) / r₂) - round ((b₁ : ℝ) / r₁ - (b₂ : ℝ) / r₂)| := by
  set m : ℤ := round ((b₁ : ℝ) / r₁ - (b₂ : ℝ) / r₂)
  set k : ℤ := (b₁ : ℤ) * r₂ - (b₂ : ℤ) * r₁ - m * (r₁ * r₂)
  have hr₁pos : (0 : ℝ) < r₁ := by exact_mod_cast hr₁
  have hr₂pos : (0 : ℝ) < r₂ := by exact_mod_cast hr₂
  have hQpos : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hdiff : ((b₁ : ℝ) / r₁ - (b₂ : ℝ) / r₂) - m = (k : ℝ) / ((r₁ : ℝ) * r₂) := by
    simp only [k]
    push_cast
    field_simp
  have hk_ne : k ≠ 0 := by
    intro hk0
    have hbal : (b₁ : ℤ) * r₂ - (b₂ : ℤ) * r₁ = m * (r₁ * r₂) := by linarith [hk0]
    have hlt1 : (b₁ : ℤ) * r₂ < r₁ * r₂ := by
      have : (b₁ : ℤ) < r₁ := by exact_mod_cast hb₁
      have : (0 : ℤ) < r₂ := by exact_mod_cast hr₂
      nlinarith
    have hlt2 : (b₂ : ℤ) * r₁ < r₁ * r₂ := by
      have : (b₂ : ℤ) < r₂ := by exact_mod_cast hb₂
      have : (0 : ℤ) < r₁ := by exact_mod_cast hr₁
      nlinarith
    have h01 : (0 : ℤ) ≤ (b₁ : ℤ) * r₂ := by positivity
    have h02 : (0 : ℤ) ≤ (b₂ : ℤ) * r₁ := by positivity
    have hr12_pos : (0 : ℤ) < r₁ * r₂ := by
      have : (0 : ℤ) < r₁ := by exact_mod_cast hr₁
      have : (0 : ℤ) < r₂ := by exact_mod_cast hr₂
      positivity
    have hm_lt : m < 1 := by
      by_contra hm1
      have : (1 : ℤ) * (r₁ * r₂) ≤ m * (r₁ * r₂) := by nlinarith
      linarith
    have hm_gt : -1 < m := by
      by_contra hm1
      have : m * (r₁ * r₂) ≤ (-1 : ℤ) * (r₁ * r₂) := by nlinarith
      linarith
    have hm0 : m = 0 := by omega
    rw [hm0, zero_mul, sub_eq_zero] at hbal
    have hnat : b₁ * r₂ = b₂ * r₁ := by exact_mod_cast hbal
    have hdvd1 : r₁ ∣ r₂ := by
      apply hcop₁.dvd_of_dvd_mul_left
      refine ⟨b₂, ?_⟩
      linarith
    have hdvd2 : r₂ ∣ r₁ := by
      apply hcop₂.dvd_of_dvd_mul_left
      refine ⟨b₁, ?_⟩
      linarith
    have hr_eq : r₁ = r₂ := Nat.dvd_antisymm hdvd1 hdvd2
    subst hr_eq
    have hb_eq : b₁ = b₂ := Nat.eq_of_mul_eq_mul_right hr₁ hnat
    exact hne (Prod.ext rfl hb_eq)
  have hk_abs : (1 : ℝ) ≤ |(k : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs hk_ne
  have hr_le_Q : (r₁ : ℝ) * r₂ ≤ (Q : ℝ) ^ 2 := by
    have h1 : (r₁ : ℝ) ≤ Q := by exact_mod_cast hr₁Q
    have h2 : (r₂ : ℝ) ≤ Q := by exact_mod_cast hr₂Q
    nlinarith
  rw [hdiff, abs_div, abs_of_pos (mul_pos hr₁pos hr₂pos)]
  calc
    (1 : ℝ) / (Q : ℝ) ^ 2 ≤ 1 / ((r₁ : ℝ) * r₂) :=
      one_div_le_one_div_of_le (mul_pos hr₁pos hr₂pos) hr_le_Q
    _ ≤ |(k : ℝ)| / ((r₁ : ℝ) * r₂) :=
      div_le_div_of_nonneg_right hk_abs (mul_pos hr₁pos hr₂pos).le

/-- Large-sieve Brun–Titchmarsh bound for primes `> Q` in `(M, M + N]`. -/
theorem card_primes_Ioc_gt_le_of_largeSieve (M N Q : ℕ) (hQ : 2 ≤ Q) :
    (((Finset.Ioc M (M + N)).filter (fun p ↦ p.Prime ∧ Q < p)).card : ℝ) ≤
      ((N : ℝ) + (Q : ℝ) ^ 2) / Real.log Q := by
  set S := (Finset.Ioc M (M + N)).filter (fun p ↦ p.Prime ∧ Q < p)
  have hQ1 : 1 ≤ Q := by omega
  have hlogQ : 0 < Real.log Q := Real.log_pos (by exact_mod_cast (by omega : 1 < Q))
  rcases Nat.eq_zero_or_pos S.card with hS0 | hSpos
  · rw [hS0, Nat.cast_zero]
    positivity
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
  have hlog_bound : Real.log Q ≤ ∑ r ∈ R_set, (1 / (Nat.totient r : ℝ)) := by
    have h1 := Andrica.Vendor.Prelim.log_le_sum_coprime (q := 1) (by omega) (R := (Q : ℝ))
      (by positivity)
    simp only [Nat.totient_one, Nat.cast_one, div_one, one_mul, Nat.floor_natCast] at h1
    refine h1.trans (le_of_eq (sum_congr ?_ fun _ _ ↦ rfl))
    ext r
    simp [R_set]
  have hLHS_le : (S.card : ℝ) ^ 2 * Real.log Q ≤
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
  have hLS := Andrica.Vendor.Prelim.LS.large_sieve_uniform s α hδ hδ1 hsep M N a
  rw [ha_norm, one_div, inv_inv] at hLS
  have hcomb : (S.card : ℝ) ^ 2 * Real.log Q ≤ ((N : ℝ) + (Q : ℝ) ^ 2) * (S.card : ℝ) :=
    hLHS_le.trans (hsum_mont.trans (hRHS_eq ▸ hLS))
  have hcomb' : (S.card : ℝ) * Real.log Q ≤ (N : ℝ) + (Q : ℝ) ^ 2 := by
    have : (S.card : ℝ) * ((S.card : ℝ) * Real.log Q) ≤ (S.card : ℝ) * ((N : ℝ) + (Q : ℝ) ^ 2) := by
      linarith [show (S.card : ℝ) ^ 2 * Real.log Q = (S.card : ℝ) * ((S.card : ℝ) * Real.log Q) by ring,
                show ((N : ℝ) + (Q : ℝ) ^ 2) * (S.card : ℝ) = (S.card : ℝ) * ((N : ℝ) + (Q : ℝ) ^ 2) by ring]
    exact le_of_mul_le_mul_left this hSposR
  exact (le_div_iff₀ hlogQ).2 hcomb'

/-- Unconditional short-interval Brun–Titchmarsh inequality for `Nat.primeCounting`:
for all `M, N, Q : ℕ` with `2 ≤ Q`,
`π(M + N) - π(M) ≤ Q + (N + Q^2) / log Q`. -/
theorem primeCounting_sub_le_brunTitchmarsh (M N Q : ℕ) (hQ : 2 ≤ Q) :
    ((Nat.primeCounting (M + N) - Nat.primeCounting M : ℕ) : ℝ) ≤
      (Q : ℝ) + ((N : ℝ) + (Q : ℝ) ^ 2) / Real.log Q := by
  have hsub : Nat.primesLE M ⊆ Nat.primesLE (M + N) :=
    Nat.primesLE_mono (Nat.le_add_right M N)
  have hsdiff : Nat.primesLE (M + N) \ Nat.primesLE M = (Finset.Ioc M (M + N)).filter Nat.Prime := by
    ext p
    simp only [mem_sdiff, Nat.mem_primesLE, mem_filter, mem_Ioc]
    constructor
    · rintro ⟨⟨hp1, hp2⟩, hnot⟩
      refine ⟨⟨?_, hp1⟩, hp2⟩
      by_contra hle
      exact hnot ⟨by omega, hp2⟩
    · rintro ⟨⟨hp1, hp2⟩, hp3⟩
      exact ⟨⟨hp2, hp3⟩, fun h ↦ by omega⟩
  have hcard_eq : Nat.primeCounting (M + N) - Nat.primeCounting M =
      ((Finset.Ioc M (M + N)).filter Nat.Prime).card := by
    rw [← Nat.primesLE_card_eq_primeCounting, ← Nat.primesLE_card_eq_primeCounting,
      ← card_sdiff_of_subset hsub, hsdiff]
  have hsplit : ((Finset.Ioc M (M + N)).filter Nat.Prime).card ≤
      ((Finset.Ioc 0 Q).card) +
        ((Finset.Ioc M (M + N)).filter (fun p ↦ p.Prime ∧ Q < p)).card := by
    have hsub2 : (Finset.Ioc M (M + N)).filter Nat.Prime ⊆
        Finset.Ioc 0 Q ∪ (Finset.Ioc M (M + N)).filter (fun p ↦ p.Prime ∧ Q < p) := by
      intro p hp
      rw [mem_filter, mem_Ioc] at hp
      rw [mem_union, mem_Ioc, mem_filter, mem_Ioc]
      by_cases hpQ : p ≤ Q
      · left; exact ⟨hp.2.pos, hpQ⟩
      · right; exact ⟨hp.1, hp.2, by omega⟩
    exact (card_le_card hsub2).trans (card_union_le _ _)
  have hIocQ : (Finset.Ioc 0 Q).card = Q := by simp
  rw [hcard_eq]
  have hnat : ((Finset.Ioc M (M + N)).filter Nat.Prime).card ≤
      Q + ((Finset.Ioc M (M + N)).filter (fun p ↦ p.Prime ∧ Q < p)).card := by
    simpa [hIocQ] using hsplit
  have hreal : (((Finset.Ioc M (M + N)).filter Nat.Prime).card : ℝ) ≤
      (Q : ℝ) + (((Finset.Ioc M (M + N)).filter (fun p ↦ p.Prime ∧ Q < p)).card : ℝ) := by
    exact_mod_cast hnat
  exact hreal.trans (add_le_add_right (card_primes_Ioc_gt_le_of_largeSieve M N Q hQ) (Q : ℝ))

/-- Short-interval Brun–Titchmarsh specialization at `Q = Nat.sqrt N` (`4 ≤ N`):
`π(M + N) - π(M) ≤ √N + 2 N / log ⌊√N⌋`. -/
theorem primeCounting_sub_le_sqrt_add_two_div_log (M N : ℕ) (hN : 4 ≤ N) :
    ((Nat.primeCounting (M + N) - Nat.primeCounting M : ℕ) : ℝ) ≤
      (Nat.sqrt N : ℝ) + (2 * (N : ℝ)) / Real.log (Nat.sqrt N : ℝ) := by
  have hQ : 2 ≤ Nat.sqrt N := Nat.le_sqrt.2 (by omega)
  have hsq : (Nat.sqrt N : ℝ) ^ 2 ≤ (N : ℝ) := by
    exact_mod_cast Nat.sqrt_le' N
  have hlog : 0 < Real.log (Nat.sqrt N : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < Nat.sqrt N))
  calc ((Nat.primeCounting (M + N) - Nat.primeCounting M : ℕ) : ℝ)
      ≤ (Nat.sqrt N : ℝ) + ((N : ℝ) + (Nat.sqrt N : ℝ) ^ 2) / Real.log (Nat.sqrt N : ℝ) :=
        primeCounting_sub_le_brunTitchmarsh M N (Nat.sqrt N) hQ
    _ ≤ (Nat.sqrt N : ℝ) + (2 * (N : ℝ)) / Real.log (Nat.sqrt N : ℝ) := by
        gcongr
        linarith

/-- Short-interval Chebyshev `θ` Brun–Titchmarsh upper bound:
for all `M, N, Q : ℕ` with `2 ≤ Q` and `1 ≤ M + N`,
`θ(M + N) - θ(M) ≤ (Q + (N + Q^2) / log Q) * log (M + N)`. -/
theorem theta_sub_le_brunTitchmarsh (M N Q : ℕ) (hQ : 2 ≤ Q) (hMN : 1 ≤ M + N) :
    Chebyshev.theta ((M + N : ℕ) : ℝ) - Chebyshev.theta (M : ℝ) ≤
      ((Q : ℝ) + ((N : ℝ) + (Q : ℝ) ^ 2) / Real.log Q) * Real.log ((M + N : ℕ) : ℝ) := by
  let _ := hMN
  have htheta1 : Chebyshev.theta ((M + N : ℕ) : ℝ) =
      ∑ p ∈ (Finset.Ioc 0 (M + N)).filter Nat.Prime, Real.log p := by
    unfold Chebyshev.theta
    rw [Nat.floor_natCast]
  have htheta2 : Chebyshev.theta (M : ℝ) =
      ∑ p ∈ (Finset.Ioc 0 M).filter Nat.Prime, Real.log p := by
    unfold Chebyshev.theta
    rw [Nat.floor_natCast]
  have hsub : (Finset.Ioc 0 M).filter Nat.Prime ⊆ (Finset.Ioc 0 (M + N)).filter Nat.Prime :=
    filter_subset_filter _ (Ioc_subset_Ioc_right (Nat.le_add_right M N))
  have hsdiff : (Finset.Ioc 0 (M + N)).filter Nat.Prime \ (Finset.Ioc 0 M).filter Nat.Prime =
      (Finset.Ioc M (M + N)).filter Nat.Prime := by
    ext p
    simp only [mem_sdiff, mem_filter, mem_Ioc]
    constructor
    · rintro ⟨⟨⟨_, hp2⟩, hp3⟩, hnot⟩
      refine ⟨⟨?_, hp2⟩, hp3⟩
      by_contra hle
      exact hnot ⟨⟨by omega, by omega⟩, hp3⟩
    · rintro ⟨⟨hp1, hp2⟩, hp3⟩
      exact ⟨⟨⟨by omega, hp2⟩, hp3⟩, fun h ↦ by omega⟩
  have hdiff_eq : Chebyshev.theta ((M + N : ℕ) : ℝ) - Chebyshev.theta (M : ℝ) =
      ∑ p ∈ (Finset.Ioc M (M + N)).filter Nat.Prime, Real.log p := by
    rw [htheta1, htheta2, ← sum_sdiff_eq_sub hsub, hsdiff]
  have hsum_le : ∑ p ∈ (Finset.Ioc M (M + N)).filter Nat.Prime, Real.log p ≤
      (((Finset.Ioc M (M + N)).filter Nat.Prime).card : ℝ) * Real.log ((M + N : ℕ) : ℝ) := by
    calc ∑ p ∈ (Finset.Ioc M (M + N)).filter Nat.Prime, Real.log p
        ≤ ∑ _p ∈ (Finset.Ioc M (M + N)).filter Nat.Prime, Real.log ((M + N : ℕ) : ℝ) := by
          refine sum_le_sum fun p hp ↦ ?_
          rw [mem_filter, mem_Ioc] at hp
          exact Real.log_le_log (by exact_mod_cast hp.2.pos) (by exact_mod_cast hp.1.2)
      _ = (((Finset.Ioc M (M + N)).filter Nat.Prime).card : ℝ) * Real.log ((M + N : ℕ) : ℝ) := by
          rw [sum_const, nsmul_eq_mul]
  have hsub_primes : Nat.primesLE M ⊆ Nat.primesLE (M + N) :=
    Nat.primesLE_mono (Nat.le_add_right M N)
  have hsdiff_primes : Nat.primesLE (M + N) \ Nat.primesLE M =
      (Finset.Ioc M (M + N)).filter Nat.Prime := by
    ext p
    simp only [mem_sdiff, Nat.mem_primesLE, mem_filter, mem_Ioc]
    constructor
    · rintro ⟨⟨hp1, hp2⟩, hnot⟩
      refine ⟨⟨?_, hp1⟩, hp2⟩
      by_contra hle
      exact hnot ⟨by omega, hp2⟩
    · rintro ⟨⟨hp1, hp2⟩, hp3⟩
      exact ⟨⟨hp2, hp3⟩, fun h ↦ by omega⟩
  have hcard_eq : ((Finset.Ioc M (M + N)).filter Nat.Prime).card =
      Nat.primeCounting (M + N) - Nat.primeCounting M := by
    rw [← Nat.primesLE_card_eq_primeCounting, ← Nat.primesLE_card_eq_primeCounting,
      ← card_sdiff_of_subset hsub_primes, hsdiff_primes]
  have hlogMN : 0 ≤ Real.log ((M + N : ℕ) : ℝ) := Real.log_natCast_nonneg (M + N)
  rw [hdiff_eq]
  refine hsum_le.trans ?_
  rw [hcard_eq]
  exact mul_le_mul_of_nonneg_right (primeCounting_sub_le_brunTitchmarsh M N Q hQ) hlogMN

end Andrica
