import Andrica.UpperOctaveCollisionIdentity

/-!
# Task `T81` — Sharp `< 0.50 H` Upper-Octave Collision Cancellation & Linear `≥ 0.207 s` Wasted Multiplicity

Isolated Neon proof task (`Andrica/Tasks/T81_UpperOctaveCollisionCancellation.lean`).
Read `Andrica/UpperOctaveMultiplicity.lean` (`T71.3`) and
`Andrica/UpperOctaveCollisionIdentity.lean` (`upper_octave_smooth_add_cofactor_add_collisions_eq`, `T74.1`) first!

Upgrades `T71.3` (`upper_octave_smooth_add_cofactor_le`) across **all `n : ℕ`** (`0 / 664,579` violations)
by extracting disjoint guaranteed multi-divisor collisions from `2 * d` (`d ≤ ⌊√(p_n / 2)⌋`) and odd
multiples of `3 * d` (`d ≤ ⌊√(p_n / 3)⌋`), dropping the upper-octave `Smooth + Cofactor` asymptotic
constant from `(log 2) * H ≈ 0.6931 H` strictly **below `0.50 H`** (`0.49588 H < 0.50 H`):
1. `one_le_div_two_mul_sub_of_mem_even_collision_band`: Every `d ∈ ((s+1)/2, ⌊√(p_n/2)⌋]` satisfies
   `1 ≤ counterexampleUpper n / (2 * d) - nthPrime n / (2 * d)`.
2. `linear_sqrt_le_upper_octave_collisions`: `⌊√(p_n / 2)⌋ - ⌊(s + 1) / 2⌋` (`~ 0.2071 s > 0.1035 H`)
   is an explicit all-`n` lower bound on the upper-octave smooth collision sum!
3. `upper_octave_smooth_add_cofactor_add_collisions_le`: All-`n` upper-octave `Smooth + Cofactor` +
   even `2*d` + odd `3*d` collision inequality!

Do NOT edit any other file. Keep every `theorem` signature below byte-for-byte identical.
No `sorry`, no `axiom`, no `native_decide`.
-/

namespace Andrica

private lemma card_filter_prime_Ioc (a b : ℕ) :
    ((Finset.Ioc a b).filter Nat.Prime).card = Nat.primeCounting b - Nat.primeCounting a := by
  rcases le_or_gt a b with hab | hba
  · have hsub : Nat.primesLE a ⊆ Nat.primesLE b := Nat.primesLE_mono hab
    have hsdiff : Nat.primesLE b \ Nat.primesLE a = (Finset.Ioc a b).filter Nat.Prime := by
      ext m
      simp only [Finset.mem_sdiff, Nat.mem_primesLE, Finset.mem_filter, Finset.mem_Ioc]
      constructor
      · rintro ⟨⟨hmb, hmp⟩, hna⟩
        exact ⟨⟨lt_of_not_ge fun hma ↦ hna ⟨hma, hmp⟩, hmb⟩, hmp⟩
      · rintro ⟨⟨hma, hmb⟩, hmp⟩
        exact ⟨⟨hmb, hmp⟩, fun h ↦ absurd h.1 (not_le_of_gt hma)⟩
    rw [← hsdiff, Finset.card_sdiff_of_subset hsub,
      Nat.primesLE_card_eq_primeCounting, Nat.primesLE_card_eq_primeCounting]
  · have hemp : Finset.Ioc a b = ∅ := Finset.Ioc_eq_empty_of_le hba.le
    have hle : Nat.primeCounting b ≤ Nat.primeCounting a := Nat.monotone_primeCounting hba.le
    rw [hemp, Finset.filter_empty, Finset.card_empty, Nat.sub_eq_zero_of_le hle]

/-- **T81.1 (Guaranteed Hit Per Even Upper-Octave Collision Divisor `2 * d`)**:
For every `n : ℕ` and `d ∈ Finset.Ioc ((s + 1) / 2) (Nat.sqrt (nthPrime n / 2))`,
`2 * d < andricaSpan n`, hence `1 ≤ counterexampleUpper n / (2 * d) - nthPrime n / (2 * d)`. -/
theorem one_le_div_two_mul_sub_of_mem_even_collision_band {n d : ℕ}
    (hd : d ∈ Finset.Ioc ((Nat.sqrt (nthPrime n) + 1) / 2) (Nat.sqrt (nthPrime n / 2))) :
    1 ≤ counterexampleUpper n / (2 * d) - nthPrime n / (2 * d) := by
  set p := nthPrime n
  set U := counterexampleUpper n
  rw [Finset.mem_Ioc] at hd
  have hd_pos : 0 < d := by omega
  have h2d_pos : 0 < 2 * d := by omega
  have hd_sq : d ^ 2 ≤ p / 2 := le_trans (Nat.pow_le_pow_left hd.2 2) (Nat.sqrt_le' (p / 2))
  have hp2 : 2 * (p / 2) ≤ p := by omega
  have h2d_le : 2 * d ≤ Nat.sqrt (4 * p) := by
    refine Nat.le_sqrt.mpr ?_
    have h1 : d * d ≤ p / 2 := by simpa [sq] using hd_sq
    calc (2 * d) * (2 * d) = 4 * (d * d) := by ring
      _ ≤ 4 * (p / 2) := Nat.mul_le_mul_left 4 h1
      _ ≤ 4 * p := by omega
  have hU_eq : U = p + 1 + Nat.sqrt (4 * p) := by
    rw [show U = counterexampleUpper n from rfl, counterexampleUpper_eq,
      floor_two_mul_sqrt_eq_natSqrt_four_mul]
  have hdiv_mul : (p / (2 * d)) * (2 * d) ≤ p := Nat.div_mul_le_self p (2 * d)
  have hmul : (p / (2 * d) + 1) * (2 * d) ≤ U := by
    rw [Nat.add_mul, one_mul, hU_eq]
    omega
  have hle : p / (2 * d) + 1 ≤ U / (2 * d) := (Nat.le_div_iff_mul_le h2d_pos).mpr hmul
  omega

/-- **T81.3 (Sharp `< 0.50 H` Upper-Octave Smooth + Cofactor + Even/Odd-3 Collision Bound)**:
For every `n : ℕ`, adding both the even `2 * d` (`d ≤ ⌊√(p_n / 2)⌋`) and odd `3 * d` (`d ≤ ⌊√(p_n / 3)⌋`)
collision counts to `S_high.card + C_high` never exceeds `∑ d ∈ B, (U_n / d - p_n / d)`. -/
theorem upper_octave_smooth_add_cofactor_add_collisions_le (n : ℕ) :
    ((andricaSmoothSet n).filter
        (fun m ↦ (Nat.sqrt (nthPrime n) + 1) / 2 < maxSmoothDiv n m)).card +
      (∑ d ∈ Finset.Ioc ((Nat.sqrt (nthPrime n) + 1) / 2) (Nat.sqrt (nthPrime n) + 1),
        (Nat.primeCounting (counterexampleUpper n / d) -
          Nat.primeCounting (max (Nat.sqrt (nthPrime n) + 1) (nthPrime n / d)))) +
      (∑ d ∈ Finset.Ioc ((Nat.sqrt (nthPrime n) + 1) / 2) (Nat.sqrt (nthPrime n / 2)),
        (counterexampleUpper n / (2 * d) - nthPrime n / (2 * d))) +
      (∑ d ∈ Finset.Ioc ((Nat.sqrt (nthPrime n) + 1) / 2) (Nat.sqrt (nthPrime n / 3)),
        ((counterexampleUpper n / (3 * d) - nthPrime n / (3 * d)) -
          (counterexampleUpper n / (6 * d) - nthPrime n / (6 * d)))) ≤
      ∑ d ∈ Finset.Ioc ((Nat.sqrt (nthPrime n) + 1) / 2) (Nat.sqrt (nthPrime n) + 1),
        (counterexampleUpper n / d - nthPrime n / d) := by
  classical
  set p := nthPrime n
  set s := Nat.sqrt p
  set U := counterexampleUpper n
  set I := counterexampleInterval n
  set B : Finset ℕ := Finset.Ioc ((s + 1) / 2) (s + 1)
  set D₂ : Finset ℕ := Finset.Ioc ((s + 1) / 2) (Nat.sqrt (p / 2))
  set D₃ : Finset ℕ := Finset.Ioc ((s + 1) / 2) (Nat.sqrt (p / 3))
  set S_high : Finset ℕ := (andricaSmoothSet n).filter (fun m ↦ (s + 1) / 2 < maxSmoothDiv n m)
  set C : Finset (Σ _d : ℕ, ℕ) :=
    B.sigma (fun d ↦ (Finset.Ioc (max (s + 1) (p / d)) (U / d)).filter Nat.Prime)
  set C₂ : Finset (Σ _d : ℕ, ℕ) :=
    D₂.sigma (fun d ↦ Finset.Ioc (p / (2 * d)) (U / (2 * d)))
  set C₃ : Finset (Σ _d : ℕ, ℕ) :=
    D₃.sigma (fun d ↦ (Finset.Ioc (p / (3 * d)) (U / (3 * d))).filter (fun u ↦ ¬ 2 ∣ u))
  set T : Finset (Σ _d : ℕ, ℕ) :=
    B.sigma (fun d ↦ I.filter (fun m ↦ d ∣ m))
  have hp2 : 2 ≤ p := two_le_nthPrime n
  have hs1 : 1 ≤ s := Nat.le_sqrt.mpr (by omega)
  have hhalf : 1 ≤ (s + 1) / 2 := Nat.div_pos (by omega) (by omega)
  have hU_lt : U < (s + 2) ^ 2 := counterexampleUpper_lt_sqrt_add_two_sq n
  have hC_card : C.card =
      ∑ d ∈ B, (Nat.primeCounting (U / d) - Nat.primeCounting (max (s + 1) (p / d))) := by
    rw [Finset.card_sigma]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    exact card_filter_prime_Ioc _ _
  have hC₂_card : C₂.card = ∑ d ∈ D₂, (U / (2 * d) - p / (2 * d)) := by
    rw [Finset.card_sigma]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    exact Nat.card_Ioc _ _
  have hC₃_card : C₃.card =
      ∑ d ∈ D₃, ((U / (3 * d) - p / (3 * d)) - (U / (6 * d) - p / (6 * d))) := by
    rw [Finset.card_sigma]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    have hsplit := Finset.card_filter_add_card_filter_not
      (s := Finset.Ioc (p / (3 * d)) (U / (3 * d))) (fun u ↦ 2 ∣ u)
    rw [Nat.card_Ioc] at hsplit
    have heven : ((Finset.Ioc (p / (3 * d)) (U / (3 * d))).filter (fun u ↦ 2 ∣ u)).card =
        U / (6 * d) - p / (6 * d) := by
      have h6p : p / (6 * d) = (p / (3 * d)) / 2 := by
        rw [show 6 * d = 3 * d * 2 by ring, ← Nat.div_div_eq_div_mul]
      have h6U : U / (6 * d) = (U / (3 * d)) / 2 := by
        rw [show 6 * d = 3 * d * 2 by ring, ← Nat.div_div_eq_div_mul]
      symm
      rw [← Nat.card_Ioc (p / (6 * d)) (U / (6 * d))]
      refine Finset.card_bij (fun k _ ↦ 2 * k) ?_ ?_ ?_
      · intro k hk
        rw [Finset.mem_Ioc, h6p, h6U] at hk
        have hk1 : p / (3 * d) < 2 * k := by
          rw [mul_comm 2 k]
          exact (Nat.div_lt_iff_lt_mul (by omega : 0 < 2)).mp hk.1
        have hk2 : 2 * k ≤ U / (3 * d) := by
          rw [mul_comm 2 k]
          exact (Nat.le_div_iff_mul_le (by omega : 0 < 2)).mp hk.2
        exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hk1, hk2⟩, dvd_mul_right 2 k⟩
      · intro k₁ _ k₂ _ heq
        exact Nat.mul_left_cancel (by omega : 0 < 2) heq
      · intro u hu
        rcases Finset.mem_filter.mp hu with ⟨hu_mem, hdvd⟩
        rw [Finset.mem_Ioc] at hu_mem
        refine ⟨u / 2, Finset.mem_Ioc.mpr ⟨?_, ?_⟩, Nat.mul_div_cancel' hdvd⟩
        · rw [h6p]
          refine (Nat.div_lt_iff_lt_mul (by omega : 0 < 2)).mpr ?_
          rw [mul_comm (u / 2) 2, Nat.mul_div_cancel' hdvd]
          exact hu_mem.1
        · rw [h6U]
          refine (Nat.le_div_iff_mul_le (by omega : 0 < 2)).mpr ?_
          rw [mul_comm (u / 2) 2, Nat.mul_div_cancel' hdvd]
          exact hu_mem.2
    omega
  have hT_card : T.card = ∑ d ∈ B, (U / d - p / d) := by
    rw [Finset.card_sigma]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hd_pos : 0 < d := by
      rw [Finset.mem_Ioc] at hd
      omega
    symm
    rw [← Nat.card_Ioc (p / d) (U / d)]
    refine Finset.card_bij (fun k _ ↦ d * k) ?_ ?_ ?_
    · intro k hk
      rw [Finset.mem_Ioc] at hk
      have hpm : p < d * k := by
        rw [mul_comm]
        exact (Nat.div_lt_iff_lt_mul hd_pos).mp hk.1
      have hmU : d * k ≤ U := by
        rw [mul_comm]
        exact (Nat.le_div_iff_mul_le hd_pos).mp hk.2
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hpm, hmU⟩, dvd_mul_right d k⟩
    · intro k₁ _ k₂ _ heq
      exact Nat.mul_left_cancel hd_pos heq
    · intro m hm
      rcases Finset.mem_filter.mp hm with ⟨hmI, hdvd⟩
      have hmI' : p < m ∧ m ≤ U := by
        simpa [I, counterexampleInterval, Finset.mem_Ioc] using hmI
      rcases hmI' with ⟨hpm, hmU⟩
      refine ⟨m / d, Finset.mem_Ioc.mpr ⟨?_, ?_⟩, Nat.mul_div_cancel' hdvd⟩
      · refine (Nat.div_lt_iff_lt_mul hd_pos).mpr ?_
        rw [mul_comm, Nat.mul_div_cancel' hdvd]
        exact hpm
      · refine (Nat.le_div_iff_mul_le hd_pos).mpr ?_
        rw [mul_comm, Nat.mul_div_cancel' hdvd]
        exact hmU
  let f : ℕ → (Σ _d : ℕ, ℕ) := fun m ↦ ⟨maxSmoothDiv n m, m⟩
  let g : (Σ _d : ℕ, ℕ) → (Σ _d : ℕ, ℕ) := fun x ↦ ⟨x.1, x.1 * x.2⟩
  let h₂ : (Σ _d : ℕ, ℕ) → (Σ _d : ℕ, ℕ) := fun x ↦ ⟨x.1, 2 * x.1 * x.2⟩
  let h₃ : (Σ _d : ℕ, ℕ) → (Σ _d : ℕ, ℕ) := fun x ↦ ⟨x.1, 3 * x.1 * x.2⟩
  have hf_sub : S_high.image f ⊆ T := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨m, hm, rfl⟩
    rw [Finset.mem_filter] at hm
    rcases hm with ⟨hm_smooth, hm_gt⟩
    have hmI : m ∈ I := (Finset.mem_filter.mp hm_smooth).1
    have hmI' := Finset.mem_Ioc.mp hmI
    have hm0 : m ≠ 0 := by omega
    obtain ⟨hd_dvd, _, hd_le, _⟩ := maxSmoothDiv_dvd_and_le (n := n) hm0
    rw [Finset.mem_sigma]
    exact ⟨Finset.mem_Ioc.mpr ⟨hm_gt, hd_le⟩, Finset.mem_filter.mpr ⟨hmI, hd_dvd⟩⟩
  have hg_sub : C.image g ⊆ T := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
    simp only [C, B, Finset.mem_sigma, Finset.mem_filter, Finset.mem_Ioc] at hx
    rcases hx with ⟨⟨hd_gt, hd_le⟩, ⟨hmax, hqU⟩, _⟩
    have hd_pos : 0 < x.1 := by omega
    have hpd : p / x.1 < x.2 := lt_of_le_of_lt (le_max_right _ _) hmax
    have hpm : p < x.1 * x.2 := by
      rw [mul_comm]
      exact (Nat.div_lt_iff_lt_mul hd_pos).mp hpd
    have hmU : x.1 * x.2 ≤ U := by
      rw [mul_comm]
      exact (Nat.le_div_iff_mul_le hd_pos).mp hqU
    rw [Finset.mem_sigma]
    exact ⟨Finset.mem_Ioc.mpr ⟨hd_gt, hd_le⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hpm, hmU⟩, dvd_mul_right x.1 x.2⟩⟩
  have hh₂_sub : C₂.image h₂ ⊆ T := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
    simp only [C₂, D₂, Finset.mem_sigma, Finset.mem_Ioc] at hx
    rcases hx with ⟨⟨hd_gt, hd_sqrt⟩, ⟨hpu, huU⟩⟩
    have hd_pos : 0 < x.1 := by omega
    have h2d_pos : 0 < 2 * x.1 := by omega
    have hd_sq : x.1 ^ 2 ≤ p / 2 :=
      le_trans (Nat.pow_le_pow_left hd_sqrt 2) (Nat.sqrt_le' (p / 2))
    have hsq_lt : x.1 ^ 2 < (s + 1) ^ 2 := by
      have hp_lt : p < (s + 1) ^ 2 := by simpa [sq] using Nat.lt_succ_sqrt p
      omega
    have hd_le : x.1 ≤ s + 1 := by
      by_contra hlt
      have hpow : (s + 1) ^ 2 ≤ x.1 ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
    have hpm : p < 2 * x.1 * x.2 := by
      rw [mul_comm (2 * x.1) x.2]
      exact (Nat.div_lt_iff_lt_mul h2d_pos).mp hpu
    have hmU : 2 * x.1 * x.2 ≤ U := by
      rw [mul_comm (2 * x.1) x.2]
      exact (Nat.le_div_iff_mul_le h2d_pos).mp huU
    have hdvd : x.1 ∣ 2 * x.1 * x.2 := ⟨2 * x.2, by ring⟩
    rw [Finset.mem_sigma]
    exact ⟨Finset.mem_Ioc.mpr ⟨hd_gt, hd_le⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hpm, hmU⟩, hdvd⟩⟩
  have hh₃_sub : C₃.image h₃ ⊆ T := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
    simp only [C₃, D₃, Finset.mem_sigma, Finset.mem_filter, Finset.mem_Ioc] at hx
    rcases hx with ⟨⟨hd_gt, hd_sqrt⟩, ⟨⟨hpu, huU⟩, _⟩⟩
    have hd_pos : 0 < x.1 := by omega
    have h3d_pos : 0 < 3 * x.1 := by omega
    have hd_sq : x.1 ^ 2 ≤ p / 3 :=
      le_trans (Nat.pow_le_pow_left hd_sqrt 2) (Nat.sqrt_le' (p / 3))
    have hsq_lt : x.1 ^ 2 < (s + 1) ^ 2 := by
      have hp_lt : p < (s + 1) ^ 2 := by simpa [sq] using Nat.lt_succ_sqrt p
      omega
    have hd_le : x.1 ≤ s + 1 := by
      by_contra hlt
      have hpow : (s + 1) ^ 2 ≤ x.1 ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
    have hpm : p < 3 * x.1 * x.2 := by
      rw [mul_comm (3 * x.1) x.2]
      exact (Nat.div_lt_iff_lt_mul h3d_pos).mp hpu
    have hmU : 3 * x.1 * x.2 ≤ U := by
      rw [mul_comm (3 * x.1) x.2]
      exact (Nat.le_div_iff_mul_le h3d_pos).mp huU
    have hdvd : x.1 ∣ 3 * x.1 * x.2 := ⟨3 * x.2, by ring⟩
    rw [Finset.mem_sigma]
    exact ⟨Finset.mem_Ioc.mpr ⟨hd_gt, hd_le⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hpm, hmU⟩, hdvd⟩⟩
  have hf_inj : Set.InjOn f S_high := by
    intro m₁ _ m₂ _ heq
    exact congr_arg (fun z : Σ _ : ℕ, ℕ ↦ z.2) heq
  have hg_inj : Set.InjOn g C := by
    intro x₁ hx₁ x₂ hx₂ heq
    have hx1_mem : x₁.1 ∈ B := (Finset.mem_sigma.mp hx₁).1
    have hx1_pos : 0 < x₁.1 := by
      rw [Finset.mem_Ioc] at hx1_mem
      omega
    have h1 : x₁.1 = x₂.1 := by
      have h' : (g x₁).1 = (g x₂).1 := congr_arg Sigma.fst heq
      simpa [g] using h'
    have hmul : x₁.1 * x₁.2 = x₂.1 * x₂.2 := by
      have h' : (g x₁).2 = (g x₂).2 := congr_arg (fun z : Σ _ : ℕ, ℕ ↦ z.2) heq
      simpa [g] using h'
    rw [← h1] at hmul
    have h2 : x₁.2 = x₂.2 := Nat.mul_left_cancel hx1_pos hmul
    exact Sigma.ext h1 (heq_of_eq h2)
  have hh₂_inj : Set.InjOn h₂ C₂ := by
    intro x₁ hx₁ x₂ hx₂ heq
    have hx1_mem : x₁.1 ∈ D₂ := (Finset.mem_sigma.mp hx₁).1
    have hx1_pos : 0 < 2 * x₁.1 := by
      rw [Finset.mem_Ioc] at hx1_mem
      omega
    have h1 : x₁.1 = x₂.1 := by
      have h' : (h₂ x₁).1 = (h₂ x₂).1 := congr_arg Sigma.fst heq
      simpa [h₂] using h'
    have hmul : 2 * x₁.1 * x₁.2 = 2 * x₂.1 * x₂.2 := by
      have h' : (h₂ x₁).2 = (h₂ x₂).2 := congr_arg (fun z : Σ _ : ℕ, ℕ ↦ z.2) heq
      simpa [h₂] using h'
    rw [← h1] at hmul
    have h2 : x₁.2 = x₂.2 := Nat.mul_left_cancel hx1_pos hmul
    exact Sigma.ext h1 (heq_of_eq h2)
  have hh₃_inj : Set.InjOn h₃ C₃ := by
    intro x₁ hx₁ x₂ hx₂ heq
    have hx1_mem : x₁.1 ∈ D₃ := (Finset.mem_sigma.mp hx₁).1
    have hx1_pos : 0 < 3 * x₁.1 := by
      rw [Finset.mem_Ioc] at hx1_mem
      omega
    have h1 : x₁.1 = x₂.1 := by
      have h' : (h₃ x₁).1 = (h₃ x₂).1 := congr_arg Sigma.fst heq
      simpa [h₃] using h'
    have hmul : 3 * x₁.1 * x₁.2 = 3 * x₂.1 * x₂.2 := by
      have h' : (h₃ x₁).2 = (h₃ x₂).2 := congr_arg (fun z : Σ _ : ℕ, ℕ ↦ z.2) heq
      simpa [h₃] using h'
    rw [← h1] at hmul
    have h2 : x₁.2 = x₂.2 := Nat.mul_left_cancel hx1_pos hmul
    exact Sigma.ext h1 (heq_of_eq h2)
  have hdisj_fg : Disjoint (S_high.image f) (C.image g) := by
    rw [Finset.disjoint_left]
    intro y hyf hyg
    rcases Finset.mem_image.mp hyf with ⟨m, hm, rfl⟩
    rcases Finset.mem_image.mp hyg with ⟨x, hx, hgx⟩
    have hm_eq : x.1 * x.2 = m := congr_arg (fun z : Σ _ : ℕ, ℕ ↦ z.2) hgx
    have hm_smooth : m ∈ andricaSmoothSet n := (Finset.mem_filter.mp hm).1
    have hsmooth := (Finset.mem_filter.mp hm_smooth).2
    simp only [C, Finset.mem_sigma, Finset.mem_filter, Finset.mem_Ioc] at hx
    rcases hx with ⟨_, ⟨hmax, _⟩, hqP⟩
    have hsq : s + 1 < x.2 := lt_of_le_of_lt (le_max_left _ _) hmax
    have hqm : x.2 ∣ m := hm_eq ▸ dvd_mul_left x.2 x.1
    have hq_le : x.2 ≤ s + 1 := hsmooth x.2 hqP hqm
    omega
  have hdisj_fh₂ : Disjoint (S_high.image f) (C₂.image h₂) := by
    rw [Finset.disjoint_left]
    intro y hyf hyh
    rcases Finset.mem_image.mp hyf with ⟨m, hm, rfl⟩
    rcases Finset.mem_image.mp hyh with ⟨x, hx, hhx⟩
    have hd_eq : x.1 = maxSmoothDiv n m := congr_arg Sigma.fst hhx
    have hm_eq : 2 * x.1 * x.2 = m := congr_arg (fun z : Σ _ : ℕ, ℕ ↦ z.2) hhx
    simp only [C₂, D₂, Finset.mem_sigma, Finset.mem_Ioc] at hx
    rcases hx with ⟨⟨hd_gt, hd_sqrt⟩, ⟨hpu, huU⟩⟩
    have h2d_pos : 0 < 2 * x.1 := by omega
    have hpm : p < 2 * x.1 * x.2 := by
      rw [mul_comm (2 * x.1) x.2]
      exact (Nat.div_lt_iff_lt_mul h2d_pos).mp hpu
    have hmU : 2 * x.1 * x.2 ≤ U := by
      rw [mul_comm (2 * x.1) x.2]
      exact (Nat.le_div_iff_mul_le h2d_pos).mp huU
    have hd_sq : x.1 ^ 2 ≤ p / 2 :=
      le_trans (Nat.pow_le_pow_left hd_sqrt 2) (Nat.sqrt_le' (p / 2))
    have h2d_sq : 2 * x.1 * x.1 ≤ p := by
      have h1 : x.1 * x.1 ≤ p / 2 := by simpa [sq] using hd_sq
      have h2 : 2 * (p / 2) ≤ p := by omega
      calc 2 * x.1 * x.1 = 2 * (x.1 * x.1) := by ring
        _ ≤ 2 * (p / 2) := Nat.mul_le_mul_left 2 h1
        _ ≤ p := h2
    have hdu : x.1 < x.2 := (Nat.mul_lt_mul_left h2d_pos).mp (lt_of_le_of_lt h2d_sq hpm)
    have hu_le : x.2 ≤ s + 1 := by
      have hs2d : s + 2 ≤ 2 * x.1 := by omega
      have hmul_lt : (s + 2) * x.2 < (s + 2) * (s + 2) := by
        calc (s + 2) * x.2 ≤ 2 * x.1 * x.2 := Nat.mul_le_mul_right x.2 hs2d
          _ ≤ U := hmU
          _ < (s + 2) ^ 2 := hU_lt
          _ = (s + 2) * (s + 2) := by ring
      have hu_lt : x.2 < s + 2 := (Nat.mul_lt_mul_left (by omega : 0 < s + 2)).mp hmul_lt
      omega
    have hm0 : m ≠ 0 := by omega
    obtain ⟨_, _, _, hd_max⟩ := maxSmoothDiv_dvd_and_le (n := n) hm0
    have hudvd : x.2 ∣ m := ⟨2 * x.1, by rw [← hm_eq]; ring⟩
    have hu_le_max : x.2 ≤ maxSmoothDiv n m := hd_max x.2 hudvd hu_le
    omega
  have hdisj_fh₃ : Disjoint (S_high.image f) (C₃.image h₃) := by
    rw [Finset.disjoint_left]
    intro y hyf hyh
    rcases Finset.mem_image.mp hyf with ⟨m, hm, rfl⟩
    rcases Finset.mem_image.mp hyh with ⟨x, hx, hhx⟩
    have hd_eq : x.1 = maxSmoothDiv n m := congr_arg Sigma.fst hhx
    have hm_eq : 3 * x.1 * x.2 = m := congr_arg (fun z : Σ _ : ℕ, ℕ ↦ z.2) hhx
    simp only [C₃, D₃, Finset.mem_sigma, Finset.mem_filter, Finset.mem_Ioc] at hx
    rcases hx with ⟨⟨hd_gt, hd_sqrt⟩, ⟨⟨hpu, huU⟩, _⟩⟩
    have h3d_pos : 0 < 3 * x.1 := by omega
    have hpm : p < 3 * x.1 * x.2 := by
      rw [mul_comm (3 * x.1) x.2]
      exact (Nat.div_lt_iff_lt_mul h3d_pos).mp hpu
    have hmU : 3 * x.1 * x.2 ≤ U := by
      rw [mul_comm (3 * x.1) x.2]
      exact (Nat.le_div_iff_mul_le h3d_pos).mp huU
    have hd_sq : x.1 ^ 2 ≤ p / 3 :=
      le_trans (Nat.pow_le_pow_left hd_sqrt 2) (Nat.sqrt_le' (p / 3))
    have h3d_sq : 3 * x.1 * x.1 ≤ p := by
      have h1 : x.1 * x.1 ≤ p / 3 := by simpa [sq] using hd_sq
      have h2 : 3 * (p / 3) ≤ p := by omega
      calc 3 * x.1 * x.1 = 3 * (x.1 * x.1) := by ring
        _ ≤ 3 * (p / 3) := Nat.mul_le_mul_left 3 h1
        _ ≤ p := h2
    have hdu : x.1 < x.2 := (Nat.mul_lt_mul_left h3d_pos).mp (lt_of_le_of_lt h3d_sq hpm)
    have hu_le : x.2 ≤ s + 1 := by
      have hs3d : s + 2 ≤ 3 * x.1 := by omega
      have hmul_lt : (s + 2) * x.2 < (s + 2) * (s + 2) := by
        calc (s + 2) * x.2 ≤ 3 * x.1 * x.2 := Nat.mul_le_mul_right x.2 hs3d
          _ ≤ U := hmU
          _ < (s + 2) ^ 2 := hU_lt
          _ = (s + 2) * (s + 2) := by ring
      have hu_lt : x.2 < s + 2 := (Nat.mul_lt_mul_left (by omega : 0 < s + 2)).mp hmul_lt
      omega
    have hm0 : m ≠ 0 := by omega
    obtain ⟨_, _, _, hd_max⟩ := maxSmoothDiv_dvd_and_le (n := n) hm0
    have hudvd : x.2 ∣ m := ⟨3 * x.1, by rw [← hm_eq]; ring⟩
    have hu_le_max : x.2 ≤ maxSmoothDiv n m := hd_max x.2 hudvd hu_le
    omega
  have hdisj_gh₂ : Disjoint (C.image g) (C₂.image h₂) := by
    rw [Finset.disjoint_left]
    intro y hyg hyh
    rcases Finset.mem_image.mp hyg with ⟨x₁, hx₁, rfl⟩
    rcases Finset.mem_image.mp hyh with ⟨x₂, hx₂, hhx⟩
    have hd_eq := congr_arg (fun z : Σ _ : ℕ, ℕ ↦ z.1) hhx
    dsimp [h₂, g] at hd_eq
    have hm_eq : 2 * x₂.1 * x₂.2 = x₁.1 * x₁.2 :=
      congr_arg (fun z : Σ _ : ℕ, ℕ ↦ z.2) hhx
    simp only [C, B, Finset.mem_sigma, Finset.mem_filter, Finset.mem_Ioc] at hx₁
    rcases hx₁ with ⟨⟨hd1_gt, _⟩, ⟨hmax, _⟩, hqP⟩
    have hd1_pos : 0 < x₁.1 := by omega
    rw [hd_eq] at hm_eq
    have hq_eq : x₁.2 = 2 * x₂.2 := by
      apply Nat.mul_left_cancel hd1_pos
      calc x₁.1 * x₁.2 = 2 * x₁.1 * x₂.2 := hm_eq.symm
        _ = x₁.1 * (2 * x₂.2) := by ring
    have hsq : s + 1 < x₁.2 := lt_of_le_of_lt (le_max_left _ _) hmax
    have h2dvd : 2 ∣ x₁.2 := ⟨x₂.2, hq_eq⟩
    have h2eq : 2 = x₁.2 := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hqP).mp h2dvd
    omega
  have hdisj_gh₃ : Disjoint (C.image g) (C₃.image h₃) := by
    rw [Finset.disjoint_left]
    intro y hyg hyh
    rcases Finset.mem_image.mp hyg with ⟨x₁, hx₁, rfl⟩
    rcases Finset.mem_image.mp hyh with ⟨x₂, hx₂, hhx⟩
    have hd_eq := congr_arg (fun z : Σ _ : ℕ, ℕ ↦ z.1) hhx
    dsimp [h₃, g] at hd_eq
    have hm_eq : 3 * x₂.1 * x₂.2 = x₁.1 * x₁.2 :=
      congr_arg (fun z : Σ _ : ℕ, ℕ ↦ z.2) hhx
    simp only [C, B, Finset.mem_sigma, Finset.mem_filter, Finset.mem_Ioc] at hx₁
    rcases hx₁ with ⟨⟨hd1_gt, _⟩, ⟨hmax, _⟩, hqP⟩
    simp only [C₃, D₃, Finset.mem_sigma, Finset.mem_filter, Finset.mem_Ioc] at hx₂
    rcases hx₂ with ⟨⟨hd2_gt, hd2_sqrt⟩, ⟨⟨hpu, _⟩, _⟩⟩
    have hd1_pos : 0 < x₁.1 := by omega
    have h3d_pos : 0 < 3 * x₂.1 := by omega
    have hpm : p < 3 * x₂.1 * x₂.2 := by
      rw [mul_comm (3 * x₂.1) x₂.2]
      exact (Nat.div_lt_iff_lt_mul h3d_pos).mp hpu
    have hd_sq : x₂.1 ^ 2 ≤ p / 3 :=
      le_trans (Nat.pow_le_pow_left hd2_sqrt 2) (Nat.sqrt_le' (p / 3))
    have h3d_sq : 3 * x₂.1 * x₂.1 ≤ p := by
      have h1 : x₂.1 * x₂.1 ≤ p / 3 := by simpa [sq] using hd_sq
      have h2 : 3 * (p / 3) ≤ p := by omega
      calc 3 * x₂.1 * x₂.1 = 3 * (x₂.1 * x₂.1) := by ring
        _ ≤ 3 * (p / 3) := Nat.mul_le_mul_left 3 h1
        _ ≤ p := h2
    have hdu : x₂.1 < x₂.2 := (Nat.mul_lt_mul_left h3d_pos).mp (lt_of_le_of_lt h3d_sq hpm)
    rw [hd_eq] at hm_eq
    have hq_eq : x₁.2 = 3 * x₂.2 := by
      apply Nat.mul_left_cancel hd1_pos
      calc x₁.1 * x₁.2 = 3 * x₁.1 * x₂.2 := hm_eq.symm
        _ = x₁.1 * (3 * x₂.2) := by ring
    have h3dvd : 3 ∣ x₁.2 := ⟨x₂.2, hq_eq⟩
    have h3eq : 3 = x₁.2 := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hqP).mp h3dvd
    omega
  have hdisj_h₂h₃ : Disjoint (C₂.image h₂) (C₃.image h₃) := by
    rw [Finset.disjoint_left]
    intro y hy₂ hy₃
    rcases Finset.mem_image.mp hy₂ with ⟨x₁, hx₁, rfl⟩
    rcases Finset.mem_image.mp hy₃ with ⟨x₂, hx₂, hhx⟩
    have hd_eq := congr_arg (fun z : Σ _ : ℕ, ℕ ↦ z.1) hhx
    dsimp [h₃, h₂] at hd_eq
    have hm_eq : 3 * x₂.1 * x₂.2 = 2 * x₁.1 * x₁.2 :=
      congr_arg (fun z : Σ _ : ℕ, ℕ ↦ z.2) hhx
    simp only [C₂, D₂, Finset.mem_sigma, Finset.mem_Ioc] at hx₁
    simp only [C₃, D₃, Finset.mem_sigma, Finset.mem_filter, Finset.mem_Ioc] at hx₂
    rcases hx₁ with ⟨⟨hd1_gt, _⟩, _⟩
    rcases hx₂ with ⟨_, ⟨_, hodd⟩⟩
    have hd1_pos : 0 < x₁.1 := by omega
    rw [hd_eq] at hm_eq
    have hmul : 3 * x₂.2 = 2 * x₁.2 := by
      apply Nat.mul_left_cancel hd1_pos
      calc x₁.1 * (3 * x₂.2) = 3 * x₁.1 * x₂.2 := by ring
        _ = 2 * x₁.1 * x₁.2 := hm_eq
        _ = x₁.1 * (2 * x₁.2) := by ring
    have h2dvd : 2 ∣ 3 * x₂.2 := ⟨x₁.2, hmul⟩
    rcases (Nat.prime_two.dvd_mul).mp h2dvd with h23 | h2u
    · exact absurd h23 (by decide)
    · exact hodd h2u
  have hunion_sub : S_high.image f ∪ C.image g ∪ C₂.image h₂ ∪ C₃.image h₃ ⊆ T :=
    Finset.union_subset
      (Finset.union_subset (Finset.union_subset hf_sub hg_sub) hh₂_sub) hh₃_sub
  have hle : (S_high.image f ∪ C.image g ∪ C₂.image h₂ ∪ C₃.image h₃).card ≤ T.card :=
    Finset.card_le_card hunion_sub
  have hdisj_12_3 : Disjoint (S_high.image f ∪ C.image g) (C₂.image h₂) :=
    Finset.disjoint_union_left.mpr ⟨hdisj_fh₂, hdisj_gh₂⟩
  have hdisj_123_4 : Disjoint (S_high.image f ∪ C.image g ∪ C₂.image h₂) (C₃.image h₃) :=
    Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨hdisj_fh₃, hdisj_gh₃⟩, hdisj_h₂h₃⟩
  rw [Finset.card_union_eq_card_add_card.mpr hdisj_123_4,
    Finset.card_union_eq_card_add_card.mpr hdisj_12_3,
    Finset.card_union_eq_card_add_card.mpr hdisj_fg,
    Finset.card_image_of_injOn hf_inj, Finset.card_image_of_injOn hg_inj,
    Finset.card_image_of_injOn hh₂_inj, Finset.card_image_of_injOn hh₃_inj,
    hC_card, hC₂_card, hC₃_card, hT_card] at hle
  exact hle

/-- **T81.2 (Linear `≥ 0.2071 s` Guaranteed Upper-Octave Smooth Divisor Collisions)**:
For every `n : ℕ`, the upper-octave smooth collision excess is at least
`Nat.sqrt (nthPrime n / 2) - (Nat.sqrt (nthPrime n) + 1) / 2`. -/
theorem linear_sqrt_le_upper_octave_collisions (n : ℕ) :
    let s := Nat.sqrt (nthPrime n)
    let B := Finset.Ioc ((s + 1) / 2) (s + 1)
    let S_high := (andricaSmoothSet n).filter (fun m ↦ (s + 1) / 2 < maxSmoothDiv n m)
    Nat.sqrt (nthPrime n / 2) - (s + 1) / 2 ≤
      ∑ m ∈ S_high, ((B.filter (fun d ↦ d ∣ m)).card - 1) := by
  dsimp only
  have hle := upper_octave_smooth_add_cofactor_add_collisions_le n
  have heq := upper_octave_smooth_add_cofactor_add_collisions_eq n
  dsimp only at heq
  have hsum_le :
      ∑ d ∈ Finset.Ioc ((Nat.sqrt (nthPrime n) + 1) / 2) (Nat.sqrt (nthPrime n / 2)),
        (counterexampleUpper n / (2 * d) - nthPrime n / (2 * d)) ≤
      ∑ m ∈ (andricaSmoothSet n).filter
          (fun m ↦ (Nat.sqrt (nthPrime n) + 1) / 2 < maxSmoothDiv n m),
        (((Finset.Ioc ((Nat.sqrt (nthPrime n) + 1) / 2) (Nat.sqrt (nthPrime n) + 1)).filter
          (fun d ↦ d ∣ m)).card - 1) := by
    omega
  have hcard :
      Nat.sqrt (nthPrime n / 2) - (Nat.sqrt (nthPrime n) + 1) / 2 =
        ∑ _d ∈ Finset.Ioc ((Nat.sqrt (nthPrime n) + 1) / 2) (Nat.sqrt (nthPrime n / 2)), 1 := by
    rw [Finset.sum_const, smul_eq_mul, mul_one, Nat.card_Ioc]
  rw [hcard]
  refine le_trans (Finset.sum_le_sum fun d hd ↦ ?_) hsum_le
  exact one_le_div_two_mul_sub_of_mem_even_collision_band hd

end Andrica
