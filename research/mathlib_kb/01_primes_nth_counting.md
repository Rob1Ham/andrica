# 01 — `Nat.nth`, Primes, and Prime Counting (`π`, `π'`)

## 1. Enumerating Primes (`Mathlib.Data.Nat.Prime.Nth`, `Mathlib.Data.Nat.Nth`)

Mathlib enumerates primes 0-indexed via `Nat.nth Nat.Prime : ℕ → ℕ`.

### Small Values (`@[simp]`, `Mathlib.Data.Nat.Prime.Nth`)
- `Nat.nth_prime_zero_eq_two : Nat.nth Nat.Prime 0 = 2`
- `Nat.nth_prime_one_eq_three : Nat.nth Nat.Prime 1 = 3`
- `Nat.nth_prime_two_eq_five : Nat.nth Nat.Prime 2 = 5`
- `Nat.nth_prime_three_eq_seven : Nat.nth Nat.Prime 3 = 7`
- `Nat.nth_prime_four_eq_eleven : Nat.nth Nat.Prime 4 = 11`

### Core `Nat.nth` Order & Minimality Lemmas (`Mathlib.Data.Nat.Nth`, `Mathlib.NumberTheory.PrimeCounting`)
Instantiate `hf : (Set.ofPred Nat.Prime).Infinite` with `Nat.infinite_setOfPred_prime`:

- `Nat.prime_nth_prime (n : ℕ) : Nat.Prime (Nat.nth Nat.Prime n)` (`@[simp]`)
- `Nat.add_two_le_nth_prime (n : ℕ) : n + 2 ≤ Nat.nth Nat.Prime n`
- `Nat.nth_strictMono (hf) : StrictMono (Nat.nth p)`
- `Nat.nth_monotone (hf) : Monotone (Nat.nth p)`
- `Nat.nth_lt_nth (hf) {k n : ℕ} : Nat.nth p k < Nat.nth p n ↔ k < n`
- `Nat.nth_le_nth (hf) {k n : ℕ} : Nat.nth p k ≤ Nat.nth p n ↔ k ≤ n`
- **`Nat.nth_add_one_le_iff`** *(Crucial for upper-bounding $p_{n+1}$ by any prime $q > p_n$!)*:
  ```lean
  theorem Nat.nth_add_one_le_iff (hp : (Set.ofPred p).Infinite) {n q : ℕ} (hq : p q) :
      Nat.nth p (n + 1) ≤ q ↔ Nat.nth p n < q
  ```
  *Why this matters for Andrica*: Whenever we exhibit ANY prime $q > p_n$ (from Bertrand, `WeakPNT`, `exists_prime_of_theta_lt`, or a sparse prime ladder), `Nat.nth_add_one_le_iff Nat.infinite_setOfPred_prime hq` immediately yields `p_{n+1} ≤ q` in one step!
- `Nat.le_nth_of_lt_nth_succ {k a : ℕ} (h : a < Nat.nth p (k + 1)) (ha : p a) : a ≤ Nat.nth p k`

### Galois Insertion between `Nat.count` and `Nat.nth`
- `Nat.giCountNth (hp) : GaloisInsertion (Nat.count p) (Nat.nth p)`
- `Nat.gc_count_nth (hp) : GaloisConnection (Nat.count p) (Nat.nth p)`
- `Nat.count_nth_of_infinite (hp) (n : ℕ) : Nat.count p (Nat.nth p n) = n`
- `Nat.nth_count {n : ℕ} (hpn : p n) : Nat.nth p (Nat.count p n) = n` (`@[simp]`)
- `Nat.count_le_iff_le_nth (hp) {a b : ℕ} : Nat.count p a ≤ b ↔ a ≤ Nat.nth p b`
- `Nat.lt_nth_iff_count_lt (hp) {a b : ℕ} : a < Nat.count p b ↔ Nat.nth p a < b`

## 2. Prime Counting Functions (`Mathlib.NumberTheory.PrimeCounting`)

With `open scoped Nat.Prime`:
- `π' n` = `Nat.primeCounting' n` = `Nat.count Nat.Prime n` (number of primes **strictly less** than `n`).
- `π n` = `Nat.primeCounting n` = `π' (n + 1)` (number of primes **$\le n$**).

### Key Identities & Bounds
- `Nat.primeCounting'_nth_eq (n : ℕ) : π' (Nat.nth Nat.Prime n) = n` (`@[simp]`)
- `Nat.primesBelow (n : ℕ) : Finset ℕ` (`{p ∈ range n | p.Prime}`), `#n.primesBelow = π' n` (`primesBelow_card_eq_primeCounting'`).
- `Nat.primesLE (n : ℕ) : Finset ℕ` (`primesBelow (n + 1)`), `#(primesLE n) = π n` (`primesLE_card_eq_primeCounting`).
- `Nat.monotone_primeCounting : Monotone π` and `Nat.tendsto_primeCounting : Tendsto π atTop atTop`.
- `Nat.primeCounting_add_le {a k : ℕ} (h0 : a ≠ 0) (h1 : a ≤ k) (n : ℕ) : π (k + n) ≤ π k + totient a * (n / a + 1)` (elementary modular sieve bound on primes in intervals of length `n`).
