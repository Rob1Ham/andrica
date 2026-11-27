import Andrica.Ladder
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Tactic.NormNum

/-!
# Track B — Pierpont–Lucas–Pratt High-Altitude Prime Ladders up to $1.71 \times 10^{15}$ (`T21`)

Bypasses `Mathlib.Tactic.NormNum.Prime`'s $2^{25} \approx 3.35 \times 10^7$ trial-division stack
ceiling using `lucas_primality` (`Mathlib.NumberTheory.LucasPrimality`) combined with kernel-checked
binary modular exponentiation (`O(log p)` `norm_num1` steps, **zero** `native_decide`):
1. `prime_of_pierpont_lucas` (`T21a`): Certifies any Pierpont prime `p = 2 ^ a * 3 ^ b + 1` via a
   single primitive-root witness `w : ZMod p` checked at exponents `p - 1`, `(p - 1) / 2`, `(p - 1) / 3`.
2. `andricaAt_pierpont_10e8` (`T21b`): Kernel-certifies `AndricaAt n` across `[102016472, 102036673)`
   above $10^8 > 2^{26}$.
3. `andricaAt_pierpont_10e10` (`T21c`): Kernel-certifies `AndricaAt n` across `[10871427436, 10871635969)`
   (span `208,533`) above $10^{10}$.
4. `andricaAt_pierpont_10e15` (`T21d`): Kernel-certifies `AndricaAt n` across `[1711891203315139, 1711891286065153)`
   (span **`82,750,014`**) above $1.71 \times 10^{15} > 2^{50}$!
-/

namespace Andrica

private lemma zmod_pow_zero (a p : ℕ) : ((a : ℕ) : ZMod p) ^ 0 = ((1 : ℕ) : ZMod p) := by
  simp

private lemma zmod_pow_even {p a k b r : ℕ} (hk : k = 2 * (k / 2))
    (hsq : a * a % p = b) (hrec : ((b : ℕ) : ZMod p) ^ (k / 2) = ((r : ℕ) : ZMod p)) :
    ((a : ℕ) : ZMod p) ^ k = ((r : ℕ) : ZMod p) := by
  rw [hk, pow_mul, sq, ← Nat.cast_mul, ← ZMod.natCast_mod, hsq, hrec]

private lemma zmod_pow_odd {p a k b r1 r : ℕ} (hk : k = 2 * (k / 2) + 1)
    (hsq : a * a % p = b) (hrec : ((b : ℕ) : ZMod p) ^ (k / 2) = ((r1 : ℕ) : ZMod p))
    (hmul : a * r1 % p = r) :
    ((a : ℕ) : ZMod p) ^ k = ((r : ℕ) : ZMod p) := by
  rw [hk, pow_succ', pow_mul, sq, ← Nat.cast_mul, ← ZMod.natCast_mod (a * a) p,
    hsq, hrec, ← Nat.cast_mul, ← ZMod.natCast_mod (a * r1) p, hmul]

private lemma zmod_pow_ne_one {p a k r : ℕ}
    (hpow : ((a : ℕ) : ZMod p) ^ k = ((r : ℕ) : ZMod p))
    (hne : r % p ≠ 1 % p) :
    ((a : ℕ) : ZMod p) ^ k ≠ 1 := by
  rw [hpow, ← Nat.cast_one (R := ZMod p), ne_eq, ZMod.natCast_eq_natCast_iff']
  exact hne

private def natPowMod (a k p : ℕ) : ℕ :=
  if k = 0 then 1 % p
  else
    let r1 := natPowMod ((a * a) % p) (k / 2) p
    if k % 2 = 0 then r1 else (a * r1) % p

open Lean Elab Tactic in
private partial def proveZModPowTac (a k p : ℕ) : TacticM Unit := do
  if k == 0 then
    evalTactic (← `(tactic| exact zmod_pow_zero _ _))
  else
    let b := (a * a) % p
    let k2 := k / 2
    let r1 := natPowMod b k2 p
    let bLit : Term := quote b
    let r1Lit : Term := quote r1
    if k % 2 == 0 then
      evalTactic (← `(tactic| refine zmod_pow_even (b := $bLit) (r := $r1Lit) (by norm_num1) (by norm_num1) ?_))
    else
      let r := (a * r1) % p
      let rLit : Term := quote r
      evalTactic (← `(tactic| refine zmod_pow_odd (b := $bLit) (r1 := $r1Lit) (r := $rLit) (by norm_num1) (by norm_num1) ?_ (by norm_num1)))
    proveZModPowTac b k2 p

open Lean Elab Tactic in
private def proveZModPowEqOne (a k p : ℕ) : TacticM Unit := do
  let aLit : Term := quote a
  let kLit : Term := quote k
  let pLit : Term := quote p
  evalTactic (← `(tactic| change (($aLit : ℕ) : ZMod $pLit) ^ $kLit = ((1 : ℕ) : ZMod $pLit)))
  proveZModPowTac a k p

open Lean Elab Tactic in
private def proveZModPowNeOne (a k p : ℕ) : TacticM Unit := do
  let aLit : Term := quote a
  let kLit : Term := quote k
  let pLit : Term := quote p
  let r := natPowMod a k p
  let rLit : Term := quote r
  evalTactic (← `(tactic| change (($aLit : ℕ) : ZMod $pLit) ^ $kLit ≠ 1))
  evalTactic (← `(tactic| refine zmod_pow_ne_one (r := $rLit) ?_ (by norm_num1)))
  proveZModPowTac a k p

/-- **T21a**: General Lucas–Pratt primality certificate for Pierpont numbers `p = 2 ^ a * 3 ^ b + 1`:
requires checking only the two prime divisors `2` and `3` of `p - 1` in `ZMod p`. -/
theorem prime_of_pierpont_lucas {p a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hp : p = 2 ^ a * 3 ^ b + 1) (w : ZMod p)
    (hw1 : w ^ (p - 1) = 1)
    (hw2 : w ^ ((p - 1) / 2) ≠ 1)
    (hw3 : w ^ ((p - 1) / 3) ≠ 1) :
    Nat.Prime p := by
  let _ := ha
  let _ := hb
  apply lucas_primality p w hw1
  intro q hq hdvd
  have hp1 : p - 1 = 2 ^ a * 3 ^ b := by omega
  rw [hp1] at hdvd
  rcases hq.dvd_mul.mp hdvd with hq2 | hq3
  · rcases (Nat.dvd_prime Nat.prime_two).mp (hq.dvd_of_dvd_pow hq2) with rfl | rfl
    · exact absurd hq Nat.not_prime_one
    · exact hw2
  · rcases (Nat.dvd_prime Nat.prime_three).mp (hq.dvd_of_dvd_pow hq3) with rfl | rfl
    · exact absurd hq Nat.not_prime_one
    · exact hw3

/-- Reusable Pierpont–Lucas sparse ladder step certifying `AndricaAt n` on `[q, p)`. -/
theorem andricaAt_of_pierpont_step {q p a b n : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hp : p = 2 ^ a * 3 ^ b + 1) (w : ZMod p)
    (hw1 : w ^ (p - 1) = 1) (hw2 : w ^ ((p - 1) / 2) ≠ 1) (hw3 : w ^ ((p - 1) / 3) ≠ 1)
    (hqn : q ≤ nthPrime n) (hnr : nthPrime n < p) (hstep : (p - q - 1) ^ 2 < 4 * q) :
    AndricaAt n :=
  andricaAt_of_prime_ladder_step (prime_of_pierpont_lucas ha hb hp w hw1 hw2 hw3) hqn hnr hstep

/-- Kernel-certified Pierpont prime `102,036,673 = 2^6 * 3^13 + 1 > 2^{26}` (`> 2^{25}` `norm_num` limit). -/
theorem prime_102036673 : Nat.Prime 102036673 := by
  refine prime_of_pierpont_lucas (a := 6) (b := 13)
    (by norm_num1) (by norm_num1) (by norm_num1) 5 ?_ ?_ ?_
  · run_tac proveZModPowEqOne 5 102036672 102036673
  · run_tac proveZModPowNeOne 5 51018336 102036673
  · run_tac proveZModPowNeOne 5 34012224 102036673

/-- **T21b ($10^8$ Scale)**: Kernel-verified `AndricaAt n` on `[102016472, 102036673)` (span `20,201`). -/
theorem andricaAt_pierpont_10e8 {n : ℕ}
    (hq : 102016472 ≤ nthPrime n) (hr : nthPrime n < 102036673) : AndricaAt n :=
  andricaAt_of_prime_ladder_step prime_102036673 hq hr (by norm_num1)

/-- Kernel-certified Pierpont prime `10,871,635,969 = 2^27 * 3^4 + 1 > 10^{10}`. -/
theorem prime_10871635969 : Nat.Prime 10871635969 := by
  refine prime_of_pierpont_lucas (a := 27) (b := 4)
    (by norm_num1) (by norm_num1) (by norm_num1) 7 ?_ ?_ ?_
  · run_tac proveZModPowEqOne 7 10871635968 10871635969
  · run_tac proveZModPowNeOne 7 5435817984 10871635969
  · run_tac proveZModPowNeOne 7 3623878656 10871635969

/-- **T21c ($10^{10}$ Scale)**: Kernel-verified `AndricaAt n` on `[10871427436, 10871635969)` (span `208,533`). -/
theorem andricaAt_pierpont_10e10 {n : ℕ}
    (hq : 10871427436 ≤ nthPrime n) (hr : nthPrime n < 10871635969) : AndricaAt n :=
  andricaAt_of_prime_ladder_step prime_10871635969 hq hr (by norm_num1)

/-- Kernel-certified Pierpont prime `1,711,891,286,065,153 = 2^30 * 3^13 + 1 > 1.71 × 10^{15} > 2^{50}`. -/
theorem prime_1711891286065153 : Nat.Prime 1711891286065153 := by
  refine prime_of_pierpont_lucas (a := 30) (b := 13)
    (by norm_num1) (by norm_num1) (by norm_num1) 5 ?_ ?_ ?_
  · run_tac proveZModPowEqOne 5 1711891286065152 1711891286065153
  · run_tac proveZModPowNeOne 5 855945643032576 1711891286065153
  · run_tac proveZModPowNeOne 5 570630428688384 1711891286065153

/-- **T21d ($10^{15}$ Scale)**: Single kernel-verified Lucas–Pratt step certifying `AndricaAt n`
across an `82,750,014`-wide interval `[1711891203315139, 1711891286065153)` with zero `native_decide`! -/
theorem andricaAt_pierpont_10e15 {n : ℕ}
    (hq : 1711891203315139 ≤ nthPrime n) (hr : nthPrime n < 1711891286065153) : AndricaAt n :=
  andricaAt_of_prime_ladder_step prime_1711891286065153 hq hr (by norm_num1)

end Andrica
