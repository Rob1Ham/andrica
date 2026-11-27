import Andrica.Verified
import Mathlib.NumberTheory.LucasPrimality

/-!
# Task T21 — Pierpont–Lucas–Pratt Certificates up to $1.7 \times 10^{15}$ & Contiguous `250,000` Ladder

1. **Part A (`PrattLadder`)**: Proves `prime_of_pierpont_lucas` (`p = 2^a * 3^b + 1` via
   `lucas_primality` in `ZMod p`) and kernel-certifies (`proved`, zero `native_decide`) high-altitude
   Andrica prime-ladder intervals at $10^8$, $10^{10}$, and $1.71 \times 10^{15} > 2^{50}$
   (far beyond `norm_num`'s $2^{25} \approx 3.35 \times 10^7$ primality limit!).
2. **Part B (`Verified` 250k Extension)**: Extends our contiguous kernel-verified sparse prime
   ladder from `100,393` all the way past `250,000` (`250,871`, covering the first `22,044` primes)
   in 3 shallow `run_tac` chunks (`zero` `native_decide`).
-/

namespace Andrica

/-! ### Part A — Pierpont–Lucas–Pratt High-Altitude Prime Ladders (`10^8` to `1.7 × 10^15`) -/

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

/-! ### Part B — Contiguous Sparse Prime Ladder Extension `100,393 → 250,871` (`250,000` Milestone) -/

theorem andricaAt_of_nthPrime_lt_142939 {n : ℕ} (hn : nthPrime n < 142939) : AndricaAt n := by
  revert hn
  open Lean Elab Tactic in
  run_tac do
    for i in [142189, 141439, 140689, 139943, 139201, 138469, 137737, 136999, 136261, 135533, 134807, 134081, 133351, 132647, 131927, 131203, 130489, 129769, 129061, 128351, 127649, 126943, 126233, 125527, 124823, 124139, 123439, 122743, 122053, 121357, 120671, 119983, 119299, 118621, 117937, 117269, 116593, 115933, 115279, 114617, 113957, 113287, 112643, 111977, 111317, 110651, 109987, 109331, 108677, 108023, 107377, 106781, 106129, 105499, 104851, 104207, 103573, 102931, 102301, 101663, 101027, 100393] do
      let i : Term := quote i
      evalTactic <| ←
        `(tactic| refine andricaAt_below_step (q := $i) (by norm_num1) (by norm_num1) ?_)
  exact andricaAt_of_nthPrime_lt_100393

theorem andricaAt_of_nthPrime_lt_193201 {n : ℕ} (hn : nthPrime n < 193201) : AndricaAt n := by
  revert hn
  open Lean Elab Tactic in
  run_tac do
    for i in [192323, 191453, 190583, 189713, 188843, 187987, 187141, 186283, 185429, 184571, 183713, 182857, 182009, 181157, 180331, 179483, 178643, 177823, 176989, 176161, 175327, 174491, 173659, 172829, 172001, 171179, 170371, 169553, 168737, 167917, 167099, 166289, 165479, 164677, 163871, 163063, 162257, 161453, 160651, 159857, 159059, 158269, 157489, 156707, 155921, 155153, 154373, 153589, 152821, 152041, 151279, 150503, 149731, 148961, 148207, 147457, 146701, 145949, 145193, 144439, 143687, 142939] do
      let i : Term := quote i
      evalTactic <| ←
        `(tactic| refine andricaAt_below_step (q := $i) (by norm_num1) (by norm_num1) ?_)
  exact andricaAt_of_nthPrime_lt_142939

theorem andricaAt_of_nthPrime_lt_250871 {n : ℕ} (hn : nthPrime n < 250871) : AndricaAt n := by
  revert hn
  open Lean Elab Tactic in
  run_tac do
    for i in [249881, 248909, 247913, 246931, 245941, 244957, 243973, 242989, 242009, 241037, 240059, 239081, 238109, 237137, 236167, 235211, 234259, 233297, 232333, 231379, 230431, 229487, 228539, 227593, 226643, 225697, 224771, 223849, 222953, 222023, 221087, 220151, 219217, 218287, 217411, 216481, 215563, 214639, 213721, 212801, 211891, 211007, 210101, 209189, 208277, 207367, 206461, 205559, 204679, 203789, 202889, 202001, 201121, 200231, 199343, 198461, 197573, 196699, 195817, 194933, 194071, 193201] do
      let i : Term := quote i
      evalTactic <| ←
        `(tactic| refine andricaAt_below_step (q := $i) (by norm_num1) (by norm_num1) ?_)
  exact andricaAt_of_nthPrime_lt_193201

/-- **T21e (Track B — `250,000` Contiguous Ladder Milestone)**: Kernel-verified (`proved`, zero
`native_decide`) Sparse Prime Ladder certifying `AndricaAt n` for every prime `nthPrime n < 250000`
(covering the first `22,044` primes in `513` rungs). -/
theorem andricaAt_of_nthPrime_lt_250000 {n : ℕ} (hn : nthPrime n < 250000) :
    AndricaAt n :=
  andricaAt_of_nthPrime_lt_250871 (by omega)

end Andrica
