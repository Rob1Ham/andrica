import Andrica.Ladder
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.NormNum.Result

/-!
# Track B — Recursive `PrattTree`, `pratt_prime` Tactic & `@[norm_num Nat.Prime _]` Verifier (`T24`, `T26`)

Completes **both** open `## TODO` items in `Mathlib.NumberTheory.LucasPrimality`
(*"Write a tactic that uses this theorem to generate Pratt primality certificates"* AND
*"Integrate Pratt primality certificates into the `norm_num` primality verifier"*):
1. Defines an explicit mutual inductive recursive certificate tree `PrattTree` / `PrattBranches`
   for **arbitrary** primes `p` (with arbitrary prime-power factorizations of `p - 1`) and proves
   its kernel soundness theorem `PrattTree.prime`.
2. Implements the automatic Lean 4 tactic `pratt_prime` (`elab "pratt_prime" : tactic`) AND
   registers `@[norm_num Nat.Prime _] def evalNatPrimePratt : Mathlib.Meta.NormNum.NormNumExt`
   (backed by deterministic Miller–Rabin + Pollard's rho + recursive Pratt proof generation for
   `n ≥ 100,000`, delegating `< 100,000` to `evalNatPrime`) with **zero `native_decide`** and
   **zero kernel stack overflow above $2^{25}$**!
3. Certifies arbitrary non-Pierpont primes (`10^8 + 7`, `10^9 + 7` at depth 2, `10^9 + 9`),
   refutes composite `10^{12} + 1` `by norm_num`, and proves contiguous arbitrary-prime sparse
   ladder windows at **`10^9`** (`[1_000_000_000, 1_000_252_951)`, span `252,951`) AND **`10^{12}`**
   (`[1_000_000_000_000, 1_000_005_999_869)`, span `5,999,869`)!
-/

namespace Andrica

/-! ### 1. Explicit Recursive `PrattTree` Data Structure & Soundness Theorem -/

mutual
/-- Recursive Lucas–Pratt primality certificate tree for arbitrary primes. -/
inductive PrattTree : Type
  | leaf (p : ℕ) : PrattTree
  | node (p w : ℕ) (branches : PrattBranches) : PrattTree

/-- Prime-power factorization branches `(q_i, e_i)` for `p - 1 = ∏ q_i ^ e_i`. -/
inductive PrattBranches : Type
  | nil : PrattBranches
  | cons (cert : PrattTree) (exp : ℕ) (rest : PrattBranches) : PrattBranches
end

/-- Target natural number certified prime by a `PrattTree`. -/
def PrattTree.target : PrattTree → ℕ
  | .leaf p => p
  | .node p _ _ => p

/-- Product `∏ q_i ^ e_i` represented by `PrattBranches`. -/
def PrattBranches.prod : PrattBranches → ℕ
  | .nil => 1
  | .cons c e rest => c.target ^ e * rest.prod

mutual
/-- Proposition-level validity of a recursive `PrattTree`. -/
def PrattTree.Valid : PrattTree → Prop
  | .leaf p => Nat.Prime p
  | .node p w bs =>
      p - 1 = bs.prod ∧
      ((w : ZMod p) ^ (p - 1) = 1) ∧
      PrattBranches.Valid p (w : ZMod p) bs

/-- Validity of each prime-power factor branch `(q_i, e_i)` with respect to `(p, w)`. -/
def PrattBranches.Valid (p : ℕ) (w : ZMod p) : PrattBranches → Prop
  | .nil => True
  | .cons c _ rest =>
      c.Valid ∧ (w ^ ((p - 1) / c.target) ≠ 1) ∧ PrattBranches.Valid p w rest
end

mutual
/-- **T24a (Soundness of General Recursive Pratt Certificate Trees)**: Every valid `PrattTree`
certifies that its target integer is prime. -/
theorem PrattTree.prime (t : PrattTree) (ht : t.Valid) : Nat.Prime t.target :=
  match t, ht with
  | .leaf _, ht => ht
  | .node p w bs, ⟨hprod, hw1, hbs⟩ => by
      refine lucas_primality p (w : ZMod p) hw1 (fun q hq hdvd => ?_)
      rw [hprod] at hdvd
      exact PrattBranches.checked p (w : ZMod p) bs hbs q hq hdvd

theorem PrattBranches.checked (p : ℕ) (w : ZMod p)
    (bs : PrattBranches) (hbs : PrattBranches.Valid p w bs)
    (q : ℕ) (hq : Nat.Prime q) (hdvd : q ∣ bs.prod) :
    w ^ ((p - 1) / q) ≠ 1 :=
  match bs, hbs, hdvd with
  | .nil, _, hdvd => absurd (Nat.dvd_one.mp hdvd) hq.ne_one
  | .cons c _ rest, ⟨hc, hne, hrest⟩, hdvd => by
      rcases hq.dvd_mul.mp hdvd with h1 | h2
      · rcases (Nat.dvd_prime (PrattTree.prime c hc)).mp (hq.dvd_of_dvd_pow h1) with rfl | rfl
        · exact absurd hq Nat.not_prime_one
        · exact hne
      · exact PrattBranches.checked p w rest hrest q hq h2
end

/-! ### 2. Kernel Combinators, Fast Pollard-Rho Factorizer & `pratt_prime` / `@[norm_num]` -/

/-- Auxiliary predicate: `w ^ ((p - 1) / q) ≠ 1` holds for every prime divisor `q` of `m`. -/
def AllPrimeDivisorsChecked (p : ℕ) (w : ZMod p) (m : ℕ) : Prop :=
  ∀ q : ℕ, q.Prime → q ∣ m → w ^ ((p - 1) / q) ≠ 1

theorem allPrimeDivisorsChecked_one (p : ℕ) (w : ZMod p) :
    AllPrimeDivisorsChecked p w 1 := by
  intro q hq hdvd
  exact absurd (Nat.dvd_one.mp hdvd) hq.ne_one

theorem allPrimeDivisorsChecked_mul_pow {p q e m : ℕ} {w : ZMod p}
    (hq : Nat.Prime q) (hwq : w ^ ((p - 1) / q) ≠ 1)
    (hrest : AllPrimeDivisorsChecked p w m) :
    AllPrimeDivisorsChecked p w (q ^ e * m) := by
  intro r hr hdvd
  rcases hr.dvd_mul.mp hdvd with h1 | h2
  · rcases (Nat.dvd_prime hq).mp (hr.dvd_of_dvd_pow h1) with rfl | rfl
    · exact absurd hr Nat.not_prime_one
    · exact hwq
  · exact hrest r hr h2

/-- **T24b**: Kernel entry point for `pratt_prime` reducing `Nat.Prime p` to `p - 1 = m`,
`(w : ZMod p) ^ (p - 1) = 1`, and `AllPrimeDivisorsChecked p w m`. -/
theorem prime_of_pratt_factors {p w m : ℕ}
    (hm : p - 1 = m) (hw1 : ((w : ℕ) : ZMod p) ^ (p - 1) = 1)
    (hall : AllPrimeDivisorsChecked p ((w : ℕ) : ZMod p) m) :
    Nat.Prime p := by
  refine lucas_primality p ((w : ℕ) : ZMod p) hw1 (fun q hq hdvd => ?_)
  rw [hm] at hdvd
  exact hall q hq hdvd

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

private partial def decomposeTwo (d s : ℕ) : ℕ × ℕ :=
  if d > 0 && d % 2 == 0 then decomposeTwo (d / 2) (s + 1) else (d, s)

private def mrCheckBase (n d s a : ℕ) : Bool :=
  if a % n == 0 then true
  else
    let x := natPowMod a d n
    if x == 1 || x == n - 1 then true
    else
      let rec loop (r : ℕ) (x : ℕ) : Bool :=
        match r with
        | 0 => false
        | r' + 1 =>
          let x' := (x * x) % n
          if x' == n - 1 then true
          else if x' == 1 then false
          else loop r' x'
      loop (s - 1) x

/-- Deterministic Miller–Rabin for all `n < 3.317 × 10^{24}` (first 12 prime bases). -/
private def isProbablePrime (n : ℕ) : Bool :=
  if n < 2 then false
  else if n == 2 || n == 3 then true
  else if n % 2 == 0 then false
  else
    let (d, s) := decomposeTwo (n - 1) 0
    [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37].all (mrCheckBase n d s)

private partial def findSmallDivisor (n d limit : ℕ) : Option ℕ :=
  if d * d > n || d > limit then none
  else if n % d == 0 then some d
  else findSmallDivisor n (if d == 2 then 3 else d + 2) limit

private partial def pollardRhoLoop (n c x y d steps : ℕ) : ℕ :=
  if steps == 0 then 0
  else if d == 1 then
    let x' := (x * x + c) % n
    let y1 := (y * y + c) % n
    let y' := (y1 * y1 + c) % n
    let diff := if x' >= y' then x' - y' else y' - x'
    let d' := Nat.gcd diff n
    pollardRhoLoop n c x' y' d' (steps - 1)
  else d

private partial def pollardRho (n : ℕ) : Option ℕ :=
  let rec tryC (c x0 : ℕ) : Option ℕ :=
    if c > 50 then none
    else
      let d := pollardRhoLoop n c x0 x0 1 200000
      if 1 < d && d < n then some d
      else tryC (c + 1) (x0 + 1)
  tryC 1 2

private def findFactorFast (n : ℕ) : Option ℕ :=
  if n < 4 then none
  else
    match findSmallDivisor n 2 1000 with
    | some d => some d
    | none =>
      if isProbablePrime n then none
      else
        match pollardRho n with
        | some d => some d
        | none => findSmallDivisor n 1001 n

private partial def extractFactor (d n acc : ℕ) : ℕ × ℕ :=
  if n % d == 0 then extractFactor d (n / d) (acc + 1)
  else (acc, n)

private partial def factorLoopSmall (d n : ℕ) (acc : List (ℕ × ℕ)) : List (ℕ × ℕ) × ℕ :=
  if n <= 1 then (acc.reverse, 1)
  else if d * d > n then (((n, 1) :: acc).reverse, 1)
  else if d > 1000 then (acc.reverse, n)
  else if n % d == 0 then
    let (e, n') := extractFactor d n 0
    factorLoopSmall (if d == 2 then 3 else d + 2) n' ((d, e) :: acc)
  else
    factorLoopSmall (if d == 2 then 3 else d + 2) n acc

private def insertPrimeFactor (q : ℕ) : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => [(q, 1)]
  | (q', e) :: rest =>
    if q == q' then (q', e + 1) :: rest
    else if q < q' then (q, 1) :: (q', e) :: rest
    else (q', e) :: insertPrimeFactor q rest

private partial def splitPrimes (n : ℕ) (acc : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  if n <= 1 then acc
  else
    match findFactorFast n with
    | none => insertPrimeFactor n acc
    | some d =>
      let acc' := splitPrimes d acc
      splitPrimes (n / d) acc'

private def factorizeNat (n : ℕ) : List (ℕ × ℕ) :=
  let (smallFacs, rem) := factorLoopSmall 2 n []
  if rem <= 1 then smallFacs
  else smallFacs ++ splitPrimes rem []

private partial def findWitnessAux (p : ℕ) (qs : List ℕ) (w : ℕ) : ℕ :=
  if w >= p then 0
  else
    let ok1 := natPowMod w (p - 1) p == 1
    let ok2 := qs.all fun q => natPowMod w ((p - 1) / q) p != 1
    if ok1 && ok2 then w
    else findWitnessAux p qs (w + 1)

private def findWitness (p : ℕ) (qs : List ℕ) : ℕ :=
  findWitnessAux p qs 2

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

open Lean Elab Tactic in
private def solveFirstGoal (tac : TacticM Unit) : TacticM Unit := do
  let g :: gs ← getGoals | throwError "pratt_prime: no goals remaining"
  setGoals [g]
  tac
  let rem ← getGoals
  if !rem.isEmpty then
    throwError "pratt_prime: tactic failed to close subgoal"
  setGoals gs

open Lean Elab Tactic in
private partial def provePrattPrimeTac (p : ℕ) : TacticM Unit := do
  if p < 1000 then
    evalTactic (← `(tactic| norm_num1))
  else
    let facs := factorizeNat (p - 1)
    let w := findWitness p (facs.map Prod.fst)
    if w == 0 then
      throwError "pratt_prime: failed to find primitive root witness for {p} (is {p} prime?)"
    let wLit : Term := quote w
    let oneTerm : Term := quote (1 : ℕ)
    let mTerm ← facs.foldrM (fun (q, e) acc => do
      let qLit : Term := quote q
      let eLit : Term := quote e
      `($qLit ^ $eLit * $acc)) oneTerm
    evalTactic (← `(tactic| refine prime_of_pratt_factors (w := $wLit) (m := $mTerm) (by norm_num1) ?_ ?_))
    solveFirstGoal (proveZModPowEqOne w (p - 1) p)
    for (q, e) in facs do
      let qLit : Term := quote q
      let eLit : Term := quote e
      evalTactic (← `(tactic| refine allPrimeDivisorsChecked_mul_pow (q := $qLit) (e := $eLit) ?_ ?_ ?_))
      solveFirstGoal (provePrattPrimeTac q)
      solveFirstGoal (proveZModPowNeOne w ((p - 1) / q) p)
    evalTactic (← `(tactic| exact allPrimeDivisorsChecked_one _ _))

open Lean Elab Tactic in
elab "pratt_prime" : tactic => do
  let goal ← getMainTarget >>= instantiateMVars
  let .app (.const ``Nat.Prime _) pExpr := goal
    | throwError "pratt_prime: expected goal `Nat.Prime p`, got {goal}"
  let some p := pExpr.nat?
    | throwError "pratt_prime: expected a natural number literal in {goal}"
  solveFirstGoal (provePrattPrimeTac p)

/-! ### 3. Arbitrary Non-Pierpont Primes & Contiguous `10^9` Multi-Rung Ladder -/

/-- **T24c**: Arbitrary non-Pierpont prime `100,000,007 = 10^8 + 7` (`p - 1 = 2 * 491 * 101833`),
above `norm_num`'s $2^{25}$ limit, certified automatically `by pratt_prime`! -/
theorem prime_100000007 : Nat.Prime 100000007 := by
  pratt_prime

/-- **T24d**: Famous prime `1,000,000,007 = 10^9 + 7` (`p - 1 = 2 * 500,000,003`, where
`500,000,003 > 2^{28}` forces a **depth-2 recursive Pratt tree**!), certified `by pratt_prime`! -/
theorem prime_1000000007 : Nat.Prime 1000000007 := by
  pratt_prime

/-- **T24e**: Prime `1,000,000,009 = 10^9 + 9` (`p - 1 = 2^3 * 3^2 * 7 * 109^2 * 167`, 5 branches),
certified `by pratt_prime`! -/
theorem prime_1000000009 : Nat.Prime 1000000009 := by
  pratt_prime

/-- **T24f (Contiguous Multi-Rung `10^9` Pratt Sparse Prime Ladder)**: Certifies `AndricaAt n` for
**every prime `1,000,000,000 ≤ nthPrime n < 1,000,252,951`** (span `252,951` starting at one billion!)
by chaining 4 general non-Pierpont rungs (`1000063243`, `1000126471`, `1000189703`, `1000252951`)
each kernel-proved `by pratt_prime` with zero `native_decide`! -/
theorem andricaAt_billion_window {n : ℕ}
    (hlo : 1000000000 ≤ nthPrime n) (hhi : nthPrime n < 1000252951) :
    AndricaAt n := by
  refine andricaAt_below_step (q := 1000189703) (by pratt_prime) (by norm_num1) (fun h1 => ?_) hhi
  refine andricaAt_below_step (q := 1000126471) (by pratt_prime) (by norm_num1) (fun h2 => ?_) h1
  refine andricaAt_below_step (q := 1000063243) (by pratt_prime) (by norm_num1) (fun h3 => ?_) h2
  refine andricaAt_below_step (q := 1000000000) (by pratt_prime) (by norm_num1) (fun h4 => ?_) h3
  omega

/-! ### 4. `@[norm_num Nat.Prime _]` Pratt Verifier Extension & `10^{12}` Window (`T26`) -/

attribute [-norm_num] Mathlib.Meta.NormNum.evalNatPrime

open Qq Lean Meta Mathlib.Meta.NormNum in
/-- `@[norm_num Nat.Prime _]` extension resolving the second `## TODO` in
`Mathlib.NumberTheory.LucasPrimality`: delegates `< 100,000` to `evalNatPrime`, refutes composites
`≥ 100,000` via Pollard-rho divisor + `deriveNotPrime`, and certifies primes `≥ 100,000` via
recursive Lucas–Pratt certificate trees! -/
@[norm_num Nat.Prime _]
def evalNatPrimePratt : NormNumExt where eval {_ _} e := do
  let .app (.const ``Nat.Prime _) (n : Q(ℕ)) ← whnfR e | failure
  let ⟨nn, pn⟩ ← deriveNat n q(Nat.instAddMonoidWithOne)
  let n' := nn.natLit!
  if n' < 100000 then
    evalNatPrime.eval e
  else
    match findFactorFast n' with
    | some d =>
      if 1 < d && d < n' && n' % d == 0 then
        let pf : Q(¬ Nat.Prime $nn) := deriveNotPrime n' d nn
        return .isFalse (x := q(Nat.Prime $n)) q(isNat_not_prime $pn $pf)
      else
        failure
    | none =>
      let mvar ← mkFreshExprMVar q(Nat.Prime $nn)
      let remaining ← Lean.Elab.Term.TermElabM.run' <|
        Lean.Elab.Tactic.run mvar.mvarId! (provePrattPrimeTac n')
      if !remaining.isEmpty then
        failure
      let prf : Q(Nat.Prime $nn) ← instantiateMVars mvar
      return .isTrue (x := q(Nat.Prime $n)) q(isNat.natElim (p := Nat.Prime) $pn $prf)

/-- **T26a**: `by norm_num` directly certifies `10^9 + 7` via the integrated Pratt `NormNumExt`! -/
theorem prime_norm_num_1000000007 : Nat.Prime 1000000007 := by
  norm_num

/-- **T26b**: `by norm_num` directly refutes composite `10^{12} + 1 = 73 * 137 * 99990001`! -/
theorem not_prime_norm_num_1000000000001 : ¬ Nat.Prime 1000000000001 := by
  norm_num

/-- Kernel-certified `10^{12}` rung 1 (`r - 1 = 2^2 * 3^3 * 1187 * 7800571`) via `by norm_num`. -/
theorem prime_1000001999917 : Nat.Prime 1000001999917 := by
  norm_num

/-- Kernel-certified `10^{12}` rung 2 (`r - 1 = 2^2 * 7 * 191 * 186986537`, depth-2 Pratt tree!) via `by norm_num`. -/
theorem prime_1000003999877 : Nat.Prime 1000003999877 := by
  norm_num

/-- Kernel-certified `10^{12}` rung 3 (`r - 1 = 2^2 * 217253 * 1150739`) via `by norm_num`. -/
theorem prime_1000005999869 : Nat.Prime 1000005999869 := by
  norm_num

/-- **T26c (Contiguous One-Trillion `10^{12}` Sparse Prime Ladder Window)**: Certifies `AndricaAt n`
for **every prime `1,000,000,000,000 ≤ nthPrime n < 1,000,005,999,869`** (span `5,999,869` starting
at one trillion!) using `norm_num`-certified primes with **zero `native_decide`**! -/
theorem andricaAt_trillion_window {n : ℕ}
    (hlo : 1000000000000 ≤ nthPrime n) (hhi : nthPrime n < 1000005999869) :
    AndricaAt n := by
  refine andricaAt_below_step (q := 1000003999877) prime_1000005999869 (by norm_num1) (fun h1 => ?_) hhi
  refine andricaAt_below_step (q := 1000001999917) prime_1000003999877 (by norm_num1) (fun h2 => ?_) h1
  refine andricaAt_below_step (q := 1000000000000) prime_1000001999917 (by norm_num1) (fun h3 => ?_) h2
  omega

end Andrica
