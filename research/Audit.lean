import Andrica
import Lean.Util.CollectAxioms

/-!
# Project audit

Run with `lake lean research/Audit.lean` (or `scripts/check.sh`, which also lints the board).

For every declaration in a module whose name starts with `Andrica`, this collects the axioms it
depends on and classifies it:

* `proved`    only `propext`, `Classical.choice`, `Quot.sound`;
* `stub`      depends on `sorryAx`, i.e. an open task (allowed, but must be on the whiteboard);
* `lowtrust`  depends on a `native_decide` axiom; allowed only in modules under `Andrica.LowTrust`;
* violation   anything else: a project `axiom`, an unknown axiom, or `native_decide` outside
              `Andrica.LowTrust`. Violations make this file fail.

Output is line-oriented so that scripts can parse it:

    AUDIT <status> <declaration> <type-hash> <module>
    AUDIT SUMMARY proved=<n> stub=<n> lowtrust=<n> violations=<n>

`<type-hash>` is the structural hash of the statement. `research/statements.lock` pins the hashes of
frozen statements so that nobody can quietly weaken a theorem to make it provable.
-/

open Lean Elab Command

namespace Andrica.Audit

/-- The three standard foundational axioms. -/
def stdAxioms : Array Name := #[`propext, `Classical.choice, `Quot.sound]

/-- Does this axiom come from `native_decide` (trusting the compiler)? -/
def isNativeAxiom (a : Name) : Bool :=
  a == `Lean.ofReduceBool || a == `Lean.trustCompiler ||
    (a.toString.splitOn "native_decide").length > 1

inductive Status
  | proved | stub | lowTrust | violation
  deriving DecidableEq

/-- Classify a set of axioms; the second component lists the offending axioms of a violation. -/
def classify (axioms : Array Name) (lowTrustAllowed : Bool) : Status × Array Name :=
  let other := axioms.filter fun a =>
    !stdAxioms.contains a && !isNativeAxiom a && a != ``sorryAx
  let native := axioms.filter isNativeAxiom
  if !other.isEmpty then (.violation, other)
  else if !native.isEmpty && !lowTrustAllowed then (.violation, native)
  else if axioms.contains ``sorryAx then (.stub, #[])
  else if !native.isEmpty then (.lowTrust, native)
  else (.proved, #[])

end Andrica.Audit

open Andrica.Audit in
run_cmd
  let env ← getEnv
  let mods := env.header.moduleNames
  let decls := env.constants.fold (init := #[]) fun acc n info =>
    match env.getModuleIdxFor? n with
    | some i =>
      let m := mods[i]!
      if (`Andrica).isPrefixOf m then acc.push (n, info, m) else acc
    | none => acc
  let mut nProved := 0
  let mut nStub := 0
  let mut nLow := 0
  let mut bad : Array String := #[]
  for (n, info, m) in decls.qsort (fun a b => Name.quickLt a.1 b.1) do
    if info.isAxiom then
      bad := bad.push s!"project axiom {n} in {m}"
      continue
    let lowTrustAllowed := (`Andrica.LowTrust).isPrefixOf m
    let (st, extra) := classify (← collectAxioms n) lowTrustAllowed
    if st == .violation then
      bad := bad.push s!"{n} in {m} depends on {extra}"
      continue
    if n.isInternalDetail then continue
    unless info.isTheorem do
      -- a definition whose body contains `sorry` is reported so that it cannot hide
      if st == .stub then
        nStub := nStub + 1
        IO.println s!"AUDIT stub {n} {info.type.hash} {m}"
      continue
    match st with
    | .proved =>
      nProved := nProved + 1
      IO.println s!"AUDIT proved {n} {info.type.hash} {m}"
    | .stub =>
      nStub := nStub + 1
      IO.println s!"AUDIT stub {n} {info.type.hash} {m}"
    | .lowTrust =>
      nLow := nLow + 1
      IO.println s!"AUDIT lowtrust {n} {info.type.hash} {m}"
    | .violation => pure ()
  for b in bad do
    IO.println s!"AUDIT violation {b}"
  IO.println
    s!"AUDIT SUMMARY proved={nProved} stub={nStub} lowtrust={nLow} violations={bad.size}"
  unless bad.isEmpty do
    throwError "Audit failed with {bad.size} violation(s): {bad}"
