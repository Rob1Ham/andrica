import VonKoch.PrimeError

/-!
# Kernel Axiom Audit for Standalone `VonKoch` Modules

Verifies that all four headline von Koch (1901) theorems depend solely on standard Lean 4 axioms
`[propext, Classical.choice, Quot.sound]` and Mathlib's `RiemannHypothesis` (zero project-specific
definitions, zero `sorryAx`, zero `native_decide`).
-/

#print axioms VonKoch.exists_abs_psi_sub_self_le
#print axioms VonKoch.isBigO_psi_sub_id
#print axioms VonKoch.exists_abs_theta_sub_self_le
#print axioms VonKoch.isBigO_theta_sub_id
