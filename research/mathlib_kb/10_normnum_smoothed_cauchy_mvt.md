# 10 — `@[norm_num]` Pratt Extension, Smoothed Perron `ψ₁`, Cauchy Disc Bounds & `rpow` MVT (`Waves 7–8`)

Verified against `.lake/packages/mathlib/Mathlib` (`v4.36.0`) by `neon-mathlib-scout` (`3134f541`).

## 1. `@[norm_num Nat.Prime (_ : ℕ)]` Registration & Priority Gotcha (`T26`)

- **Imports**: `Mathlib.Tactic.NormNum.Result`, `Mathlib.Tactic.NormNum.Core`, `Mathlib.Tactic.NormNum.Prime`.
- **Critical `DiscrTree` Gotcha**: `DiscrTree.insertKeyValue` appends new `@[norm_num]` extensions *after* existing ones, and `Mathlib.Meta.NormNum.evalNatPrime` does **not** fail in `MetaM` on primes `≥ 2^{25}` (it returns a `√n/2`-deep proof term that later overflows the kernel stack).
- **Exact Fix**:
  1. Erase default trial-division extension in module scope:
     ```lean
     attribute [-norm_num] Mathlib.Meta.NormNum.evalNatPrime
     ```
  2. Register `@[norm_num Nat.Prime _] def evalNatPrimePratt : Mathlib.Meta.NormNum.NormNumExt`:
     - Extract `(n : Qq.Q(ℕ))` from `.app (.const ``Nat.Prime _) n ← Lean.Meta.whnfR e`, call `let ⟨nn, pn⟩ ← Mathlib.Meta.NormNum.deriveNat n q(Nat.instAddMonoidWithOne)`, `let n' := nn.natLit!`.
     - For `n' < 100000` (fast regime): delegate directly to `Mathlib.Meta.NormNum.evalNatPrime.eval e`.
     - For `n' ≥ 100000`: find smallest nontrivial factor `d` (`1 < d < n'`, `d ∣ n'`) in `MetaM` (trial division + Pollard's rho).
       * If composite (`1 < d < n'`): `let pf := Mathlib.Meta.NormNum.deriveNotPrime n' d nn`, return `.isFalse q(Mathlib.Meta.NormNum.isNat_not_prime $pn $pf)`.
       * If prime: create `mvar ← Lean.Meta.mkFreshExprMVar q(Nat.Prime $nn)`, run `provePrattPrimeTac n'` via `Lean.Elab.Term.TermElabM.run' (Lean.Elab.Tactic.run mvar.mvarId! (provePrattPrimeTac n'))`, instantiate `prf : Q(Nat.Prime $nn) ← Lean.instantiateMVars mvar`, and return `.isTrue q(Mathlib.Meta.NormNum.isNat.natElim $pn $prf)`.

## 2. Vertical `O(|t|^{-2})` Integrability (`T28`)

- **Imports**: `Mathlib.Analysis.SpecialFunctions.ImproperIntegrals`, `Mathlib.MeasureTheory.Function.L1Space.Integrable`.
- `integrable_inv_one_add_sq : MeasureTheory.Integrable fun (x : ℝ) ↦ (1 + x ^ 2)⁻¹`
- `integrable_inv_one_add_mul_sq {b : ℝ} (hb : b ≠ 0) : MeasureTheory.Integrable fun x ↦ (1 + (b * x) ^ 2)⁻¹`
- For `0 < σ`: `(σ ^ 2 + t ^ 2)⁻¹ = (σ ^ 2)⁻¹ * (1 + (σ⁻¹ * t) ^ 2)⁻¹`, hence integrable on `ℝ` (`MeasureTheory.volume`); and `‖((σ : ℂ) + t * I) * (((σ : ℂ) + t * I) + 1)‖ ≥ σ ^ 2 + t ^ 2` (`Complex.normSq_apply`, `Real.sqrt_mul`), so `Integrable.mono'` proves integrability of `t ↦ ‖1 / (((σ : ℂ) + t * I) * (((σ : ℂ) + t * I) + 1))‖`.

## 3. Cauchy Sphere/Disc Derivative Bounds (`T29`)

- **Imports**: `Mathlib.Analysis.Complex.Liouville` (NOT `CauchyIntegral`!), `Mathlib.Analysis.Calculus.DiffContOnCl`.
- `Complex.norm_deriv_le_of_forall_mem_sphere_norm_le {c : ℂ} {R C : ℝ} {f : ℂ → F} (hR : 0 < R) (hd : DiffContOnCl ℂ f (Metric.ball c R)) (hC : ∀ z ∈ Metric.sphere c R, ‖f z‖ ≤ C) : ‖deriv f c‖ ≤ C / R`
- `Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le [CompleteSpace F] (n : ℕ) (hR : 0 < R) (hf : DiffContOnCl ℂ f (Metric.ball c R)) (hC : ∀ z ∈ Metric.sphere c R, ‖f z‖ ≤ C) : ‖iteratedDeriv n f c‖ ≤ n.factorial * C / R ^ n`
- `Differentiable.diffContOnCl` (for entire functions like `entireL χ`) and `DifferentiableOn.diffContOnCl_ball` (for `logDeriv (entireL χ)` when `Metric.closedBall c R ⊆ {z : ℂ | 1 / 2 < z.re}`).

## 4. Real `rpow` Mean Value Theorem (`T30`)

- **Imports**: `Mathlib.Analysis.SpecialFunctions.Pow.Deriv`, `Mathlib.Analysis.SpecialFunctions.Pow.Real`, `Mathlib.Analysis.Calculus.Deriv.MeanValue`.
- 5-line proof of `b ^ α - a ^ α ≤ α * a ^ (α - 1) * (b - a)` (`0 < a`, `a ≤ b`, `0 < α`, `α < 1`):
  ```lean
  refine (convex_Ici a).image_sub_le_mul_sub_of_deriv_le (f := (· ^ α))
    (continuousOn_id.rpow_const fun x hx ↦ Or.inl (ha.trans_le hx).ne')
    (fun x hx ↦ (Real.hasDerivAt_rpow_const (Or.inl (ha.trans (by simpa using hx)).ne')).differentiableWithinAt)
    (fun x hx ↦ by rw [Real.deriv_rpow_const]; exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos ha (by simpa using hx.le) (by linarith)) hα₀.le)
    a Set.left_mem_Ici b (Set.mem_Ici.mpr hab) hab
  ```
