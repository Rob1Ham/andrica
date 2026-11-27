# Isolated Local Unconditional Verification (`Lean v4.36.0`)

This directory is **strictly isolated** from the canonical `Andrica` library (`Andrica.lean` and `Andrica/*.lean`) and from Open Math Agents (`OMA`) export targets (`Andrica/OMABridge.lean`).

## Why Isolated?
1. **OMA Compliance**: Downstream OMA grading requires `≤ 512 KiB` files importing **only** `FormalConjectures.Wikipedia.Andrica` + `Mathlib.*`.
2. **Licence Hygiene**: `leanprover-community/riemann-hypothesis` carries no open-source licence, so we **never copy or vendor** any code from it; this isolated target imports it only as an optional external Lake dependency for local kernel verification.
3. **Exact Toolchain Match (`v4.36.0`)**: Commit `507a75d91d` of `leanprover-community/riemann-hypothesis` pins:
   - `lean-toolchain`: `leanprover/lean4:v4.36.0`
   - `mathlib`: `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`
   which match our root `lean-toolchain` and `lakefile.toml` **identically**, eliminating any need for a `v4.35.0` back-port.

## Exact Interface Alignment
All 4 proposition definitions in `Andrica/GRHLean.lean` (`RiemannZetaZerosOnLine`, `DirichletLNonvanishingRightOfHalf`, `DirichletLZerosOnLine`, `PrimitiveDirichletLZerosOnLine`) are definitionally identical to `src/Statements.lean` in `leanprover-community/riemann-hypothesis` (`507a75d91d`). Discharging `[Fact Andrica.DirichletLNonvanishingRightOfHalf]` is therefore a single definitional instance:

```lean
instance : Fact Andrica.DirichletLNonvanishingRightOfHalf :=
  ⟨_root_.LFunction_ne_zero_of_half_lt_re⟩
```

## Running the Local Unconditional Check

### Mode 1: Interface & Type-Compatibility Check (Lightweight, No Cache Needed)
```bash
bash scripts/check_unconditional_v436.sh
```

### Mode 2: Full Unconditional Kernel Verification (Requires `riemann-hypothesis` Cache)
Importing `riemann-hypothesis` requires ~93 GB of cache disk space, ~19 GB of RAM, and a raised open-file limit:
- macOS: `sudo sysctl -w kern.maxfiles=2000000 kern.maxfilesperproc=1500000 kern.maxvnodes=1500000`
- Linux: `sudo prlimit --pid $$ --nofile=2000000:2000000`

Once `leanprover-community/riemann-hypothesis` (`507a75d91d`) is cloned and cached at `$RH_DIR`:
```bash
bash scripts/check_unconditional_v436.sh /path/to/riemann-hypothesis
```
