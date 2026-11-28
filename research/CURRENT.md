# Current research state

Updated November 27, 2026 (Carbon Coordinator — worst-gap & external-reuse focus). Read `STRATEGY.md` for the authoritative plan and gates; grep `WHITEBOARD.md` for the OSC Ledger and historical archive.

## What is established

`AndricaConjecture` (`∀ n, √p_{n+1} - √p_n < 1`) remains **open**.
- **Canonical `Andrica` (`183` modules, `1,012` proved, `0` stubs, `0` `native_decide`, `0` violations)**: kernel-verified ladder `< 10,000,733` (`Verified10M.lean`); unconditional density-1, `E(N) ≤ √p_N`, RH-free `card_not_andricaAt_le_of_second_moment`, sharp Brun–Titchmarsh (`T94`), `O(p^{23/48})` Jacobi short-interval asymptotic (`T168`), `1`-step Weyl `(1/6, 2/3)` sawtooth cancellation up to `θ < 17/30` (`T180`/`T192`), Vaughan + `L²` (`T97`), kernel-verified Liouville certificates (`T188`), and RH `O((log 2p_N)³)` exception sparsity (`T53`/`T54`) + `200,000 √p log p` (`T78`).
- **External Lean proofs (`v4.36.0`, Mathlib `fc4f59e5`, GPL-3.0 — reuse via thin bridges, do NOT re-formalize)**:
  - `senamakel/cramer-rh`: proves explicit `22/25 √x log x` (`x ≥ 5`) under RH (plus `Unconditional/` via `riemann-hypothesis`).
  - `senamakel/erdos-233`: proves Selberg `O(N log⁴ N)` gap-square & almost-all bounds under RH (plus `Unconditional/` via `riemann-hypothesis`).
- **Published computation (non-Lean)**: Sorenson–Webster (2025) verified Oppermann/Legendre up to `7.05 × 10¹³`, implying Andrica below `≈ 4.97 × 10²⁷`.
- **The missing step**: a **uniform worst-gap estimate** ruling out even one square-root-scale gap above the verified range.

## Active work queue (worst-gap priority)

| Track | Next deliverable | What it establishes |
| --- | --- | --- |
| **A2** (Unconditional worst-window `P₄→P₃→P₂`) | `A2_01` linear lower-bound sieve (`f(s) > 0`, `s > 2`) → `A2_02` unconditional **`P₄`** in *every* large Andrica window → `P₃` (Richert) → **`P₂`** (Chen + `T180` `17/30`). | Uniform worst-case almost-prime existence in every Andrica window (zero exceptional set, zero RH/GRH). |
| **B1–B2** (Direct worst-gap search, scratch-first) | `B2_01`: resolve `T191` `c_d ≤ 0` twists (`wave43_t191_twist_audit.py`); `B1_01`: structured narrow-band `[0.4667, 0.50]` Type-II / `T165.2` 4-point fourth-moment / RH+Harman worst-gap lab. | Reproducible verdict on `T191` and adversarial probing of the real worst-gap walls (`0.525 → 0.50` unconditional, `22/25 √p log p → 2√p` on RH). |
| **E** (External proof bridges) | Thin license-clean Lean adapters in `Andrica` mapping `22/25` (`cramer-rh`) and `O(N log⁴ N)` (`erdos-233`) interfaces to `Andrica.CramerGapBridge` / `andricaDiff`, plus `A1_01` Dirichlet-poly MVT from Apache-2.0 `Andrica.Vendor.HilbertReal`. | Instant reuse of external `v4.36.0` proofs + harmonic-analysis MVT reusable by worst-gap `B1`. |

## Trust, audit & governance

- **Anti-Churn Rule**: Zero new OSC / "Endgame Gateway" Lean files unless their unresolved worst-gap estimate passes Gate −1 + Gate 0 in `research/scratch/` with a concrete proof plan.
- **License hygiene**: `senamakel/cramer-rh` and `senamakel/erdos-233` are GPL-3.0; `leanprover-community/riemann-hypothesis` has no open-source license. Never vendor their source into canonical `Andrica/`; use pure type-level adapters or isolated external targets.
- **Task IDs**: Globally unique track-prefixed IDs (`A2_01`, `A1_01`, `B1_01`, `E_01`, ...). Refresh counts from `scripts/check.sh` before every commit.
