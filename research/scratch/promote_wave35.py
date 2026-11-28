#!/usr/bin/env python3
"""Promote verified Wave 35 tasks T162-T166 into canonical Andrica/*.lean modules."""

from pathlib import Path

ROOT = Path("/Users/roberthamilton/Desktop/anchorwatch/andrica")

PROMOTIONS = [
    (
        "Andrica/Tasks/T162_SixtyFourHundredThirteenthsCofactorGateway.lean",
        "Andrica/SixtyFourHundredThirteenthsCofactorGateway.lean",
    ),
    (
        "Andrica/Tasks/T163_UnscaledWheel210FortySevenEightyThirdsGateway.lean",
        "Andrica/UnscaledWheel210FortySevenEightyThirdsGateway.lean",
    ),
    (
        "Andrica/Tasks/T164_ChiFourTwistedHyperbolaAndOneModFourBounds.lean",
        "Andrica/ChiFourTwistedHyperbolaAndOneModFourBounds.lean",
    ),
    (
        "Andrica/Tasks/T165_DisjointHolderFourthMomentAndProductCototient.lean",
        "Andrica/DisjointHolderFourthMomentAndProductCototient.lean",
    ),
    (
        "Andrica/Tasks/T166_CharHybridDyadicBilinearL2.lean",
        "Andrica/CharHybridDyadicBilinearL2.lean",
    ),
]

for src_rel, dst_rel in PROMOTIONS:
    src = ROOT / src_rel
    dst = ROOT / dst_rel
    text = src.read_text(encoding="utf-8")
    if dst_rel == "Andrica/UnscaledWheel210FortySevenEightyThirdsGateway.lean":
        # Add import of SixtyFourHundredThirteenthsCofactorGateway and 2 unconditional zero-hypothesis corollaries!
        text = text.replace(
            "import Andrica.UnscaledZeroLossOctaveTaperGateway\n",
            "import Andrica.UnscaledZeroLossOctaveTaperGateway\nimport Andrica.SixtyFourHundredThirteenthsCofactorGateway\n",
            1,
        )
        corollaries = """
/-- **T163.5 (Unconditional Zero-Hypothesis Unscaled `K₁ = ⌊p_n^{47/83}⌋` Zero-Collar `Wheel-210` `(9 / 10) * H` Gateway)**:
Wires `T163.3` directly to `T162.1` (`exists_abs_sum_vonMangoldt_fract_sixty_four_hundred_thirteenths`). -/
theorem exists_unscaled_wheel210_forty_seven_eighty_thirds_zeroCollar_gateway :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      (∑ d ∈ (Finset.Icc 11
          (nthPrime n / Nat.floor ((nthPrime n : ℝ) ^ (47 / 83 : ℝ)))).filter
            (fun d ↦ Nat.Coprime d 210),
        (chebyshevPsiRemainder ((counterexampleUpper n : ℝ) / (d : ℝ)) -
          chebyshevPsiRemainder ((nthPrime n : ℝ) / (d : ℝ)))) ≤
        (9 / 10 : ℝ) * (andricaSpan n : ℝ) →
      AndricaAt n :=
  exists_unscaled_wheel210_forty_seven_eighty_thirds_zeroCollar_gateway_of_sixty_four
    exists_abs_sum_vonMangoldt_fract_sixty_four_hundred_thirteenths

/-- **T163.6 (Unconditional Zero-Hypothesis Endgame Gateway `3P⁷` at `D₁ = p_n / ⌊p_n^{47/83}⌋` — `(19 / 20) * H` Zero-Loss Octave Taper)**:
Wires `T163.4` directly to `T162.1` (`exists_abs_sum_vonMangoldt_fract_sixty_four_hundred_thirteenths`). -/
theorem exists_unscaled_wheel210_forty_seven_eighty_thirds_zeroLoss_octaveTapered_gateway :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      let D₁ := nthPrime n / Nat.floor ((nthPrime n : ℝ) ^ (47 / 83 : ℝ))
      (∑ d ∈ (Finset.Icc 11 (2 * D₁)).filter (fun d ↦ Nat.Coprime d 210),
        andricaOctaveTaperWeight D₁ d *
          (chebyshevPsiRemainder ((counterexampleUpper n : ℝ) / (d : ℝ)) -
            chebyshevPsiRemainder ((nthPrime n : ℝ) / (d : ℝ)))) ≤
        (19 / 20 : ℝ) * (andricaSpan n : ℝ) →
      AndricaAt n :=
  exists_unscaled_wheel210_forty_seven_eighty_thirds_zeroLoss_octaveTapered_gateway_of_sixty_four
    exists_abs_sum_vonMangoldt_fract_sixty_four_hundred_thirteenths

end Andrica
"""
        idx = text.rfind("end Andrica")
        assert idx != -1, "Missing end Andrica in T163"
        text = text[:idx] + corollaries.lstrip("\n")
    dst.write_text(text, encoding="utf-8")
    src.unlink()
    print(f"Promoted {src_rel} -> {dst_rel}")
