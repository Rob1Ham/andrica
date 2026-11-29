"""Evaluate the B1_23 Richert weights on the exact B1_03 partition model.

Run with python3.14 -B research/scratch/b1_23_partition_gate.py. Each part k
represents exponent k/30. Equal exponents may represent distinct primes.
The low and high slice checks compare this grid with the arithmetic bounds.
"""

from fractions import Fraction

from b1_03_harman_band_countermodel import verify
from b1_23_richert_bounds import A, B, LEFT, RIGHT


def evaluate(parts, masses):
    zero = Fraction(0)
    totals = {name: (zero, zero) for name in ("low", "middle", "high", "full")}
    for part, mass in zip(parts, masses, strict=True):
        if len(part) != 2:
            continue
        t = Fraction(min(part), 30)
        if t <= B:
            continue
        credit = mass * min(1, (t - B) / (A - B))
        if t <= LEFT:
            region = "low"
        elif t <= RIGHT:
            region = "middle"
        else:
            region = "high"
        for key in (region, "full"):
            count, weight = totals[key]
            totals[key] = (count + mass, weight + credit)
    return totals


def main():
    parts, reference, model = verify()
    assert model[parts.index((30,))] == 0
    assert [p for p in parts if len(p) == 2 and Fraction(min(p), 30) > RIGHT] == [(15, 15)]
    for label, masses in (("model", model), ("reference", reference)):
        totals = evaluate(parts, masses)
        for region, (count, weight) in totals.items():
            print(f"{label} {region} S={count} ({float(count):.12f}) W={weight} ({float(weight):.12f})")
        assert totals["high"] == (Fraction(1, 15), Fraction(1, 15))
        if label == "model":
            assert totals["low"][1] > Fraction(".01510030")
            assert totals["high"][1] > Fraction(".000128")
            assert totals["middle"][1] > Fraction(".004447")


if __name__ == "__main__":
    main()
