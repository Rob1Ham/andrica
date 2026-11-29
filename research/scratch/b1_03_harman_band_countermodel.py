"""Verify a zero-prime countermodel for part of the Wave 30 Harman sieve LP.

Run with Python and SymPy. The N=30 partition order, Type I rows and reference
masses come from the original experiment. Every Type I row and every band
class with at most four parts is preserved. This tests only this finite LP.
"""

from fractions import Fraction

from sympy import Matrix, linsolve

from wave30_harman_lp_and_kloosterman_type2 import (
    build_harman_sparse_model,
    pinned_for_set,
)


# A sparse feasible support found by numerical linear programming. The indices
# refer to the ordered list of adjustable classes below. Its masses are
# reconstructed and verified with rational arithmetic, independent of the LP solver.
SUPPORT = (
    0, 1, 2, 3, 4, 7, 8, 9, 10, 13, 14, 15, 18, 23, 24, 26, 27, 28, 29, 30,
    34, 36, 41, 42, 44, 45, 46, 47, 48, 49, 52, 53, 55, 62, 66, 68, 72, 74,
    75, 79, 81, 83, 85, 87, 88, 89, 90, 91, 92, 95, 96, 98, 99, 101, 103,
    105, 109, 112, 114, 116, 118, 120, 122, 123, 127, 130, 136, 139, 142,
    144, 145, 146, 147, 148, 149, 150, 152, 155, 156, 157, 158, 161, 162,
    172, 174, 175, 176, 187, 189, 192, 193, 197, 201, 203, 207, 208, 209,
    211, 212, 214, 223, 229, 235, 236, 238, 240, 241, 242, 243, 244, 245,
    250, 252, 253, 254, 257, 258, 259, 261, 262, 265, 267, 269, 270, 279,
    282, 287, 289, 290, 292, 293, 296, 298, 301, 306, 310, 311, 313, 316,
    320, 322, 325, 326, 329, 333, 341, 344, 348, 351, 353, 354, 355, 356,
)


def verify():
    parts, reference, _, _, masks, rows = build_harman_sparse_model(
        30, theta_arb_I=Fraction(13, 23), theta_smooth_I=Fraction(2, 3)
    )
    band = pinned_for_set(parts, masks, 30, [14, 15], include_t128_half=True)
    fixed_band = {i for i, part in enumerate(parts) if band[i] and len(part) <= 4}

    # Holding these other classes fixed as well makes the certificate smaller.
    adjustable = [
        i for i, part in enumerate(parts)
        if i not in fixed_band and min(part) >= 2 and part.count(2) <= 1 and len(part) <= 6
    ]
    adjustable_set = set(adjustable)
    support = [adjustable[k] for k in SUPPORT]
    matrix_rows = []
    targets = []
    for row in rows:
        coefficients = {i: a for i, a in row if i in adjustable_set}
        if coefficients:
            matrix_rows.append([coefficients.get(i, 0) for i in support])
            targets.append(sum(a * reference[i] for i, a in coefficients.items()))

    solution, = linsolve((Matrix(matrix_rows), Matrix(targets)))
    assert all(mass.is_Rational for mass in solution)
    masses = reference.copy()
    for i in adjustable:
        masses[i] = Fraction(0)
    for i, mass in zip(support, solution, strict=True):
        masses[i] = Fraction(int(mass.p), int(mass.q))

    assert len(parts) == 5604 and len(rows) == 919 and sum(band) == 5170
    assert len(fixed_band) == 136
    assert all(mass >= 0 for mass in masses)
    assert masses[parts.index((30,))] == 0
    assert all(masses[i] == reference[i] for i in fixed_band)
    for row in rows:
        assert sum(a * (masses[i] - reference[i]) for i, a in row) == 0

    print("Verified 919 Type I rows and 136 band classes across 5,604 partitions.")
    print("All masses are nonnegative rational numbers. The prime class has mass zero.")
    return parts, reference, masses


if __name__ == "__main__":
    verify()
