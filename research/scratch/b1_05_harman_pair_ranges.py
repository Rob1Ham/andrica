"""Exact geometry and lower sums for the two additional small-pair regions."""

from fractions import Fraction as F
from itertools import product


# Columns give the lower and upper endpoints for u and v, respectively.
RECTANGLES = [
    (F(1, 30), F(2, 25), F(1, 6), F(1, 3)),
    (F(2, 25), F(3, 25), F(1, 5), F(7, 25)),
]


def check_rectangle(bounds, subdivisions=16):
    u0, u1, v0, v1 = bounds
    assert F(1, 30) <= u0 < u1 < v0 < v1
    assert F(1, 5) <= u0 + v0 and u1 + v1 <= F(31, 75)

    # Refine the large cofactor to three medium coordinates v, b, b alongside u,
    # where b=(1-u-v)/2. Check the extrema of each affine inequality at corners.
    for u, v in product((u0, u1), (v0, v1)):
        b = (1-u-v)/2
        assert min(b, v) >= u and u + max(v, b) < F(7, 15)
        for gamma in (F(13, 23), F(17, 30), F(585, 1000)):
            assert max(u, v, b) < 1-gamma
            assert min(1-u, 1-v, 1-u-v) > gamma
            assert u+v < F(7, 15) < gamma

    # For each cell, bound u and v by their upper endpoints and 1-u-v
    # by its value at the lower endpoints. Round each contribution down.
    du = (u1-u0)/subdivisions
    dv = (v1-v0)/subdivisions
    scale = 10**9
    total = 0
    for i in range(subdivisions):
        for j in range(subdivisions):
            left, bottom = u0 + i*du, v0 + j*dv
            bound = du*dv/((left+du)*(bottom+dv)*(1-left-bottom))
            total += (bound*scale).__floor__()
    return F(total, scale)


if __name__ == "__main__":
    bounds = [check_rectangle(rect) for rect in RECTANGLES]
    assert sum(bounds) == F(1013000693, 10**9)
    print("Certified integral lower bounds:", *(f"{float(b):.9f}" for b in bounds))
    print(f"Combined lower bound: {float(sum(bounds)):.9f} > 1")
