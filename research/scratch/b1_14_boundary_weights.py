"""Rational checks for boundary-sensitive high pairs over the B1_08 expanded weight."""

from fractions import Fraction as F
from itertools import product
from math import ceil

GAMMA = F(13, 23)
THETA = F(7, 15)
NU = F(1, 30)
A0 = GAMMA - THETA
A_LEFT = F(95, 1000)
A_RIGHT = F(102, 1000)
B_LEFT = F(442, 1000)
B_RIGHT = F(447, 1000)
NARROW = A0 - F(1, 20000)


def geometry():
    # Membership for (a,b) via five rough factors a,b/2,b/2,c/2,c/2.
    for a, b in product((A_LEFT, A_RIGHT), (B_LEFT, B_RIGHT)):
        c = 1 - a - b
        assert a + b > 1 - THETA and a + b < GAMMA and b < c < THETA
        assert max(a, b / 2, c / 2) < 1 - GAMMA
        for i, j, k in product(range(2), range(3), range(3)):
            z = i * a + (j * b + k * c) / 2
            assert z < THETA or z > 1 - THETA
        assert 0 < THETA - b < NU and a < b / 2
    # Each form is affine: also check that its side is the same at all corners.
    for i, j, k in product(range(2), range(3), range(3)):
        vals = [
            i * a + (j * b + k * (1 - a - b)) / 2
            for a, b in product((A_LEFT, A_RIGHT), (B_LEFT, B_RIGHT))
        ]
        assert max(vals) < THETA or min(vals) > 1 - THETA
    assert A_LEFT < A0 < A_RIGHT
    assert 5 * A_LEFT > THETA and 5 * A_RIGHT < 1 - THETA
    assert 2 * B_LEFT + 2 * A_LEFT > 1 and B_LEFT + NU > THETA
    assert all(F(17, 180) < a < F(19, 180) for a in (A_LEFT, A_RIGHT))
    assert all(F(79, 180) < b < F(81, 180) for b in (B_LEFT, B_RIGHT))


def local_gains():
    # Positive mass from the open ordered triples (a,b,1-a-b).
    # Throughout: a<1/10, b<.45, c<.5. Potential pair count upper
    # integrates all rough cofactors using F_nu(L)<=1/nu.
    area = (A0 - A_LEFT) * (B_RIGHT - B_LEFT)
    basic = F(1, 4) * area / (F(1, 10) * F(45, 100) * F(1, 2))
    small = A0 - NARROW
    compensated = small * (B_RIGHT - B_LEFT) / (F(1, 10) * F(45, 100) * F(1, 2))
    compensated -= small**2 / (2 * NU * NARROW**2)
    assert basic > F(197, 10**6) and compensated > F(7, 10**6)
    return basic, compensated


def whole_triangle(n=128):
    # b=c+t, a=A0-s, where 0<s<t<W. Outward upper cell weights.
    c = 1 - THETA - A0
    width = THETA - c
    step = width / n
    scale = 10**12
    total = 0
    for i in range(n):
        for j in range(i + 1):
            area = step**2 / (2 if i == j else 1)
            total += ceil(scale * area / ((c + i * step) * (A0 - (j + 1) * step) * NU))
    return F(total, scale)


def robert_sargos():
    # a,b,t are exponents of q,r,e. Group q*e and r.
    vals = []
    for a, b, t in product((A_LEFT, A0), (B_LEFT, B_RIGHT), (F(0), F(1, 200))):
        beta = a + b + t
        m = a + t
        assert F(1, 2) < beta < GAMMA
        vals.extend(
            (
                (2 * beta - 1 - m) / 4,
                (2 * beta - F(3, 2) + m) / 4,
                beta - F(1, 2) - m / 2,
                beta - F(3, 4),
            )
        )
    # For the negative low-pair coefficients, use one floor error per product.
    assert 2 * A0 + F(1, 200) < F(1, 2)
    return max(vals)


if __name__ == "__main__":
    geometry()
    gains = local_gains()
    print(
        "positive normalized margin increments exceed",
        *(f"{float(v):.12f}" for v in gains),
    )
    for n in (64, 128, 256):
        upper = whole_triangle(n)
        print(
            "triangle: mesh, upper mass, resulting upper margin",
            n,
            float(upper),
            float(upper - F(423, 1000)),
        )
        assert upper < F(385, 1000)
    penalty = robert_sargos()
    print("maximum Robert-Sargos exponent before small losses", penalty, float(penalty))
    assert penalty < 0
