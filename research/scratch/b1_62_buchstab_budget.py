"""Rational enclosures for the B1_62 high-divisor budget and its arithmetic mean.

Run python3 -B research/scratch/b1_62_buchstab_budget.py from the repository root.
Integer fixed-point rounding is directed throughout. The high-row expectation has
an unknown additive constant epsilon in [0, 8(5/6)^42], shared by all cutoffs.
"""

from fractions import Fraction as F
from functools import cache

from b3_06_large_prime_neighbors import log_bounds

SCALE = 10**13
M = 42
Z = F(1, 6)
C = F(5, 8)
OMEGA_MESH = 10_000
T_MESH = 6 * OMEGA_MESH
QUARTET_CELLS = 2400


def floor(r):
    return r.numerator // r.denominator


def ceil(r):
    return -floor(-r)


def raster(a, b):
    assert a <= b
    return floor(a * SCALE), ceil(b * SCALE)


@cache
def log_box(x):
    """Enclose a logarithm by its positive atanh series and geometric remainder."""
    assert x >= 1
    return raster(*log_bounds(x, count=26))


def show(box, digits=6):
    lo, hi = box
    a, b = floor(lo * 10**digits), ceil(hi * 10**digits)

    def fmt(v):
        return (
            ("-" if v < 0 else "")
            + str(abs(v) // 10**digits)
            + "."
            + str(abs(v) % 10**digits).zfill(digits)
        )

    return "[" + fmt(a) + ", " + fmt(b) + "]"


def quartet():
    """Outward product boxes. All three factors and both logarithms are nonnegative."""
    lo = hi = 0
    step = F(1, 6 * QUARTET_CELLS)
    for i in range(QUARTET_CELLS):
        a = F(1, 3) + i * step
        b = a + step
        # s(1-s) increases up to 1/2.
        l = (
            (F(4, 3) - 2 * b)
            * log_box(6 * a - 1)[0]
            * log_box(5 - 6 * b)[0]
            / (b * (1 - b) * SCALE**2)
        )
        u = (
            (F(4, 3) - 2 * a)
            * log_box(6 * b - 1)[1]
            * log_box(5 - 6 * a)[1]
            / (a * (1 - a) * SCALE**2)
        )
        low, high = raster(l, u)
        lo += low
        hi += high
    return F(lo, SCALE) * step, F(hi, SCALE) * step


class Buchstab:
    """Bound U(u)=u*omega(u) and use that U is nondecreasing for u>=1."""

    def __init__(self, n):
        self.n = n
        self.lo = [SCALE] * (6 * n + 1)
        self.hi = self.lo.copy()
        # U=1 on [1,2]. For u>=2, U'=omega(u-1)=U(u-1)/(u-1).
        for j in range(2 * n, 6 * n):
            self.lo[j + 1] = self.lo[j] + self.lo[j - n] // (j + 1 - n)
            self.hi[j + 1] = self.hi[j] + (-(-self.hi[j + 1 - n] // (j - n)))

    def omega(self, a, b):
        assert 1 <= a <= b <= 6
        lower_u = F(self.lo[floor(a * self.n)], SCALE)
        upper_u = F(self.hi[ceil(b * self.n)], SCALE)
        return lower_u / b, upper_u / a

    def u6(self):
        return F(self.lo[-1], SCALE), F(self.hi[-1], SCALE)


def weight(a, b):
    # f_m(t)=t - t(1-t)^m + (1-t)t^m, and w=1+2t-f_m.
    lo = 1 + a + a * (1 - b) ** M - (1 - a) * b**M
    hi = 1 + b + b * (1 - a) ** M - (1 - b) * a**M
    assert 0 < lo <= hi
    return lo, hi


def certificate():
    c4 = quartet()
    bu = Buchstab(OMEGA_MESH)
    rough = bu.u6()
    eps = 8 * (1 - Z) ** M
    ll, lu = (F(v, SCALE) for v in log_box(F(11, 4)))
    budget = F(1, 4) + F(16, 5) * ll, F(1, 4) + F(16, 5) * lu
    ll, lu = (F(v, SCALE) for v in log_box(F(5, 3)))
    main = 2 * ll - c4[1] - 1 + rough[0], 2 * lu - c4[0] - 1 + rough[1] + eps
    # In 1+lambda only semiprimes and quartets remain. Their unweighted count
    # is 2(log 5+N4), N4>=0. W42 vanishes there; their signed Z is
    # 2(2log(5/3)-C4). At any cutoff the marked parity debit is at most twice
    # the genuine marked debit, since every underlying site has multiplier 0 or 2.
    parity_lo = 2 * (F(log_box(F(5))[0], SCALE) + 2 * ll - c4[1])
    print("C4", show(c4), "6 omega(6)", show(rough), "epsilon", show((0, eps)))
    print("v, uniform budget B, arithmetic mean H, B-H, even-parity lower bound")
    cum = [0, 0, 0, 0]
    denom = T_MESH * SCALE

    def get():
        b = budget[0] - F(cum[1], denom), budget[1] - F(cum[0], denom)
        h = main[0] - F(cum[3], denom), main[1] - F(cum[2], denom)
        return b, h, (b[0] - h[1], b[1] - h[0]), parity_lo - 2 * F(cum[3], denom)

    data = {Z: get()}
    left, right = Z, None
    for k in range(int(Z * T_MESH), T_MESH // 4):
        a, b = F(k, T_MESH), F(k + 1, T_MESH)
        wl, wh = weight(a, b)
        # t(c-t) is increasing on this range, t<=1/4<c/2.
        bl, bh = raster(2 * wl / (b * (C - b)), 2 * wh / (a * (C - a)))
        ol, oh = bu.omega(6 * (1 - b), 6 * (1 - a))
        assert oh < F(57, 100) and 2 / (C - a) > 6 * oh
        hl, hh = raster(6 * ol * wl / b, 6 * oh * wh / a)
        for i, v in enumerate((bl, bh, hl, hh)):
            cum[i] += v
        bb, hm, difference, par = get()
        if difference[0] > 0:
            left = b
        if difference[1] < 0 and right is None:
            right = b
        if b in (F(19, 100), F(1, 5), F(1, 4)):
            data[b] = bb, hm, difference, par
    for v, (b, h, d, par) in data.items():
        print(v, show(b), show(h), show(d), ">=" + show((par, par))[1:].split(",")[0])

    b19, h19, d19, parity19 = data[F(19, 100)]
    b20, h20, d20, _ = data[F(1, 5)]
    b25, h25, _, _ = data[F(1, 4)]
    assert d19[0] > 0 and d20[1] < 0
    assert F("1.145") < b25[0] <= b25[1] < h25[0]
    assert parity19 > b19[1] and parity19 > F("3.99")
    assert F(".19") < left < right < F(".20")
    print(
        "unique crossover lies in",
        show((left, right)),
        "(endpoint mesh points",
        left,
        right,
        ")",
    )
    print("all comparisons certified with rational arithmetic")


if __name__ == "__main__":
    certificate()
