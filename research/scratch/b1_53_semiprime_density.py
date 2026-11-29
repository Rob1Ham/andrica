"""B1_53. Genuine semi-prime band and clipped B1_30 weight in physical windows.

Run python3 -B research/scratch/b1_53_semiprime_density.py. The frozen band is
p^(1/5)<=u<=p^(2/5) with n=u*v and both factors prime, u<=v. Every reported
mass or count is normalized by h/log(p) with h the actual physical crop width.
"""

from bisect import bisect_right
from collections import Counter, defaultdict
from fractions import Fraction as F
from math import isqrt

from b1_23_richert_gate import RECORDS, SCALE, primes_to
from b1_24_rough_gate import log_floor
from b1_25_transfer_gate import factor_interval, marked_weights
from b1_31_visible_cofactor_rows import LARGE, S, lg
from b1_42_reciprocal_sample import mangoldt_sieve
from b1_45_exceptional_rows import primes_in_row

B = F(8307, 54800)
A = F(117, 274)
FLOOR = F(48621, 100000)
TOL = F(1, 20)


def log_ratio(q):
    """2*atanh((q-1)/(q+1)); bound the omitted positive tail geometrically."""
    x = (q - 1) / (q + 1)
    assert 0 < x < 1
    n = 55
    lo = 2 * sum(x ** (2 * j + 1) / (2 * j + 1) for j in range(n))
    return lo, lo + 2 * x ** (2 * n + 1) / ((2 * n + 1) * (1 - x * x))


def constants():
    assert B < F(1, 5) < F(2, 5) < A
    # Integral of dt/[t(1-t)], and of (t-b)/(a-b) against the same measure.
    count = log_ratio(F(8, 3))
    first = log_ratio(F(4, 3))
    ramp = ((first[0] - B * count[1]) / (A - B), (first[1] - B * count[0]) / (A - B))
    assert F("0.50468620987140959") < ramp[0] <= ramp[1] < F("0.50468620987140960")
    assert F("0.98082925301172623") < count[0] <= count[1] < F("0.98082925301172624")
    assert ramp[0] - FLOOR > F(".0184762098714")
    return ramp, count


def weights(p, small):
    lp = lg(p)
    primitive = {}
    p117 = p**117
    for u in small:
        lu = lg(u)
        if u**6 <= p:
            continue
        if 1_000_000 * lu > 499_999 * (lp + 1):
            continue
        assert 1_000_000 * (lu + 1) < 499_999 * lp
        if u**274 >= p117:
            raw = 15093 * lp, 15093 * (lp + 1)
        else:
            raw = 54800 * lu - 8307 * (lp + 1), 54800 * (lu + 1) - 8307 * lp
        assert 0 < raw[0] <= raw[1] <= 15093 * (lp + 1)
        primitive[u] = raw
    independent = marked_weights(p, small, log_floor(p))
    assert set(independent) == set(primitive)
    assert S % SCALE == 0
    for u, (l, h) in independent.items():
        x, y = primitive[u]
        assert x <= h * (S // SCALE) and l * (S // SCALE) <= y
    return primitive


def setup(p, flags, primes):
    H = 1 + isqrt(4 * p)
    site_factors = factor_interval(p, H)
    products = []
    for i, f in enumerate(site_factors, 1):
        if len(f) == 2:
            u, v = f
            assert u * v == p + i and u <= v
            products.append((i, u, v))
    # Independent complete census by first prime, independently sieving the
    # second factor in its exact reciprocal interval (includes prime squares).
    check = []
    for u in primes:
        if u * u > p + H:
            break
        for v in primes_in_row(max(u, p // u + 1), (p + H) // u, flags, primes):
            check.append((u * v - p, u, v))
    assert products == sorted(check)
    prime_sites = [i for i, f in enumerate(site_factors, 1) if len(f) == 1]
    assert prime_sites == [q - p for q in primes_in_row(p + 1, p + H, flags, primes)]
    mass = weights(p, {u for _, u, _ in products})
    events = []
    for i, u, v in products:
        band = p <= u**5 <= p * p
        if band:
            assert u < v and u in mass
            lu, lp = lg(u), lg(p)
            assert mass[u] == (
                54800 * lu - 8307 * (lp + 1),
                54800 * (lu + 1) - 8307 * lp,
            )
        if u in mass:
            events.append((i, band, *mass[u]))
    positions = [i for i, band, lo, hi in events]
    # Columns: band count, band scaled low, high, then all three for full ramp.
    pref = [(0, 0, 0, 0, 0, 0)]
    for i, band, lo, hi in events:
        old = pref[-1]
        inc = (int(band), lo * band, hi * band, 1, lo, hi)
        pref.append(tuple(x + y for x, y in zip(old, inc)))
    return H, prime_sites, positions, pref


def near(iv, ref):
    lo, hi = iv[0] - ref[1], iv[1] - ref[0]
    if lo >= -TOL and hi <= TOL:
        return True
    assert lo > TOL or hi < -TOL
    return False


def above(iv, t):
    if iv[0] > t:
        return True
    assert iv[1] <= t
    return False


def gate(p, a, b, prime_sites, pos, pref, ramp, count):
    h = b - a
    lp = lg(p)
    left, right = bisect_right(pos, a), bisect_right(pos, b)
    n, wl, wu, nn, ml, mu = [y - x for x, y in zip(pref[left], pref[right])]
    N = (F(n * lp, h * S), F(n * (lp + 1), h * S))
    allN = (F(nn * lp, h * S), F(nn * (lp + 1), h * S))
    den = 15093 * h * S
    W = F(wl, den), F(wu, den)
    allW = F(ml, den), F(mu, den)
    pi = bisect_right(prime_sites, b) - bisect_right(prime_sites, a)
    assert all(v[1] - v[0] < F(1, 10**16) for v in (W, allW, N, allN))
    assert W[0] <= allW[0] and W[1] <= allW[1] and W[0] <= N[1]
    return dict(
        band_demand=above(W, FLOOR),
        all_ramp_demand=above(allW, FLOOR),
        count_demand=above(N, FLOOR),
        band_near=near(W, ramp),
        count_near=near(N, count),
        n=n,
        nn=nn,
        W=W,
        allW=allW,
        N=N,
        allN=allN,
        pi=pi,
    )


def main():
    ramp, count = constants()
    print(
        "certified ramp between .50468620987140959 and .50468620987140960; count between .98082925301172623 and .98082925301172624"
    )
    flags, _ = mangoldt_sieve(10_000_000)
    distributed = {
        flags.find(b"\x01", 10**d + 9 * i * 10**d // 32)
        for d in range(3, 7)
        for i in range(32)
    }
    distributed.add(flags.rfind(b"\x01", 0, 10_000_001))
    assert len(distributed) == 129
    base = primes_to(isqrt(LARGE + 1 + isqrt(4 * LARGE)))
    groups = {
        "records": set(RECORDS),
        "distributed": distributed,
        "large": {10_000_019, 1_300_000_003, LARGE},
    }
    groups["all"] = set.union(*groups.values())
    stats = defaultdict(Counter)
    ranges = defaultdict(dict)
    for p in sorted(groups["all"]):
        assert all(p % q for q in base if q * q <= p)
        h, prime_sites, pos, pref = setup(p, flags, base)
        areas = [("full", 0, h), ("gap", 0, prime_sites[0] - 1)]
        areas.extend(
            ("eighth", k * h // 8, (k + 1) * h // 8)
            for k in range(8)
            if k * h // 8 < (k + 1) * h // 8
        )
        for kind, a, b in areas:
            result = gate(p, a, b, prime_sites, pos, pref, ramp, count)
            for group, starts in groups.items():
                if p not in starts:
                    continue
                key = group, kind
                st = stats[key]
                st.update(
                    cases=1,
                    prime_empty=int(result["pi"] == 0),
                    band_hits=result["n"],
                    all_hits=result["nn"],
                )
                for tag in (
                    "band_demand",
                    "all_ramp_demand",
                    "count_demand",
                    "band_near",
                    "count_near",
                ):
                    st[tag] += int(result[tag])
                    if result["pi"] == 0:
                        st["prime_empty_" + tag] += int(result[tag])
                for tag in ("W", "allW", "N"):
                    lo, hi = result[tag]
                    prev = ranges[key].get(tag, ((lo, p), (hi, p)))
                    ranges[key][tag] = min(prev[0], (lo, p)), max(prev[1], (hi, p))
            if p in groups["records"] | groups["large"] and kind != "eighth":
                print(
                    "gate",
                    p,
                    kind,
                    "width",
                    b - a,
                    "pi",
                    result["pi"],
                    "band/all counts",
                    result["n"],
                    result["nn"],
                    "band/all weights, counts normalized",
                    *(
                        round(float(result[t][0]), 9)
                        for t in ("W", "allW", "N", "allN")
                    ),
                )
    for key, c in stats.items():
        print("summary", key, dict(c))
        print(
            "range",
            key,
            {
                t: (round(float(lo), 8), p, round(float(hi), 8), q)
                for t, ((lo, p), (hi, q)) in ranges[key].items()
            },
        )
    print(
        "All threshold comparisons are directed; normalized enclosures narrower than 1e-16."
    )


if __name__ == "__main__":
    main()
