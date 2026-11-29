"""Finite compensated weights preserving genuine smaller-side rows and both scalars.

Run python3 -B research/scratch/b1_79_joint_partner.py [--details]. The
paper's exponent boxes are sufficient asymptotic sources. This gate searches
broader finite supplies satisfying the same sitewise arithmetic requirements.
"""

from argparse import ArgumentParser
from collections import Counter, defaultdict
from dataclasses import dataclass
from fractions import Fraction as F
from math import isqrt

from b1_25_transfer_gate import factor_interval
from b1_31_visible_cofactor_rows import LARGE, RECORDS, S, lg, power
from b1_77_balanced_pair_bound import panel

ZERO = (F(0), F(0))
UNIT = (F(1), F(1))
STRESS = (287347, 637883, 638159, 359761)


def exact(x):
    return F(x), F(x)


def plus(a, b):
    return a[0] + b[0], a[1] + b[1]


def neg(a):
    return -a[1], -a[0]


def minus(a, b):
    return plus(a, neg(b))


def times(a, b):
    products = [x * y for x in a for y in b]
    return min(products), max(products)


def divide(a, b):
    assert b[0] > 0
    return times(a, (1 / b[1], 1 / b[0]))


def log_value(n):
    return (F(lg(n), S), F(lg(n) + int(n != 1), S))


def average(values):
    lo, hi = zip(*values)
    return sum(lo) / len(lo), sum(hi) / len(hi)


def mix_fraction(target, low, high):
    if not low[1] < target[0] <= target[1] < high[0]:
        return None
    w = divide(minus(target, low), minus(high, low))
    assert 0 < w[0] <= w[1] < 1
    return w


@dataclass(frozen=True)
class Site:
    n: int
    factors: tuple
    small: int
    large: int
    middle: int
    smaller_label: int
    partner_labels: tuple


def make_pool(p, width, factors):
    z = power(p, 1, 6)
    bottom, top = power(p, 12, 25), power(p, 247, 500)
    small, large = power(p, 23, 50), power(p, 53, 100)
    rlo, rhi = power(p, 513, 1000), power(p, 517, 1000)
    elllo, ellhi = power(p, 253, 500), power(p, 13, 25)
    ellmid = power(p, 51, 100)
    pools = defaultdict(list)
    raw_q, raw_partner = Counter(), Counter()
    # At every tested height floor(p^(1/10^18))=1.
    assert p.bit_length() < 10**18
    for n, fs in enumerate(factors[:width], p + 1):
        for label in set(fs):
            for raw, active in (
                (raw_q, bottom < label <= top),
                (raw_partner, elllo < label <= ellhi),
            ):
                if active:
                    for d in (1, 2, 3, 5, 7):
                        if n % (label * d) == 0:
                            raw[d] += 1
        if len(fs) == 1:
            pools["P"].append(Site(n, tuple(fs), 1, 1, 1, 0, ()))
            continue
        qs = [q for q in set(fs) if bottom < q <= top]
        name = None
        if (
            len(fs) == 2
            and z < fs[0] < fs[1]
            and bottom < fs[0] <= top
            and elllo < fs[1] <= large
            and small < fs[0]
        ):
            name = "recv"
        elif (
            n % 2
            and len(qs) == 1
            and fs[-1] == qs[0]
            and fs[-2] <= z
            and fs[-2] < fs[-1]
        ):
            name = "donor"
        elif (
            n % 2 == 0
            and fs[0] <= z
            and not qs
            and rlo < fs[-1] <= rhi
            and fs[-2] <= z
            and fs[-2] < fs[-1]
        ):
            name = "comp"
        elif fs[-1] <= z and not qs:
            name = "high-odd" if n % 2 else "high-even"
        elif (
            len(fs) == 2 and fs[0] in (2, 3) and fs[0] <= z and fs[1] > large and not qs
        ):
            name = "low-odd" if n % 2 else "low-even"
        if not name:
            continue
        charges = [1, 1, 1]
        for base, mul in Counter(fs).items():
            d = 1
            for _ in range(mul):
                d *= base
                if d <= small:
                    charges[0] *= base
                if d <= large:
                    charges[1] *= base
                if elllo < d <= ellmid:
                    charges[2] *= base
        a, b, mid = charges
        # Enforce all the true charge identities, including repeated small powers.
        if name == "recv" and not (a == 1 and b == n):
            continue
        if name in ("donor", "comp") and not (a == n // fs[-1] and b == n):
            continue
        if name.startswith("high-") and not a == b == n:
            continue
        if name.startswith("low-") and not a == b == fs[0]:
            continue
        partners = tuple(q for q in set(fs) if elllo < q <= ellhi)
        site = Site(n, tuple(fs), a, b, mid, qs[0] if qs else 0, partners)
        pools[name].append(site)
    for lo, hi, raw in ((bottom, top, raw_q), (elllo, ellhi, raw_partner)):
        candidates = {
            label for fs in factors[:width] for label in fs if lo < label <= hi
        }
        for d in (1, 2, 3, 5, 7):
            assert raw[d] == sum(
                (p + width) // (label * d) - p // (label * d) for label in candidates
            )
    return pools, raw_q, raw_partner


def audit(p, width, inputs, aperture):
    pools, raw_q, raw_partner = inputs

    def sources(key):
        return pools.get(key, [])

    receivers = defaultdict(list)
    donors = defaultdict(list)
    for t in sources("recv"):
        if t.factors[-1] > aperture:
            receivers[t.smaller_label].append(t)
    for t in sources("donor"):
        if t.factors[0] > aperture:
            donors[t.smaller_label].append(t)
    capacities = {
        q: min(19 * len(sites), len(donors[q])) for q, sites in receivers.items()
    }
    capacity = sum(capacities.values())
    primes = len(sources("P"))
    out = dict(
        windows=1,
        aperture=aperture,
        P=primes,
        E=sum(map(len, receivers.values())),
        cov=sum(v > 0 for v in capacities.values()),
        capacity=capacity,
        comp=len(sources("comp")),
        raw_q=tuple(raw_q[d] for d in (1, 2, 3, 5, 7)),
        raw_ell=tuple(raw_partner[d] for d in (1, 2, 3, 5, 7)),
    )
    if not primes or not capacity:
        return out, "no-primes" if not primes else "no-row-capacity"
    refills = [sources(k) for k in ("low-odd", "high-odd", "low-even", "high-even")]
    if not sources("comp") or not all(refills):
        return out, "missing-comp" if not sources("comp") else "missing-refill"
    # For one prescribed terminal unit spread across the q's by capacity.
    odd_target = ZERO
    partner_gain = ZERO
    for q, c in capacities.items():
        if not c:
            continue
        part = exact(F(c, capacity))
        odd_target = plus(
            odd_target, times(part, average([log_value(t.small) for t in donors[q]]))
        )
        partner_gain = plus(
            partner_gain,
            times(part, average([log_value(t.factors[-1]) for t in receivers[q]])),
        )
    comp = sources("comp")
    comp_unit = divide(partner_gain, average([log_value(t.factors[-1]) for t in comp]))
    even_target = average([log_value(t.small) for t in comp])
    lo_o, hi_o, lo_e, hi_e = [
        average([log_value(t.small) for t in group]) for group in refills
    ]
    odd_frac = mix_fraction(odd_target, lo_o, hi_o)
    even_frac = mix_fraction(even_target, lo_e, hi_e)
    if odd_frac is None or even_frac is None:
        return out, "unbracketed"
    # Use the largest certified integer number of terminal units under the
    # fixed capacity profile, with pointwise added weight at most 19 throughout.
    caps = [
        F(primes),
        F(capacity),
        len(comp) / comp_unit[1],
        19 * len(refills[0]) / (1 - odd_frac[0]),
        19 * len(refills[1]) / odd_frac[1],
        19 * len(refills[2]) / (comp_unit[1] * (1 - even_frac[0])),
        19 * len(refills[3]) / (comp_unit[1] * even_frac[1]),
    ]
    moved = min(caps).__floor__()
    if not moved:
        return out, "below-one"
    x = exact(moved)
    y = times(x, comp_unit)
    groups = [(sources("P"), neg(x)), (comp, neg(y))]
    for q, c in capacities.items():
        if c:
            mass = exact(F(moved * c, capacity))
            groups += [(receivers[q], mass), (donors[q], neg(mass))]
    groups += list(
        zip(
            refills,
            [
                times(x, minus(UNIT, odd_frac)),
                times(x, odd_frac),
                times(y, minus(UNIT, even_frac)),
                times(y, even_frac),
            ],
        )
    )
    # Independently price the original site sums and row changes on the new weights.
    changes = defaultdict(lambda: ZERO)
    seen = set()
    max_added = F(0)
    for group, mass in groups:
        inc = times(mass, exact(F(1, len(group))))
        assert -1 <= inc[0] <= inc[1] <= 19
        max_added = max(max_added, inc[1])
        sums = Counter()
        logs = {k: ZERO for k in ("B46", "B53", "B510-506")}
        for t in group:
            assert t.n not in seen
            seen.add(t.n)
            sums["mass"] += 1
            sums["odd"] += t.n % 2
            sums["prime"] += int(len(t.factors) == 1)
            for key, charge in zip(logs, (t.small, t.large, t.middle)):
                logs[key] = plus(logs[key], log_value(charge))
            if t.smaller_label:
                for d in range(1, max(7, aperture) + 1):
                    if (t.n // t.smaller_label) % d == 0:
                        sums[("q", t.smaller_label, d)] += 1
            for ell in t.partner_labels:
                for d in (1, 2, 3, 5, 7):
                    if (t.n // ell) % d == 0:
                        sums[("ell", d)] += 1
        for key, value in logs.items():
            changes[key] = plus(changes[key], times(inc, value))
        for key, value in sums.items():
            changes[key] = plus(changes[key], times(inc, exact(value)))
    for key in ["mass", "odd", "B46", "B53"] + [
        k for k in changes if isinstance(k, tuple) and k[0] == "q" and k[-1] <= aperture
    ]:
        assert changes[key][0] <= 0 <= changes[key][1]
        assert changes[key][1] - changes[key][0] < F(1, 10**12)
    assert changes["prime"] == exact(-moved)
    assert changes["mass"][0] <= 0 <= changes["mass"][1]
    # Report the first changing small q-side divisor even beyond the imposed aperture.
    first = 0
    for d in range(2, 8):
        if any(changes[("q", q, d)] != ZERO for q in capacities):
            first = d
            break
    apert_ell = [changes[("ell", d)] for d in (1, 2, 3, 5, 7)]
    low, high = log_value(p)
    # Finite .520 cutoff can exclude a recipient at the right endpoint.
    # Keep the larger-side sieve stress test on its stated literal interval.
    observed = F(0)
    for q, sites in receivers.items():
        eligible = sum(t.factors[-1] in t.partner_labels for t in sites)
        inc = F(moved * capacities[q], capacity * len(sites))
        observed += eligible * (1 + inc)
    gain = ZERO
    for q, sites in receivers.items():
        if capacities[q]:
            added = exact(F(moved * capacities[q], capacity * len(sites)))
            for site in sites:
                w = plus(UNIT, times(exact(2), divide(log_value(q), log_value(site.n))))
                gain = plus(gain, times(added, w))
    gain = times(gain, (low / width, high / width))
    for iv in [gain, *apert_ell, changes["B510-506"]]:
        assert iv[1] - iv[0] < F(1, 10**12)
    lhs = F(observed) * low / width
    rhs = F(observed) * high / width
    assert rhs < F(7, 10) or lhs > F(7, 10)
    out.update(
        moved=moved,
        deleted=int(moved == primes),
        gain_over_N=float(gain[0]),
        first=first,
        over_sieve=int(lhs > F(7, 10)),
        max_weight=float(1 + max_added),
        weighted_band_over_N=float(lhs),
        mid_per_H=float(changes["B510-506"][0] / width),
        ell=tuple(float(v[0]) for v in apert_ell),
        y=float(y[0]),
    )
    return out, "active"


def main():
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("--details", action="store_true")
    args = cli.parse_args()
    starts = sorted(set(panel()) | set(STRESS))
    totals = defaultdict(Counter)
    for p in starts:
        h = 1 + isqrt(4 * p)
        factors = factor_interval(p, h)
        gap = next(i for i, fs in enumerate(factors) if len(fs) == 1)
        for kind, width in (("full", h), ("gap", gap)):
            pools = make_pool(p, width, factors)
            for aperture in (1, 2, 3, 5, 7):
                row, status = audit(p, width, pools, aperture)
                c = totals[kind, aperture]
                c[status] += 1
                for key in ("P", "E", "capacity", "moved", "deleted", "over_sieve"):
                    c[key] += row.get(key, 0)
                if (
                    args.details
                    or status == "active"
                    or p in (*STRESS, *RECORDS, LARGE)
                ):
                    print("row", p, kind, aperture, status, row)
    print("starts", len(starts))
    for k, v in sorted(totals.items()):
        print("total", *k, dict(v))


if __name__ == "__main__":
    main()
