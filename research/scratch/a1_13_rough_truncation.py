"""Test the radical exceptional set and its two-coordinate charge in A1_13."""
from collections import Counter
from functools import lru_cache
from itertools import product
from math import isqrt, prod

STARTS = (7, 23, 113, 1009, 1327, 10007, 31397, 100003, 370261, 492113,
          1000003, 1357201, 2010733, 10000019, 9000000001)
CUTOFFS = ((3, 5), (7, 12), (13, 40), (31, 91), (47, 301))


@lru_cache(maxsize=100000)
def factor(n):
    out = []
    d = 2
    while d*d <= n:
        if n % d == 0:
            e = 0
            while n % d == 0:
                n //= d
                e += 1
            out.append((d, e))
        d += 1
    if n > 1:
        out.append((n, 1))
    return out


def data(factors, z, cutoff):
    small = [q for q, _ in factors if q < z]
    terms = [(1, 1)]
    for q in small:
        terms += [(q*d, -v) for d, v in terms]
    rad = prod(small)
    bounded = sum(v for d, v in terms if d < cutoff)
    rough = int(not small)
    tau = prod(e+1 for _, e in factors)
    assert abs(bounded) <= tau
    assert bounded == rough or rad >= cutoff
    return bounded, rough, int(rad >= cutoff), tau


def divisor_convolution(n, factors, z, cutoff):
    divisors = [1]
    for q, e in factors:
        divisors = [d * q**a for d in divisors for a in range(e+1)]
    truncated = sum(data(factor(d),z,cutoff)[0]*data(factor(n//d),z,cutoff)[0] for d in divisors)
    _, rough, bad, tau = data(factors,z,cutoff)
    assert truncated == tau * rough or bad
    return truncated != tau * rough


def radical_gate(z):
    # Sum rad(n) exactly in two ways, via its divisor expansion at exponent 1.
    for Y in (10, 49, 127, 400):
        factors = {n: factor(n) for n in range(1,Y+1)}
        total = sum(prod(q for q,_ in fs if q < z) for fs in factors.values())
        coefficients = {d: prod(q-1 for q,_ in fs) for d,fs in factors.items()
                        if all(q < z and e==1 for q,e in fs)}
        assert total == sum(phi*(Y//d) for d,phi in coefficients.items())


def product_site_gate():
    counts = Counter()
    for p in STARTS[:-1]:
        # The smaller coordinate is at the cube-root scale.
        lo = 1
        while (lo+1)**3 <= p:
            lo += 1
        box = range(lo + 1, 5*lo//4 + 1)
        for z, cutoff in CUTOFFS:
            k0, power = 0, 1
            while power < cutoff:
                power *= z-1
                k0 += 1
            for h in (max(1,isqrt(p)//4), isqrt(p), 8*isqrt(p)):
                by_site = {}
                for q in box:
                    tq,rq,_,tauq = data(factor(q),z,cutoff)
                    for r in range(p//q+1,(p+h)//q+1):
                        tr,rr,_,taur = data(factor(r),z,cutoff)
                        n = q*r
                        vals = by_site.setdefault(n,[0,0,0,0])
                        vals[0] += abs(tq*tr-rq*rr)
                        if rq and rr:
                            vals[1] += 1
                            vals[2] += tauq*taur
                            vals[3] += (tauq*taur)**3
                edges = mass = moment_budget = 0
                for n,(err,ne,w,w3) in by_site.items():
                    _,rough,_,tau = data(factor(n),z,cutoff)
                    assert err * 2**k0 <= 2*tau**4
                    assert not err or tau >= 2**k0
                    assert not ne or rough
                    assert w3 <= rough*tau**7
                    edges += ne
                    mass += w
                    moment_budget += rough*tau**7
                    counts["changed product sites"] += bool(err)
                assert mass**3 <= edges**2 * moment_budget
                counts["cropped configurations"] += 1
                counts["distinct product sites per window"] += len(by_site)
                counts["nonempty rough configurations"] += bool(edges)
    print("unbalanced product-site gate",dict(counts))


def main():
    counts = Counter()
    product_site_gate()
    for z, _ in CUTOFFS:
        radical_gate(z)
    for p in STARTS:
        lo = isqrt(1600*p)//41
        hi = 21*lo//20
        box = range(max(2, lo+1), hi+1)
        facts = {n: factor(n) for n in box}
        for z, cutoff in CUTOFFS:
            vals = {n: data(facts[n], z, cutoff) for n in box}
            counts["coordinate checks"] += len(box)
            counts["eligible radical"] += sum(v[2] for v in vals.values())
            counts["actual mismatch"] += sum(v[0] != v[1] for v in vals.values())
            if p in STARTS[:-1]:
                counts["convolution coordinates"] += len(box)
                counts["convolution changes"] += sum(divisor_convolution(n,facts[n],z,cutoff) for n in box)
            for h in (isqrt(p), max(1,isqrt(p)//4), 8*isqrt(p)):
                bad = error = fourth_q = fourth_r = edge_count = 0
                rough_pairs = rough_weight = rough_q4 = rough_r4 = 0
                max_degree = (h + max(lo,1)) // max(lo+1,2) + 1
                for q in box:
                    partners = range(max(box.start, p//q+1), min(box.stop, (p+h)//q+1))
                    assert len(partners) <= max_degree
                    tq, rq, bq, tauq = vals[q]
                    for r in partners:
                        tr, rr, br, taur = vals[r]
                        bad += bool(bq or br)
                        error += abs(tq*tr-rq*rr)
                        fourth_q += tauq**4
                        fourth_r += taur**4
                        edge_count += 1
                        if rq and rr:
                            rough_pairs += 1
                            rough_weight += tauq * taur
                            rough_q4 += tauq**4
                            rough_r4 += taur**4
                if p <= 2010733:
                    assert error == sum(abs(vals[q][0]*vals[r][0] - vals[q][1]*vals[r][1])
                                        for q,r in product(box,repeat=2) if p < q*r <= p+h)
                    counts["direct enumerations"] += 1
                assert error**4 <= 16 * bad**2 * fourth_q * fourth_r
                assert rough_weight**4 <= rough_pairs**2 * rough_q4 * rough_r4
                counts["nonempty rough weighted configurations"] += bool(rough_weight)
                counts["rough incidences"] += rough_pairs
                assert fourth_q == fourth_r
                assert bad <= 2 * max_degree * sum(v[2] for v in vals.values())
                counts["edge configurations"] += 1
                counts["ordered incidences"] += edge_count
                counts["positive error"] += bool(error)
                counts["total absolute error"] += error
    # A single truncated divisor sum can give a negative coefficient.
    assert data(factor(30),7,8)[:3] == (-1,0,1)
    print(dict(counts))
    print("negative control", "n=30, z=7, cutoff=8, truncated=-1, rough=0, radical=30")


if __name__ == "__main__":
    main()
