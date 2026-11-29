"""Test the B1_70 large-j contribution at the B1_64 starts. Use --failures for all failed starts."""
from argparse import ArgumentParser
from collections import Counter, defaultdict
from fractions import Fraction
from math import isqrt

from b1_25_transfer_gate import factor_interval
from b1_31_visible_cofactor_rows import LARGE, RECORDS, S, lg
from b1_42_reciprocal_sample import mangoldt_sieve
from b1_55_pair_debit import add, overlap
from b1_62_quarter_divisors import integer_root
from b1_64_triple_rows import credit_box, norm_logs
from b1_68_partner_powers import LIMIT, actual_weight, at_most, times_ratio
from b1_69_complementary_rows import Q, ZERO, display, harmonic_lookup, normalize, sub


def audit(p, prime, powers):
    H = 1 + isqrt(4*p)
    factors = factor_interval(p, H)
    gap = next(i for i, f in enumerate(factors) if len(f) == 1)
    widths = {'full': H, 'gap': gap}
    J = integer_root(p**403, 1000) + 1  # A prime p is never a 1000th power.
    assert (J-1)**1000 < p**403 < J**1000
    z, v = integer_root(p, 6), integer_root(p**19, 100)
    split, top = integer_root(p**23, 100), integer_root(p**39, 100)
    thin = integer_root(p, 50)
    rows = [(q, b, v if b <= split else thin)
            for q in range(z+1, v+1) if prime[q]
            for b in range(v+1, top+1) if prime[b]]
    harmonic = harmonic_lookup({J-1} | {p//(q*b*D) for q,b,D in rows})
    counts = {k: Counter(rows=len(rows)) for k in widths}
    sums = {k: defaultdict(lambda: ZERO) for k in widths}
    for q,b,D in rows:
        qb = q*b
        t,u,C = norm_logs(p,q,b)
        A = credit_box(t,u)
        row_limit = p//(qb*D)
        candidates = {k: Counter() for k in widths}
        for c in range(p//qb+1, (p+H)//qb+1):
            n = qb*c
            f = factors[n-p-1].copy()
            f.remove(q)
            f.remove(b)
            labels = []
            for a, multiplicity in Counter(f).items():
                d = 1
                for exponent in range(1, multiplicity+1):
                    d *= a
                    j = c//d
                    if j >= J and d >= D:
                        labels.append((a, d, j, exponent))
            if not labels:
                continue
            _, w = actual_weight(n,q,b,c)
            for a,d,j,exponent in labels:
                value = times_ratio(w, (lg(a),lg(a)+1), S,S)
                for k in (('full','gap') if n <= p+gap else ('full',)):
                    if d == D:
                        counts[k]['excluded_equal_D'] += 1
                        continue
                    assert j >= 2 and d < c
                    candidates[k][d] += 1
                    counts[k].update(hits=1, higher=int(exponent>1), at_J=int(j==J))
                    sums[k]['actual'] = add(sums[k]['actual'], value)
                    if exponent>1:
                        sums[k]['higher'] = add(sums[k]['higher'], value)

        for k,h in widths.items():
            ah = A[0]*h,A[1]*h
            if J <= row_limit:
                hr = sub(harmonic[row_limit], harmonic[J-1])
                ref = times_ratio(ah,(S*hr[0],S*hr[1]),qb*C[0]*Q,qb*C[1]*Q)
                sums[k]['harmonic'] = add(sums[k]['harmonic'],ref)
            counts[k]['nonempty_reference_rows'] += int(J<=row_limit)
            seen = Counter()
            for d in range(D+1, (p+h)//(qb*J)+1):
                a = d if prime[d] else powers.get(d)
                if a is None:
                    continue
                denominator = qb*d
                actual = max(0, (p+h)//denominator - max(J-1,p//denominator))
                pooled = (p+h)//denominator-p//denominator if denominator*J<=p else 0
                assert pooled <= actual
                if actual:
                    seen[d] = actual
                boundary = actual-pooled
                if boundary:
                    assert p < denominator*J <= p+h
                    counts[k]['boundary'] += boundary
                log_iv = lg(a),lg(a)+1
                if denominator*J<=p:
                    val = times_ratio(ah,log_iv,denominator*C[0],denominator*C[1])
                    sums[k]['floor_ref'] = add(sums[k]['floor_ref'], val)
                for field, number in (('floor_obs',pooled),('boundary',boundary)):
                    if number:
                        val = times_ratio((A[0]*number,A[1]*number),log_iv,*C)
                        sums[k][field] = add(sums[k][field],val)
            assert seen == candidates[k], (p,q,b,k)
    results = {}
    for k,h in widths.items():
        raw = sums[k]
        val = {f:normalize(raw[f],p,h) for f in
               ('actual','higher','harmonic','floor_obs','floor_ref','boundary')}
        val['excess'] = sub(val['actual'],val['harmonic'])
        val['floor_error'] = sub(val['floor_obs'],val['floor_ref'])
        val['reference_change'] = sub(val['floor_ref'],val['harmonic'])
        val['weight_change'] = sub(val['actual'],add(val['boundary'],val['floor_obs']))
        val['omit_higher_error'] = sub(val['excess'],val['higher'])
        parts = add(add(val['floor_error'],val['reference_change']),
                    add(val['boundary'],val['weight_change']))
        assert overlap(parts,val['excess'])
        assert all(b-a < Fraction(1,10**15) for a,b in val.values())
        results[k] = h,J,counts[k],val
    return results


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--failures', action='store_true')
    args = parser.parse_args()
    prime,powers = mangoldt_sieve(10_000_000)
    sample = {prime.find(b'\x01',10**s+9*i*10**s//32) for s in range(3,7) for i in range(32)}
    sample.add(prime.rfind(b'\x01',0,10_000_001))
    holds = set(RECORDS) | {10_000_019,1_300_000_003,LARGE}
    starts = sample | holds
    assert len(starts)==141
    totals = defaultdict(Counter)
    for p in sorted(starts):
        for k,(h,J,counts,val) in audit(p,prime,powers).items():
            def two_sided(field):
                lo,hi = val[field]
                return at_most((lo,hi),LIMIT) and at_most((-hi,-lo),LIMIT)
            passes = {field:two_sided(field) for field in
                      ('excess','floor_error','reference_change','omit_higher_error')}
            passes['upper'] = at_most(val['excess'],LIMIT)
            totals[k].update(counts)
            totals[k].update(windows=1,reference_windows=int(counts['nonempty_reference_rows']>0),
                             hit_windows=int(counts['hits']>0),boundary_windows=int(counts['boundary']>0))
            totals[k].update({'pass_'+f:int(ok) for f,ok in passes.items()})
            if p in holds or (args.failures and not passes['excess']):
                print(p,k,'h',h,'J',J,'counts',dict(counts),'normalized',
                      {f:display(x) for f,x in val.items()},'passes',passes)
    for k,v in totals.items():
        print('summary',k,dict(v))
    print('All prime powers by factorization matched a separate enumeration of divisor rows.')


if __name__ == '__main__':
    main()
