"""Gate for the one-grid-label square. Run from the repository root with Python 3."""
from collections import Counter
from decimal import Decimal, localcontext
from fractions import Fraction as F
from itertools import combinations, product
from math import isqrt

from a1_03_tent_gate import PI, add, div_pos, log_int, out, positive_sincos, scale, sq
from b1_31_visible_cofactor_rows import RECORDS, power, primes, segment


def mul(x, y):
    vals = [a*b for a in x for b in y]
    return out(min(vals), max(vals))


def sub(x, y):
    return add(x, scale(y, -1))


def loglog(x):
    with localcontext() as ctx:
        ctx.prec = 60
        l = Decimal(x).ln()
        return F(l.next_minus().ln().next_minus()), F(l.next_plus().ln().next_plus())


def sqrt_integer(x):
    q = 10**35
    s = isqrt(x*q*q)
    return F(s, q), F(s+1, q)


def band(x, numerator=1, denominator=2):
    lo = power(x, numerator, denominator)
    # Exact (x^(numerator/denominator), (21/20)x^(...)] endpoints.
    rhs = x**numerator * 21**denominator
    hi = (21*lo)//20
    while (20*(hi+1))**denominator <= rhs:
        hi += 1
    assert (20*hi)**denominator <= rhs < (20*(hi+1))**denominator
    return lo, hi


def mean(coeffs, u):
    nonzero = [(n,a) for n,a in coeffs.items() if a]
    diagonal = sum(a*a for n,a in nonzero)
    relative = (F(diagonal),)*2
    for (m, a), (n, b) in combinations(sorted(nonzero), 2):
        theta = mul(u, sub(log_int(n), log_int(m)))
        one, _ = positive_sincos(theta)
        two, _ = positive_sincos(scale(theta, 2))
        relative = add(relative, scale(div_pos(sub(two, one), theta), 2*a*b))
    bounds = scale(relative, F(1, diagonal))
    assert bounds[1]-bounds[0] < F(1,10**12)
    return bounds


def source_rough(x, interval):
    # Exact prime/divisor cutoff decisions for the long branch of (4.2).
    lo, hi = interval
    ll, lx = loglog(x), log_int(x)
    def cut(n, exponent):
        low, high = lx[0]/ll[1]**exponent, lx[1]/ll[0]**exponent
        l, h = log_int(n)
        assert h < low or l >= high
        return h < low
    costs = {}
    for n, fac in enumerate(segment(lo, hi-lo), lo+1):
        ds = {1:1}
        for q in set(fac):
            if cut(q, 5):
                ds.update({q*d:-s for d,s in ds.items()})
        costs[n] = sum(s for d,s in ds.items() if cut(d, 3))
    return costs


def survival_gate():
    partials = [350,2260,2390,117,233,697,1563,811,1579]
    assert [partials[3]+partials[4], partials[5]+partials[6], partials[7]+partials[8]] == partials[:3]
    assert sum(partials) == 10000 and len(set(partials)) == len(partials)
    subs = [F(sum(s),10000) for k in range(1,10) for s in combinations(partials,k)]
    gap = min(abs(v-F(1,n)) for v in subs for n in range(4,100))
    assert gap == F(19,430000) and min(subs)-F(1,100) > gap
    groups = [F(a,10000) for a in partials[:3]]*2
    small = {sum(t) for k in range(1,7) for t in combinations(groups,k) if sum(t)<=F(1,4)}
    assert small == {F(35,1000),F(70,1000),F(226,1000),F(239,1000)}
    print('Source exponent gate:',len(subs),'divisor subsets,',len(set(subs)),'distinct, exact gap',gap)
    assert F(21,20)**6 < 2


def small_square_gate():
    tally = Counter()
    for x in (*RECORDS, 10**8):
        u = mul(sqrt_integer(x), mul(loglog(x),loglog(x)))
        lo,hi = band(x)
        primes_here = [q for q in primes(hi) if q>lo]
        zeta = source_rough(x,(lo,hi))
        # xi_0(q)=1 for primes q>=z1; finite x need not yet satisfy this.
        tally['prime entries with xi_0=1'] += sum(zeta[q]==1 for q in primes_here)
        prim = {q:1 for q in primes_here}
        for kind, coeffs in [('large prime',prim), ('long xi_0', zeta)]:
            n = max(coeffs, default=0)
            positive = {k:a for k,a in coeffs.items() if a}
            diag = sum(a*a for a in positive.values())
            tally['tested supports'] += 1
            if not diag:
                tally['empty supports'] += 1
                continue
            sharp = u[0] >= 4*PI[1]*n
            tally['sharp half certified'] += sharp
            if len(positive)>20:
                tally['size filter'] += 1
                print('support',x, kind,'entries',len(positive),'diagonal',diag,'sharp',sharp)
                continue
            m = mean(positive,u)
            assert m[0] >= F(1,2) or m[1]<F(1,2)
            tally['integrals'] += 1
            tally['direct half failures'] += m[1]<F(1,2)
            if sharp:
                assert m[0]>=F(1,2)
            if kind=='large prime' and len(positive)>=4:
                q = len(positive)
                double_phase = mean({n*n:1 for n in positive},u)
                # Ordered box F=(P^2+P(2s))/2. Reverse triangle plus
                # Cauchy certifies int |F|/U >= q/8.
                assert m[0] >= F(1,4) and q*(m[0]-F(1,4))**2 >= double_phase[1]
                tally['ordered box q/8 certificates'] += 1
            print('support',x,kind,'entries',len(positive),'diagonal',diag,
                  'sharp',sharp,'normalized integral',round(float(m[0]),8))
    print('Mean gates',dict(tally))


def sharp_holdouts():
    for y in (10**9,10**12):
        x = y*y
        entries = [n for n,factors in enumerate(segment(y,500), y+1) if factors == [n]][:4]
        assert len(entries)==4 and entries[-1] <= 21*y//20
        u = scale(mul(loglog(x),loglog(x)),y)
        assert 4*PI[1]*(21*y//20) < u[0]
        ratio = mean({q:1 for q in entries},u)
        assert ratio[0] >= F(1,2)
        print('sharp holdout',x,entries,'sampled normalized integral',float(ratio[0]))


def cubes():
    for p in (7,23,113,251,503,1009):
        factor = [q for q in primes(21*p//20) if q>p]
        d = Counter(a*b*c for a,b,c in product(factor,repeat=3))
        q = len(factor)
        # Ordered triples of distinct primes have coefficient 6, one
        # repeated pair has coefficient 3, pure cubes coefficient 1.
        diag = 6*q*(q-1)*(q-2)+9*q*(q-1)+q
        assert sum(v*v for v in d.values()) == diag
        assert all(p**6 < n*n <= 2*p**6 for n in d)
        print('unrestricted cube',p,q,len(d),diag)


def ordered_triples():
    counts = Counter()
    for x in (*RECORDS,10**8,1009**3):
        lo,hi = band(x,1,3)
        ps = [q for q in primes(hi) if q>lo]
        counts['widths'] += 1
        affine = Counter(a*b*c for a,b,c in product(ps,repeat=3))
        affine.subtract(q**3 for q in ps)
        phys = Counter(a*b*c for a,b,c in product(ps,repeat=3) if b<a and b<=c)
        assert all(affine[key]==3*phys[key] for key in affine)
        assert all(x<n<=2*x for n in phys)
        counts['physical terms'] += sum(phys.values())
        counts['empty ordered support'] += not phys
        q=len(ps)
        if q<3:
            continue
        u = mul(sqrt_integer(x),mul(loglog(x),loglog(x)))
        primary = mean({n:1 for n in ps},u)
        cubic = mean({n**3:1 for n in ps},u)
        assert primary[0]>=F(3,4) and cubic[1]<=F(q*q,9)
        # (3/4)^(3/2) - 1/3 >= 1/4, exactly.
        assert F(3,4)**3 >= (F(1,3)+F(1,4))**2
        counts['Q^(3/2)/12 integral certificates'] += 1
    print('ordered triple gate',dict(counts))


def paired_kernel():
    # Fixed-width probes; lower bound for exp(-lambda*t) is 1-lambda*t.
    cases = 0
    smallest = F(1)
    for j in (7,10,16):
        den = 2**j
        first, second = (sub(log_int(den+a),log_int(den)) for a in (1,32))
        for i in range(32,65):
            v = F(i,32)
            s0,c0 = positive_sincos(scale(first,den*v))
            s1,c1 = positive_sincos(scale(second,den*v))
            real = sub(s0,scale(s1,F(1,32)))
            imag = sub(sub((F(1),F(1)),c0),scale(sub((F(1),F(1)),c1),F(1,32)))
            normalized_squared = scale(add(sq(real),sq(imag)),1/v**2)
            lower = normalized_squared[0]*(1-v/16)**2
            assert lower >= F(1,16)
            smallest = min(smallest,lower)
            cases += 1
    print('paired kernel',cases,'minimum lower bound on normalized square',float(smallest))


def phase_gate():
    # Exact Rademacher second and fourth moments for Gaussian-unit phasors.
    checks = 0
    for r in range(1,9):
        for offset in range(4):
            dirs = [(1,0),(0,1),(-1,0),(0,-1)]
            phasors = [dirs[(j*j+offset*j)%4] for j in range(r)]
            second = fourth = 0
            for signs in product((-1,1),repeat=r):
                a = sum(s*p[0] for p,s in zip(phasors,signs))
                b = sum(s*p[1] for p,s in zip(phasors,signs))
                size = a*a+b*b
                second += size
                fourth += size*size
            assert second == 2**r*r and fourth <= 2**r*3*r*r
            checks += 1
    print('phase moment checks',checks)

def nonzeta():
    for x in (*RECORDS, 2**80,2**98):
        counts = []
        samples = []
        for e in (35,226,239):
            lo,hi=band(x,e,1000)
            # Sieve only the interval, including at the large holdout.
            flags=bytearray([1])*(hi-lo)
            if lo < 1 <= hi:
                flags[1-lo-1] = 0
            for q in primes(isqrt(hi)):
                start=max(q*q,((lo+q)//q)*q)
                if start<=hi:
                    flags[start-lo-1::q]=bytes((hi-start)//q+1)
            counts.append(sum(flags))
            samples.append([lo+i+1 for i,flag in enumerate(flags) if flag][:2])
        witnessed = counts[0]*counts[1]*counts[2]
        print('non-zeta prime triples',x,counts,witnessed)
        if witnessed:
            # Re of the mixed inner product lower-bounds the modulus integral.
            # Use the actual four raw log factors on sampled prime triples.
            u = mul(sqrt_integer(x),mul(loglog(x),loglog(x)))
            triples = {}
            for a,b,c in product(*samples):
                assert a*b*c not in triples
                triples[a*b*c] = log_int(a),mul(log_int(a),mul(log_int(b),log_int(c)))
            mixed = (F(0),F(0))
            for m,(one,_) in triples.items():
                for n,(_,three) in triples.items():
                    if m==n:
                        kernel = (F(1),F(1))
                    else:
                        theta = mul(u,sub(log_int(max(m,n)),log_int(min(m,n))))
                        s,_ = positive_sincos(theta)
                        s2,_ = positive_sincos(scale(theta,2))
                        kernel = div_pos(sub(s2,s),theta)
                    mixed = add(mixed,mul(kernel,mul(one,three)))
            base = log_int(x)
            constant = len(triples)*F(35**2*226*239,1000**4)
            normalized = div_pos(mixed,scale(mul(mul(base,base),mul(base,base)),constant))
            assert normalized[0] > F(1,2) and normalized[1]-normalized[0]<F(1,10**12)
            print('four logged factors sampled',x,len(triples),'mixed mean ratio',float(normalized[0]))


if __name__=='__main__':
    survival_gate()
    small_square_gate()
    sharp_holdouts()
    cubes()
    ordered_triples()
    paired_kernel()
    phase_gate()
    nonzeta()
