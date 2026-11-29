"""Exact finite checks for real quadratic element and ideal norm certificates."""

from collections import Counter
from decimal import Decimal, localcontext
from fractions import Fraction as F
from functools import lru_cache
from math import gcd, isqrt, prod


RECORDS = (7,23,113,1327,31397,370261,492113,1357201,2010733)
BASE = (2,5,13,17)
UNITS = [a for a in range(120) if gcd(a,120)==1]


def primes_to(end):
    flag = bytearray([1])*(end+1)
    flag[:2] = bytes(2)
    for d in range(2,isqrt(end)+1):
        if flag[d]:
            flag[d*d::d] = bytes((end-d*d)//d+1)
    return [n for n in range(2,end+1) if flag[n]]


def factors_after(p,h):
    remaining = list(range(p+1,p+h+1))
    factors = [[] for _ in remaining]
    for q in primes_to(isqrt(p+h)):
        for j in range((-p-1)%q,h,q):
            while remaining[j]%q == 0:
                remaining[j] //= q
                factors[j].append(q)
    for j,n in enumerate(remaining):
        if n>1:
            factors[j].append(n)
        assert prod(factors[j]) == p+j+1
    return factors


@lru_cache(None)
def logs(n):
    if n == 1:
        return F(0), F(0)
    with localcontext() as ctx:
        ctx.prec = 60
        val = Decimal(n).ln()
        return F(val.next_minus()), F(val.next_plus())


def root(p,v):
    n = int(p**float(v))
    a,b = logs(p)
    # Irrational positive powers of prime p cannot be integers for these exponents.
    assert logs(n)[1] < v*a and v*b < logs(n+1)[0]
    return n


@lru_cache(None)
def real_signs(n):
    assert gcd(n,40)==1
    e8 = n%8 not in (1,7)
    e5 = n%5 not in (1,4)
    return (e5<<3) | (e8<<4) | ((e5^e8)<<5)


@lru_cache(None)
def signatures(n):
    assert gcd(n,120)==1
    e3 = n%3!=1
    e4 = n%4!=1
    e8 = n%8 not in (1,7)
    return int(e3) | (e4<<1) | ((e4^e8)<<2) | real_signs(n)


@lru_cache(None)
def rank4type(n):
    assert gcd(n,8840)==1
    return ((n%8 not in (1,7))
            + sum((pow(n%q,(q-1)//2,q)!=1)<<j for j,q in enumerate(BASE[1:],1)))


def field_ideals(counts, is_inert):
    if any(is_inert(q) and e%2 for q,e in counts.items()):
        return 0
    return prod(e+1 for q,e in counts.items() if not is_inert(q))


def real_orbits(n,ideal_counts):
    counts = list(ideal_counts)
    if n%5 not in (1,4):
        counts[2] = 0
    return tuple((w+(isqrt(n)**2==n))//2 if w else 0 for w in counts)


def coordinates(n,d):
    # d=5 returns (x,y) representing (x+y sqrt(5))/2; d=2,10 use x+y sqrt(d).
    if d==5:
        return [(x,y) for y in range(isqrt(n//5)+1)
                if (x:=isqrt(4*n+5*y*y))**2==4*n+5*y*y and (x-y)%2==0]
    bound = (1 if d==2 else 9)*n//d
    return [(x,y) for y in range(isqrt(bound)+1)
            if (x:=isqrt(n+d*y*y))**2==n+d*y*y]


def divisor_band(fs,lo,hi):
    vals = [1]
    for q in fs:
        vals += [d*q for d in vals if d*q<=hi]
    return any(lo<d<=hi for d in vals)


def verify():
    assert len(UNITS)==32
    for mask,count in ((56,384),(63,144)):
        assert sum((signatures(u)|signatures(v))&mask==mask
                   for u in UNITS for v in UNITS)==count
    assert all(signatures(u)&56!=56 for u in UNITS)
    assert sum(rank4type(u)==15 for u in range(8840) if gcd(u,8840)==1)*16 == 3072
    for n,fs in enumerate(factors_after(0,15000),1):
        if gcd(n,120)>1:
            continue
        counts=Counter(fs)
        ideals=[field_ideals(counts,lambda q: signatures(q)&(1<<j)) for j in (3,4,5)]
        assert real_orbits(n,ideals)==tuple(len(coordinates(n,d)) for d in (5,2,10))
    assert coordinates(119,2)==[(11,1),(13,5)]
    assert signatures(11)|signatures(13)==63 and 143==11*13
    assert rank4type(437)==15
    assert 2*15**2-13==437==2*41**2-13*15**2
    representatives=[2*x*pow(y,-1,437)%437 for x,y in ((15,1),(41,15))]
    assert representatives==[30,122] and gcd(92,437)==23 and gcd(152,437)==19
    roots=[r for r in range(437) if (r*r-104)%437==0]
    assert roots==[60,193,244,377] and gcd(437,193-60)==19
    assert all(len(f)>1 for f in factors_after(433,5))
    assert all(len(f)==1 for f in (factors_after(432,1)[0],factors_after(438,1)[0]))
    f= (19,23,29)
    assert prod(f)==12673 and [rank4type(q)&7 for q in f]==[5,2,1]
    assert all(any((rank4type(q)&k).bit_count()%2 for q in f) for k in range(1,8))
    assert not any((rank4type(q)&15).bit_count()%2 for q in f)
    assert factors_after(12670,1)[0]==[12671]
    assert next(j for j,fs in enumerate(factors_after(12671,18),1) if len(fs)==1)==18
    # The unit 3+2√2 yields a second representation of prime 7 in the same orbit.
    assert 7==3**2-2*1**2==13**2-2*9**2 and coordinates(7,2)==[(3,1)]
    assert 1147==31*37 and signatures(1147)&56==24
    assert not any(signatures(q)&32 for q in (31,37)) and not coordinates(1147,10)
    # Dense independent modular-root test with no factorizations used in its criterion.
    ds=[prod(q for j,q in enumerate(BASE) if k>>j&1) for k in range(1,16)]
    perfect_powers={q**e for e in range(2,11) for q in range(2,32) if q**e<=1000}
    raw=Counter()
    for n,fs in enumerate(factors_after(0,1000),1):
        if n==1 or gcd(n,8840)!=1 or len(set(fs))>3:
            continue
        hit=any(sum((x*x-d)%n==0 for x in range(n))>2 for d in ds)
        assert (hit or n in perfect_powers)==(len(fs)>1)
        raw['power']+=n in perfect_powers
        raw['roots']+=hit
        raw['tested']+=1
    print('dense direct modulus tests',raw)


CONFIGS=((F(16,100),F(165,1000),F(17,100),F(328,1000),6),
         (F(1,5),F(201,1000),F(21,100),F(41,100),3))


def log_lower(x):
    assert 0<x<1
    return sum((-1)**(j-1)*x**j/j for j in range(1,21))


def check_coefficients():
    for (v,a,b,D,m),c in zip(CONFIGS,(F(208,10**6),F(488,10**6))):
        common=2/D*log_lower(D/v-2)*log_lower(b/a-1)/m
        assert F(144,1024)*common > c
        if v==F(1,5):
            assert F(384,1024)*common > F(13,10000)
            assert F(144,1024)*common-F(128,10**6) > F(360,10**6)


def audit(p):
    h = isqrt(4*p)+1
    sequence = factors_after(p,h)
    gap = next(j for j,f in enumerate(sequence,1) if len(f)==1)
    z30 = root(p,F(3,10))
    bal = root(p,F(249,500))
    thin = root(p,F(499999,10**6))
    upper = isqrt(p+h)
    limits = [(root(p,v),root(p,a),root(p,b)) for v,a,b,_,_ in CONFIGS]
    totals = [Counter(),Counter()]
    for j,fs in enumerate(sequence,1):
        n=p+j
        if gcd(n,40)!=1:
            continue
        counts = Counter(fs)
        marks = {}
        if fs[0]>z30 and not divisor_band(fs,bal,upper):
            ideals=[field_ideals(counts,lambda q: real_signs(q)&(1<<k)) for k in (3,4,5)]
            collision=max(real_orbits(n,ideals))>=2
            old=n%24==23 and len(fs)>1
            marks['old']=old
            marks['gained']=old and collision
            marks['genus3']=real_signs(n)&24==24
            if gcd(n,8840)==1:
                all_split = sum(all((rank4type(q)&k).bit_count()%2==0 for q in counts)
                                for k in range(1,16))
                marks['rough_comp']=len(fs)>1
                if len(fs)>1:
                    assert all_split>0 and (prod(e+1 for e in counts.values())+(isqrt(n)**2==n))//2>=2
                marks['genus15']=rank4type(n)==15
                marks['genus15comp']=marks['genus15'] and len(fs)>1
        for i,(z,a,b) in enumerate(limits):
            if fs[0]<=z or n%3==0:
                continue
            both = real = False
            for q,e in counts.items():
                if a<q<=b and e==1:
                    mask=signatures(q)|signatures(n//q)
                    both |= mask==63
                    real |= mask&56==56
            if both:
                assert all(field_ideals(counts,lambda q: signatures(q)&(1<<k))==0 for k in range(6))
            marks[f'both{i}']=both
            if i==1:
                marks['real']=real
                marks['thin']=both and not divisor_band(fs,thin,upper)
        for total,length in zip(totals,(h,gap-1)):
            if j<=length:
                total.update(marks)
    tests=[]
    for t,length in zip(totals,(h,gap-1)):
        decisions=[]
        for key,c in (('genus3',F(12,100000)/4),('genus15',F(12,100000)/16),
                      ('both0',F(208,10**6)),('real',F(13,10000)),
                      ('both1',F(488,10**6)),('thin',F(360,10**6))):
            lo,hi=logs(p)
            assert not (lo*t[key]<=length*c<=hi*t[key])
            decisions.append(lo*t[key]>length*c)
        tests.append(decisions)
    return h,gap,totals,tests


if __name__=="__main__":
    verify()
    check_coefficients()
    trial=primes_to(100000)
    def prime(n):
        return n>1 and all(n==q or n%q for q in trial if q*q<=n)
    hold=[]
    for start in (10**4,10**5,10**6,10**7,10**8,10**9,9*10**9):
        p=start
        for _ in range(4):
            while not prime(p):
                p+=1
            hold.append(p)
            p+=1
    keys=('old','gained','rough_comp','genus3','genus15','genus15comp','both0','real','both1','thin')
    print('counts in order',keys)
    for name,starts in (('records',RECORDS),('holdouts',hold)):
        failures=[[0]*6 for _ in range(2)]
        sums=[Counter(),Counter()]
        for p in starts:
            assert prime(p)
            h,gap,totals,tests=audit(p)
            if name=='records' or p==hold[-1]:
                print(p,h,gap,[[int(t[k]) for k in keys] for t in totals])
            for i in range(2):
                sums[i].update(totals[i])
                for k,ok in enumerate(tests[i]):
                    failures[i][k]+=not ok
        print(name,len(starts),[[t[k] for k in keys] for t in sums],'failures',failures)
