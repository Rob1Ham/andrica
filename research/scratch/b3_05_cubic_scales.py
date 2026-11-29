"""Height-aware cubic and tetrahedral factor certificates, using integer arithmetic."""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from functools import cache, lru_cache
from math import comb, gcd, isqrt

from b1_23_richert_gate import RECORDS, SCALE, primes_to, root_floor
from b1_24_rough_gate import WEIGHT_SCALE, log_floor
from b1_25_transfer_gate import factor_interval, marked_weights

BASE = primes_to(5000)
TARGET = Q(48621,100000)


@cache
def prime(n):
    assert n < BASE[-1]**2
    return n >= 2 and all(n%q for q in BASE if q*q<=n)


def adjacent(n,step):
    k=n+step
    while not prime(k):
        k+=step
    return k


def anchor(m,kind):
    return m**3 if kind=='cube' else comb(m,3)


def closest_anchor(p,h,kind):
    m=1 if kind=='cube' else 3
    while 2*anchor(m+1,kind) <= 2*p+h:
        m+=1
    return min((m,m+1),key=lambda j:abs(2*anchor(j,kind)-2*p-h))


@lru_cache(maxsize=8192)
def divisors(fs):
    ds=[1]
    for q,e in Counter(fs).items():
        orig=ds[:]
        for i in range(1,e+1):
            ds.extend(u*q**i for u in orig)
    return ds


def construction(p,h,m,kind):
    x=anchor(m,kind)
    generated={}
    for j in range(-(m//2),m//2+1):
        if kind=='cube':
            n=x+j**3
            d=m+j
            assert n==d*(m*m-m*j+j*j)
        else:
            n=x+j*(j+1)*(j+2)//6
            s=m+j
            d=s//gcd(6,s)
            assert 6*n==s*(m*m-m*j+j*j-3*m+3*j+2)
        if p<n<=p+h and 1<d<n:
            assert n%d==0 and d in divisors(tuple(factor_interval(n-1,1)[0]))
            generated[n]=d
    return generated


def data(p,h,m,kind,fs):
    lp=log_floor(p)
    generated=construction(p,h,m,kind)
    z=root_floor(p,1,6)
    def liberal(n,ff):
        if len(ff)==1:
            return False
        if ff[0]<=z:
            return True
        den=2 if kind=='cube' else 12
        return any(d!=1 and d!=n and ((den*d>=m and 2*d<=3*m)
                   or (24*d>=m*m and d<=4*m*m)) for d in divisors(tuple(ff)))
    w=marked_weights(p,{ff[0] for ff in fs if len(ff)==2},lp)
    c=Counter()
    bins=defaultdict(lambda:[0,0])
    raw=[0,0]
    for off,ff in enumerate(fs,1):
        n=p+off
        known=liberal(n,ff)
        c['composite escape']+=len(ff)>1 and not known
        if n in generated:
            assert known and len(ff)>1
        if len(ff)==1:
            c['primes']+=1
            continue
        if len(ff)!=2 or ff[0] not in w:
            continue
        q=ff[0]
        c['marked']+=1
        c['marked escape']+=not known
        b=bins[q.bit_length()-1]
        for i in (0,1):
            b[i]+=w[q][i]
            raw[i]+=w[q][i]*(not known)
    c['identity sites']=len(generated)
    c['identity hit windows']=bool(generated)
    c['composite escape windows']=c['composite escape']>0
    c['marked escape windows']=c['marked escape']>0
    c['actual empty']=not c['primes']
    c['anchor inside']=p<anchor(m,kind)<=p+h
    c['windows']=1
    c['bin entries']=len(bins)
    for l,u in bins.values():
        # Empirical comparison with the limiting dyadic coefficient (no remainder).
        upper=Q(u*(lp+1),WEIGHT_SCALE*SCALE*h)
        lower=Q(l*lp,WEIGHT_SCALE*SCALE*h)
        assert lower>Q(128*(log_floor(2)+1),SCALE) or upper<=Q(128*log_floor(2),SCALE)
        c['bin cap fails']+=lower>Q(128*(log_floor(2)+1),SCALE)
    c['has marked bin']=bool(bins)
    rate=[Q(raw[i],WEIGHT_SCALE*h)+Q(c['primes']*(lp+i),SCALE*h) for i in (0,1)]
    assert rate[1]-rate[0]<Q(1,10**17)
    assert rate[0]>TARGET or rate[1]<=TARGET
    c['escape lower fails']=rate[1]<=TARGET
    return c


def report(label,starts,kind):
    full,interior=Counter(),Counter()
    for p,m in starts:
        h=isqrt(4*p)+1
        gap=adjacent(p,1)-p-1
        assert 0<gap<=h
        fs=factor_interval(p,h)
        full.update(data(p,h,m,kind,fs))
        interior.update(data(p,gap,m,kind,fs[:gap]))
    for tag,c in [('full',full),('interior',interior)]:
        print(label,kind,tag,dict(sorted(c.items())),flush=True)


def constants():
    w=lambda t:(t-Q(8307,54800))/(Q(117,274)-Q(8307,54800))
    assert 288*w(Q(1,4))<128
    assert TARGET/128==Q('0.003798515625')
    assert TARGET*SCALE/(128*(log_floor(2)+1))>Q('.00548009')
    # Negative control at genuine prime starts: singleton intervals on every
    # marked smaller prime have zero total log-length, yet capture all marked weight.
    p=31397
    h=1+isqrt(4*p)
    fs=factor_interval(p,h)
    counts=Counter(ff[0] for ff in fs if len(ff)==2)
    wts=marked_weights(p,counts,log_floor(p))
    total=sum(counts[q]*u[0] for q,u in wts.items())
    assert Q(total,h*WEIGHT_SCALE)>Q('.48')
    print('singleton control',p,'intervals',len(wts),'normalized marked mass lower',
          float(Q(total,h*WEIGHT_SCALE)))


def crop_gate():
    cases=empty=singleton=failed=0
    worst=(Q(0),None)
    for p in RECORDS:
        h=1+isqrt(4*p)
        y=p+h
        fs=factor_interval(p,h)
        tests=set()
        for a,b in ((1,6),(1,4),(1,3),(1,2)):
            t=max(2,root_floor(p,a,b))
            tests.update([(Q(2*t-1,2),Q(t)),(Q(t),Q(t)),(Q(t),Q(t+1)),
                          (Q(t),Q(3*t,2)),(Q(t),Q(2*t))])
        for lower,upper in sorted(tests):
            assert 0<lower<=upper<=2*lower
            hits=[(q,(p+i)//q) for i,ff in enumerate(fs,1) for q in divisors(tuple(ff))
                  if lower<q<=upper]
            for e in (1,2,3,5):
                for f in (1,2,3,5):
                    count=sum(q%e==r%f==0 for q,r in hits)
                    switched=sum(y//(e*f*i)-p//(e*f*i)
                                 for i in range(lower//e+1,upper//e+1))
                    assert switched==count
                    # A directed interval for log(upper/lower), including exact equality.
                    v=upper/lower
                    lo=hi=Q(0)
                    if v!=1:
                        a=log_floor(v.numerator)
                        b=log_floor(v.denominator)
                        lo,hi=Q((a-b-1)*h,SCALE*e*f),Q((a-b+1)*h,SCALE*e*f)
                    errlo=max(Q(0),count-hi,lo-count)
                    errhi=max(count-lo,hi-count)
                    root=0
                    while root**3*e*f<p:
                        root+=1
                    # The source has an implied constant. This is a diagnostic with constant one.
                    envelope=root+1+h/(f*lower)+h*lower/(e*p)
                    assert errhi<=envelope or errlo>envelope
                    failed+=errlo>envelope
                    cases+=1
                    empty+=lower==upper
                    singleton+=lower!=upper and upper//1-lower//1==1
                    if errhi/envelope>worst[0]:
                        worst=(errhi/envelope,(p,lower,upper,e,f))
    print('cropped pair counts',cases,'zero-length open slices',empty,
          'one integer q slices',singleton,'unit-envelope failures',failed,
          'max upper ratio',float(worst[0]),'parameters',worst[1],flush=True)


if __name__=='__main__':
    constants()
    crop_gate()
    for kind in ('cube','tetrahedral'):
        report('record',[(p,closest_anchor(p,isqrt(4*p)+1,kind)) for p in RECORDS],kind)
        anchored=[(adjacent(anchor(m,kind),-1),m) for m in range(8,241)]
        assert len({p for p,m in anchored})==len(anchored)
        report('preceding-prime',anchored,kind)
