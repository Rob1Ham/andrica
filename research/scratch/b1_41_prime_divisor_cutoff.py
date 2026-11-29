"""Exact prime-divisor allocation for mixed pairs in the middle half of the lag range.

Run with Python 3 from the repository root. All fractions in the final real
comparisons have directed rational endpoints. Printed decimals summarize them.
"""
from collections import Counter, defaultdict
from bisect import bisect_left,bisect_right
from fractions import Fraction as F
from itertools import accumulate
from math import isqrt

from b1_23_richert_gate import RECORDS, SCALE, primes_to
from b1_24_rough_gate import log_floor
from b1_25_transfer_gate import factor_interval, marked_weights
from b1_31_visible_cofactor_rows import power

THETAS=(55,57,59)
LARGE=(10_000_019,1_300_000_003,9_000_000_001)
GRID=10**32
ZERO=(F(0),F(0))


def add(a,b):
    return a[0]+b[0],a[1]+b[1]


def sub(a,b):
    return a[0]-b[1],a[1]-b[0]


def mul(a,b):
    v=[u*w for u in a for w in b]
    return min(v),max(v)


def times(a,x):
    return mul(a,(x,x))


def rough_sum_divisor(powers, cutoff):
    """Enclose sum log(q)/d for a list of (d=q^k,q), truncated at cutoff."""
    lo=hi=0
    for d,q in powers:
        if d>cutoff:
            break
        v=log_floor(q)
        lo+=v*GRID//d
        hi+=-(-((v+1)*GRID)//d)
    return F(lo,SCALE*GRID),F(hi,SCALE*GRID)


def harmonic(j):
    return (F(sum(GRID//k for k in range(1,j+1)),GRID),
            F(sum(-(-GRID//k) for k in range(1,j+1)),GRID))


def sum_log(table):
    """table[q] bounds a nonnegative integer-scaled coefficient of log q."""
    low=high=0
    for q,(a,b) in table.items():
        lq=log_floor(q)
        low+=a*lq
        high+=b*(lq+1)
    return low,high


def add_mass(table,key,lo,hi):
    v=table[key]
    v[0]+=lo
    v[1]+=hi


def none_or_clip(left,right,h):
    a,b=max(left,1),min(right,h)
    return [(a,b)] if a<=b else []


def arcs(i,h):
    d0,d1=h//4+1,(3*h-1)//4
    return none_or_clip(i-d1,i-d0,h)+none_or_clip(i+d0,i+d1,h)


def setup(p,fs):
    h=len(fs)
    width=(3*h-1)//4-h//4
    lp=log_floor(p)
    w=marked_weights(p,{f[0] for f in fs if len(f)==2},lp)
    marked=[(i,w[f[0]]) for i,f in enumerate(fs,1) if len(f)==2 and f[0] in w]
    rawW=tuple(sum(v[s] for _,v in marked) for s in (0,1))
    if not rawW[0]:
        assert not rawW[1] and not marked
        return None
    places=[]
    weight_at=[[0]*(h+2) for _ in range(2)]
    diff=[[0]*(h+2) for _ in range(2)]
    for pos,v in marked:
        aa=arcs(pos,h)
        assert sum(b-a+1 for a,b in aa)==width
        places.append((aa,v))
        for side in (0,1):
            weight_at[side][pos]=v[side]
            for a,b in aa:
                diff[side][a]+=v[side]
                diff[side][b+1]-=v[side]
    prefix=[list(accumulate(v)) for v in weight_at]
    degree=[list(accumulate(v)) for v in diff]
    for i in range(1,h+1):
        aa=arcs(i,h)
        for s in (0,1):
            assert degree[s][i]==sum(prefix[s][b]-prefix[s][a-1] for a,b in aa)
    assert all(sum(degree[s])==width*rawW[s] for s in (0,1))
    # Compile the unique (n, q^k) contributions, with independent base
    # multiplicities before grouping by prime power. A terminal n=q^k can
    # also have proper divisors q^j, each of which contributes one log(q).
    divisors={}
    base=defaultdict(lambda:[0,0])
    primelist=set()
    prime_mass=[0,0]
    height_error=[0,0]
    total_log=[0,0]
    p2,p3,p4,p5=p**2,p**3,p**4,p**5
    for i,factors in enumerate(fs,1):
        m=p+i
        if p>=10**7:
            # Alternating fourth/fifth order bounds on log(1+i/p).
            n4=12*i*p3-6*i**2*p2+4*i**3*p-3*i**4
            dl=SCALE*n4//(12*p4)
            du=-(-SCALE*(5*p*n4+12*i**5)//(60*p5))
            loglo,loghi=lp+dl,lp+1+du
        else:
            loglo=log_floor(m)
            loghi=loglo+1
            dl,du=loglo-lp-1,loghi-lp
        lo,hi=degree[0][i],degree[1][i]
        total_log[0]+=lo*loglo
        total_log[1]+=hi*loghi
        if len(factors)==1:
            prime_mass[0]+=lo
            prime_mass[1]+=hi
        else:
            height_error[0]+=lo*dl
            height_error[1]+=hi*du
        prod=1
        for q,e in Counter(factors).items():
            primelist.add(q)
            add_mass(base,q,e*lo,e*hi)
            d=1
            for k in range(1,e+1):
                prod*=q
                d*=q
                values=divisors.setdefault(d,[q,k,0,0,0])
                assert values[0:2]==[q,k]
                values[2]+=lo
                values[3]+=hi
                values[4]+=1
        assert prod==m
    factored=sum_log(base)
    assert max(factored[0],total_log[0])<=min(factored[1],total_log[1])
    prime_positions=[i for i,f in enumerate(fs,1) if len(f)==1]
    by_mark=[0,0]
    for aa,v in places:
        count=sum(bisect_right(prime_positions,b)-bisect_left(prime_positions,a) for a,b in aa)
        by_mark[0]+=count*v[0]
        by_mark[1]+=count*v[1]
    assert by_mark==prime_mass
    return (width,rawW,places,degree,divisors,base,primelist,prime_mass,height_error)


def cutoff_gate(p,fs,setup_data,theta,powers,direct_floors,records):
    h=len(fs)
    z=power(p,theta,100)
    jmax=p//z
    width,rawW,places,degree,divisors,base,prime_factors,prime_mass,height_error=setup_data
    lp=log_floor(p)
    logp=(F(lp,SCALE),F(lp+1,SCALE))
    # Each degree and W carry the identical positive scaling log(p)*WEIGHT_SCALE.
    denom=(rawW[0]*h*SCALE,rawW[1]*h*SCALE)
    def normalized(v):
        return mul(v,(F(1,denom[1]),F(1,denom[0])))
    computed=defaultdict(lambda:defaultdict(lambda:[0,0]))
    counts=Counter()
    missing=[]
    abslo=abshi=0
    for d,q in powers:
        if d>z:
            break
        actual=divisors.get(d,(q,0,0,0,0))
        lo,hi=actual[2:4]
        counts['small divisors']+=1
        counts['small hits']+=actual[4]
        if d in direct_floors:
            assert (lo,hi)==direct_floors[d]
            counts['physical floor checks']+=1
        if d==q:
            signlo=d*lo-width*rawW[1]
            signhi=d*hi-width*rawW[0]
            a=0 if signlo<=0<=signhi else min(abs(signlo),abs(signhi))
            b=max(abs(signlo),abs(signhi))
            lq=log_floor(q)
            abslo+=a*lq//d
            abshi+=-(-b*(lq+1)//d)
            if 2*q>z and not actual[4]:
                missing.append((d,q))
        if actual[4]:
            add_mass(computed['small'],q,lo,hi)
    for d,(q,k,lo,hi,n_hits) in divisors.items():
        if d<=z or k==1:
            continue
        # Even if q itself is large or small, a power d>z is paid once.
        term=int(p<d<=p+h)
        aa,bb=(degree[s][d-p] for s in (0,1)) if term else (0,0)
        add_mass(computed['higher terminal'],q,aa,bb)
        add_mass(computed['higher proper'],q,lo-aa,hi-bb)
        counts['higher terminal']+=term
        counts['higher proper']+=n_hits-term
    # Independent cofactor-first grouping of all primes >z. Every prime
    # encountered here divides j*q in the factored interval. Membership in
    # the complete set of genuine prime divisors is therefore exact.
    for j in range(1,(p+h)//(z+1)+1):
        tag='terminal' if j==1 else 'rows' if j<=jmax else 'fringe'
        for q in range(max(z+1,p//j+1),(p+h)//j+1):
            if q not in prime_factors:
                continue
            i=j*q-p
            add_mass(computed[tag],q,degree[0][i],degree[1][i])
            counts[tag]+=1
    assert sum(v[0] for v in computed['terminal'].values())==prime_mass[0]
    assert sum(v[1] for v in computed['terminal'].values())==prime_mass[1]
    rebuilt=defaultdict(lambda:[0,0])
    for tag in computed.values():
        for q,(a,b) in tag.items():
            add_mass(rebuilt,q,a,b)
    assert all(rebuilt[q]==v for q,v in base.items()) and set(rebuilt)==set(base)
    assert (sum(counts[k] for k in ['small hits','higher terminal','higher proper','terminal','rows','fringe'])
            ==sum(map(len,fs)))
    values={tag:normalized(sum_log(computed[tag])) for tag in
            ['small','terminal','rows','fringe','higher terminal','higher proper']}
    harmonic_j=harmonic(jmax)
    small_ref=rough_sum_divisor(powers,z)
    half=(F(1,2),)*2
    small_error=sub(values['small'],times(small_ref,F(width,h)))
    proper=sub(values['rows'],times(sub(harmonic_j,(F(1),)*2),F(1,2)))
    observed=normalized((prime_mass[0]*lp,prime_mass[1]*(lp+1)))
    prediction=sub(half,proper)
    residual=sub(observed,prediction)
    arch=times(sub(logp,small_ref),F(width,h)-F(1,2))
    normalization=times(sub(sub(logp,small_ref),harmonic_j),F(1,2))
    height=normalized(height_error)
    high=add(values['higher terminal'],values['higher proper'])
    rebuilt_res=add(add(arch,normalization),height)
    for cost in [small_error,high,values['fringe']]:
        rebuilt_res=sub(rebuilt_res,cost)
    assert max(residual[0],rebuilt_res[0])<=min(residual[1],rebuilt_res[1])
    unsigned=normalized((abslo,abshi))
    assert unsigned[0]>=0
    absent=times(rough_sum_divisor(missing,z),F(width,h))
    assert absent[1]<=unsigned[1]+F(1,10**12)
    report=dict(actual=observed,pred=prediction,resid=residual,arcs=arch,norm=normalization,
                height=height,small_error=small_error,higher=high,fringe=values['fringe'],
                unsigned=unsigned,missed_top=absent)
    assert max(v[1]-v[0] for v in [*report.values(),rebuilt_res])<F(1,10**13)
    if records:
        text=' '.join(f'{float(report[k][0]):.6f}' for k in
                      ('actual','pred','resid','small_error','higher','fringe','unsigned','missed_top'))
        print(p,h,theta,z,jmax,text,flush=True)
    return report,counts


def evaluate(p,fs,report_row):
    h=len(fs)
    data=setup(p,fs)
    if data is None:
        return []
    max_z=power(p,max(THETAS),100)
    powers=[]
    for q in primes_to(max_z):
        d=q
        while d<=max_z:
            powers.append((d,q))
            d*=q
    powers.sort()
    # Direct multiples of every small divisor use the pointwise degrees
    # rebuilt from the opposite arc orientation, including zero-hit divisors.
    # Explicit per-mark floor differences provide an additional independent
    # calculation for all record divisors and a deterministic larger sample.
    _,_,places,degree,divisors,*_=data
    direct_floors={}
    step=max(1,len(powers)//29)
    for index,(d,q) in enumerate(powers):
        actual=divisors.get(d,(q,0,0,0,0))
        first=(-p-1)%d+1
        multiples=range(first,h+1,d)
        assert len(multiples)==actual[4]
        assert all(sum(degree[s][i] for i in multiples)==actual[2+s] for s in (0,1))
        if p in RECORDS or index%step==0 or index==len(powers)-1:
            total=[0,0]
            for aa,v in places:
                hits=sum((p+b)//d-(p+a-1)//d for a,b in aa)
                for s in (0,1):
                    total[s]+=v[s]*hits
            direct_floors[d]=tuple(total)
    return [cutoff_gate(p,fs,data,theta,powers,direct_floors,report_row) for theta in THETAS]


def main():
    groups=defaultdict(list)
    empty=Counter()
    for p in (3,*RECORDS,*LARGE):
        assert all(p%q for q in primes_to(isqrt(p)))
        h=isqrt(4*p)+1
        fs=factor_interval(p,h)
        gap=next(i for i,f in enumerate(fs) if len(f)==1)
        for size,part in [('full',fs),('interior',fs[:gap])]:
            if not part:
                empty[size]+=3
                continue
            out=evaluate(p,part,size=='full' or p in LARGE)
            if not out:
                empty[size]+=3
            for theta, (row,counts) in zip(THETAS,out):
                groups[size,theta].append((p,row,counts))
    print('W=0 exclusions by parameter',dict(empty))
    for key,cases in groups.items():
        counts=Counter()
        for _,_,c in cases:
            counts.update(c)
        print('summary',key,'cases',len(cases),dict(counts))
        for threshold in (F(1,100),F(1,20),F(1,10)):
            passes=0
            for _,row,_ in cases:
                lo,hi=row['resid']
                if max(abs(lo),abs(hi))<=threshold:
                    passes+=1
                else:
                    assert lo>threshold or hi< -threshold
            print('absolute residual at most',key,threshold,passes)
        for tag in ('actual','pred','resid','arcs','norm','height','small_error','higher','fringe','unsigned','missed_top'):
            first,p1=min((row[tag][0],p) for p,row,_ in cases)
            last,p2=max((row[tag][1],p) for p,row,_ in cases)
            print('range',key,tag,float(first),p1,float(last),p2)
    print('All equalities and enclosure intersections passed; width below 1e-13.')


if __name__=='__main__':
    main()
