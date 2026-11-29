"""B1_48. Actual signed proper cofactor residual at three connected cutoffs.

Run python3 -B research/scratch/b1_48_connected_cutoff.py. A shorter control
uses the gap interior's own h and B1_41 semicircles. Z is never clamped to p.
All arithmetic decisions use integer/rational enclosures.
"""
from collections import Counter, defaultdict
from fractions import Fraction as F
from functools import lru_cache
from itertools import accumulate
from math import exp, isqrt

from b1_23_richert_gate import RECORDS, SCALE, primes_to
from b1_24_rough_gate import log_floor
from b1_25_transfer_gate import factor_interval, marked_weights
from b1_41_prime_divisor_cutoff import arcs

LARGE=(10_000_019,1_300_000_003,9_000_000_001)
GRID=10**28
NAMES=('zero','loglog','power49')


@lru_cache(None)
def exp_bounds(k):
    assert 0<=k<=25
    term=total=F(1)
    for i in range(1,131):
        term*=F(k,i)
        total+=term
    return total,total+2*term*k/131


def cutoffs(p):
    lp=log_floor(p)
    s=F(lp,SCALE)
    t=F(lp+1,SCALE)
    ll=0
    while exp_bounds(ll+1)[1]<=s:
        ll+=1
    assert exp_bounds(ll)[1]<=s and t<exp_bounds(ll+1)[0]
    k=int(float(s)**.49)
    assert k**100<=s**49<=t**49<(k+1)**100
    out=[]
    for name,K in zip(NAMES,(0,ll,k)):
        elo,ehi=exp_bounds(5*K)
        Z=int(p**.6*exp(K))
        assert Z**5<=p**3*elo<=p**3*ehi<(Z+1)**5
        out.append((name,K,Z,p//Z))
    return out


def sieve_row(left,right,base):
    """Inclusive endpoints. A segmented sieve independent of window factorization."""
    if left>right:
        return []
    flags=bytearray([1])*(right-left+1)
    for q in base:
        if q*q>right:
            break
        start=max(q*q,(-(-left//q))*q)
        if start<=right:
            flags[start-left::q]=bytes((right-start)//q+1)
    return [left+i for i,ok in enumerate(flags) if ok and left+i>1]


def true_rows(p,factors,jmax):
    h=len(factors)
    groups=[[] for _ in range(max(1,jmax)+1)]
    for i,fs in enumerate(factors,1):
        n=p+i
        for q in set(fs):
            j=n//q
            if j<=max(1,jmax):
                groups[j].append((i,q))
    base=primes_to(isqrt(p+h))
    for j in range(1,len(groups)):
        independent=[(j*q-p,q) for q in sieve_row(p//j+1,(p+h)//j,base)]
        assert groups[j]==independent
    return groups


def geometry(p,factors):
    h=len(factors)
    small={fs[0] for fs in factors if len(fs)==2}
    weights=marked_weights(p,small,log_floor(p))
    marks=[(i,weights[fs[0]]) for i,fs in enumerate(factors,1) if len(fs)==2 and fs[0] in weights]
    W=tuple(sum(v[s] for i,v in marks) for s in (0,1))
    near,far=h//4+1,(3*h-1)//4
    extent=far-near+1
    deg=[]
    for s in (0,1):
        changes=[0]*(h+2)
        at=[0]*(h+1)
        for i,v in marks:
            at[i]=v[s]
            for a,b in arcs(i,h):
                changes[a]+=v[s]
                changes[b+1]-=v[s]
        prefix=list(accumulate(at))
        values=list(accumulate(changes))
        for i in range(1,h+1):
            indirect=0
            for a,b in ((max(1,i-far),min(h,i-near)),(max(1,i+near),min(h,i+far))):
                if a<=b:
                    indirect+=prefix[b]-prefix[a-1]
            assert indirect==values[i]
        assert sum(values)==extent*W[s]
        deg.append(values)
    return W,deg,extent


def passed(iv):
    if iv[0]>=-F(1,20) and iv[1]<=F(1,20):
        return True
    assert iv[0]>F(1,20) or iv[1]<-F(1,20)
    return False


def check(p,fs,groups,params):
    h=len(fs)
    W,deg,extent=geometry(p,fs)
    if not W[0]:
        assert W[1]==0
        return None
    den_lo,den_hi=h*W[0]*SCALE,h*W[1]*SCALE
    # M uses genuine terminal prime incidences without log q. N=h/log p.
    terminal=[i for i,q in groups[1] if i<=h]
    lp=log_floor(p)
    mixed=(F(sum(deg[0][i] for i in terminal)*lp,den_hi),
           F(sum(deg[1][i] for i in terminal)*(lp+1),den_lo))
    top=max(t[3] for t in params)
    prefixes=[[0]*(max(1,top)+1) for _ in range(5)]
    for j in range(2,top+1):
        sums=[0,0,0,GRID//j,(GRID+j-1)//j]
        for i,q in groups[j]:
            if i>h:
                break
            lq=log_floor(q)
            sums[0]+=deg[0][i]*lq
            sums[1]+=deg[1][i]*(lq+1)
            sums[2]+=1
        for seq,value in zip(prefixes,sums):
            seq[j]=seq[j-1]+value
    outputs=[]
    for name,K,Z,J in params:
        # No improper j=1 is charged even for J=0 or J=1.
        row=[v[J] for v in prefixes]
        weight=(F(row[0],den_hi),F(row[1],den_lo))
        harmonic=(F(row[3],GRID),F(row[4],GRID))
        D=(weight[0]-harmonic[1]/2,weight[1]-harmonic[0]/2)
        R=(mixed[0]+D[0]-F(1,2),mixed[1]+D[1]-F(1,2))
        arc=(weight[0]-harmonic[1]*extent/h,weight[1]-harmonic[0]*extent/h)
        assert max(hi-lo for lo,hi in (D,R,arc,mixed))<F(1,10**13)
        # Site-first aggregation at the cutoff itself. Check all selected labels
        # are >Z and the exact integer pair of directed weighted log sums matches.
        alt_lo=alt_hi=hits=0
        for i,fac in enumerate(fs,1):
            n=p+i
            for q in set(fac):
                if 2<=n//q<=J:
                    assert q>Z
                    v=log_floor(q)
                    alt_lo+=deg[0][i]*v
                    alt_hi+=deg[1][i]*(v+1)
                    hits+=1
        assert [alt_lo,alt_hi,hits]==row[:3]
        if J<=1:
            assert D==(0,0) and row[2]==0
        outputs.append((name,K,Z,J,D,R,mixed,arc,row[2]))
    return outputs


def main():
    tallies=defaultdict(Counter)
    ranges=defaultdict(list)
    for p in (3,*RECORDS,*LARGE):
        assert all(p%q for q in primes_to(isqrt(p)))
        h=1+isqrt(4*p)
        fs=factor_interval(p,h)
        params=cutoffs(p)
        groups=true_rows(p,fs,max(row[3] for row in params))
        gap=groups[1][0][0]-1
        for tag,part in [('full',fs),('interior',fs[:gap])]:
            out=check(p,part,groups,params)
            if out is None:
                for name,K,Z,J in params:
                    tallies[tag,name]['W=0']+=1
                continue
            for name,K,Z,J,D,R,mixed,arc,hits in out:
                t=tallies[tag,name]
                t.update(cases=1,hits=hits,passes_R=passed(R),passes_D=passed(D),
                         passes_DminusHalf=passed((D[0]-F(1,2),D[1]-F(1,2))),
                         ZgeP=int(Z>=p),empty_range=int(J<=1))
                ranges[tag,name].append((D[0],D[1],R[0],R[1],p))
                print(p,tag,'H',len(part),name,'K Z J hits',K,Z,J,hits,
                      'D R M/(WN) D_arc',*(f'{float(v[0]):.9f}' for v in (D,R,mixed,arc)))
    for key,v in tallies.items():
        print('summary',key,dict(v))
        data=ranges[key]
        print('D range',float(min(row[0] for row in data)),float(max(row[1] for row in data)),
              'R range',float(min(row[2] for row in data)),float(max(row[3] for row in data)))
    print('Independent prime incidences, F weights and signed sums verified. All enclosures <1e-13.')


if __name__=='__main__':
    main()
