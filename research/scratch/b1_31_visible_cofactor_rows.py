"""Exact interval, row-change and Mobius gates for B1_31. Python stdlib only."""
from bisect import bisect_right
from collections import Counter, defaultdict
from decimal import Decimal, localcontext
from fractions import Fraction as F
from functools import lru_cache
from math import isqrt, prod

RECORDS=(7,23,113,1327,31397,370261,492113,1357201,2010733)
LARGE=9000000001
S=10**20
Q=10**27
CONFIG=((1,3,1,4),(1,3,11,40),(1,12,41,100))


def ceildiv(a,b):
    return -(-a//b)


@lru_cache(None)
def lg(n):
    if n==1:
        return 0
    with localcontext() as ctx:
        ctx.prec=55
        z=Decimal(n).ln()
        a=(F(z.next_minus())*S).__floor__()
        assert a==(F(z.next_plus())*S).__floor__()
        return a


@lru_cache(None)
def power(p,a,b):
    n=int(p**(a/b))
    target=p**a
    while (n+1)**b<=target:
        n+=1
    while n**b>target:
        n-=1
    return n


def primes(limit):
    flag=bytearray([1])*(limit+1)
    flag[:2]=bytes(2)
    for q in range(2,isqrt(limit)+1):
        if flag[q]:
            flag[q*q::q]=bytes((limit-q*q)//q+1)
    return [q for q in range(2,limit+1) if flag[q]]


def segment(p,h):
    rest=list(range(p+1,p+h+1))
    fs=[[] for _ in rest]
    for q in primes(isqrt(p+h)):
        for i in range((-p-1)%q,h,q):
            while rest[i]%q==0:
                rest[i]//=q
                fs[i].append(q)
    for i,value in enumerate(rest):
        if value>1:
            fs[i].append(value)
        assert prod(fs[i])==p+i+1
    return fs


def divisors(fs,limit):
    ds=[1]
    for q,exponent in Counter(fs).items():
        prev=ds[:]
        for j in range(1,exponent+1):
            mul=q**j
            if mul>limit:
                break
            ds.extend(v*mul for v in prev if v*mul<=limit)
    return ds


def harmonic_setup():
    partial=[0]
    for j in range(1,4001):
        partial.append(partial[-1]+Q//j)
    # H_n = log n + gamma + 1/(2n)-1/(12n²)+1/(120n⁴) + R,
    # -1/(252n^6)<R<0 by Euler--Maclaurin's alternating remainder.
    n=len(partial)-1
    cor=F(1,2*n)-F(1,12*n**2)+F(1,120*n**4)
    lo=F(partial[n],Q)-F(lg(n)+1,S)-cor
    hi=F(partial[n]+n,Q)-F(lg(n),S)-cor+F(1,252*n**6)
    return partial,(lo,hi)


HARM,GAMMA=harmonic_setup()


@lru_cache(None)
def harmonic(n):
    if n<len(HARM):
        return F(HARM[n],Q),F(HARM[n]+n,Q)
    cor=F(1,2*n)-F(1,12*n**2)+F(1,120*n**4)
    return (F(lg(n),S)+GAMMA[0]+cor-F(1,252*n**6),
            F(lg(n)+1,S)+GAMMA[1]+cor)


def cofactor_data(p,h,fs):
    data=defaultdict(lambda:[0,0,None])
    for n,ff in zip(range(p+1,p+h+1),fs):
        for r in set(ff):
            j=n//r
            cell=data[j]
            cell[0]+=lg(r)
            cell[1]+=1
            if cell[2] is None:
                jj=ff[:]
                jj.remove(r)
                cell[2]=jj
    return data


def row_norm(p,h,data,config,theta=None,changes=None):
    a,b,c,d=config
    M=p//power(p,a,b)
    K=power(p,c,d)
    mass=[0]*(K+1)
    hits=[0]*(K+1)
    for j,(weight,count,fj) in data.items():
        if j>M:
            continue
        for k in divisors(fj,K):
            mass[k]+=weight
            hits[k]+=count
    if theta is not None:
        # Independently enumerate theta((p+h)/j)-theta(p/j) by prime search.
        check=[[0,0] for _ in range(K+1)]
        # No need to store one million empty rows for the low auxiliary cutoff.
        for r in theta:
            if r>p+h:
                break
            for j in range(max(1,p//r+1),min(M,(p+h)//r)+1):
                for k in range(1,min(j,K)+1):
                    if j%k==0:
                        check[k][0]+=lg(r)
                        check[k][1]+=1
        assert all(check[k]==[mass[k],hits[k]] for k in range(1,K+1))
    delta=[0]*(K+1)
    for j,m in (changes or {}).items():
        if m:
            assert j<=M
            for k in divisors(data[j][2],K):
                delta[k]+=m
    lo=hi=alt_lo=alt_hi=0
    for k in range(1,K+1):
        hl,hu=harmonic(M//k)
        e=F(mass[k],S*h)-hu/k
        f=F(mass[k]+hits[k],S*h)-hl/k
        # Integer enclosures avoid growing denominators when summing thousands of terms.
        lo+=max(0,F(e*Q).__floor__(),F(-f*Q).__floor__())
        hi+=max(F(-e*Q).__ceil__(),F(f*Q).__ceil__())
        e+=F(delta[k],h)
        f+=F(delta[k],h)
        alt_lo+=max(0,F(e*Q).__floor__(),F(-f*Q).__floor__())
        alt_hi+=max(F(-e*Q).__ceil__(),F(f*Q).__ceil__())
    assert max(hi-lo,alt_hi-alt_lo)<Q//10**13
    return (F(lo,Q),F(hi,Q)),(F(alt_lo,Q),F(alt_hi,Q))


def transfer(p,h,fs):
    D=power(p,1,6)
    medium=power(p,1,5)
    receiver_lo,receiver_hi=power(p,17,100),power(p,19,100)
    bin_lo,bin_hi=power(p,167,1000),power(p,199,1000)
    small_floor=power(p,1,6000)
    min_ab=power(p,1001,6000)
    maxt=power(p,239,600)
    receivers=defaultdict(list)
    donors=[]
    bins=[]
    terminal=0
    for ff in fs:
        r=ff[-1]
        logmass=lg(r)//S
        if len(ff)==1:
            terminal+=logmass
            continue
        if r<=h:
            continue
        fj=ff[:-1]
        j=prod(fj)
        if len(set(fj))!=len(fj):
            continue
        assert p//r+1==(p+h)//r==j
        if len(fj)==2:
            a,b=fj
            if a<=D and receiver_lo<b<=receiver_hi:
                receivers[a].append([j,(200*lg(r))//S])
            if bin_lo<a<b<=bin_hi:
                bins.append((j,(3*lg(r))//S))
        if len(fj) in (2,3):
            a,b=fj[:2]
            if (small_floor<a<b<=D and a*b>min_ab and
                    (len(fj)==2 or (fj[2]>min_ab and j<=maxt))):
                donors.append((a,b,j,logmass))
    supply={a:sum(x[1] for x in ls) for a,ls in receivers.items()}
    changes=Counter()
    charged=Counter()
    donor=direct=third=0
    for a,b,j,mass in donors:
        take=min(mass,terminal-donor,supply.get(a,0),supply.get(b,0))
        if take:
            donor+=take
            changes[j]-=take
            for q in (a,b):
                charged[q]+=take
                supply[q]-=take
            if j!=a*b and D<j//(a*b)<=medium:
                third+=take
    for a,demand in charged.items():
        for j,available in receivers[a]:
            take=min(demand,available)
            changes[j]+=take
            demand-=take
        assert not demand
    for j,available in bins:
        take=min(terminal-donor-direct,available)
        changes[j]+=take
        direct+=take
    changes[1]-=donor+direct
    # Each terminal integer unit can be removed from one of the prime labels
    # without exhausting its real log mass. Changes at duplicate j add.
    assert donor+direct<=terminal and sum(changes.values())==0
    def row(k):
        return sum(m for j,m in changes.items() if j%k==0)
    assert all(row(k)==0 for k in range(1,D+1))
    new=sum(row(k) for k in primes(medium) if k>D)
    assert new==2*(donor+direct)-third and new>=donor+2*direct
    K=power(p,41,100)
    allk=Counter()
    mus=[1]*(K+1)
    for q in primes(K):
        for k in range(q,K+1,q):
            mus[k]*=-1
        for k in range(q*q,K+1,q*q):
            mus[k]=0
    for j,m in changes.items():
        if not m:
            continue
        assert j<=K
        for k in range(1,j+1):
            if j%k==0:
                allk[k]+=m
    inv=sum(mus[k]*m for k,m in allk.items())
    assert inv==changes[1]
    return (len(donors),sum(map(len,receivers.values())),len(bins),donor,direct,new,inv),changes


def prime_band(p,h,data):
    rates=[]
    for wid in (5,8,12):
        lb=power(p,50-wid,100)
        cut=power(p,1,8)
        term=count=0
        for j,(weight,n,fj) in data.items():
            if lb<j<=(p+h)//h and fj and fj[0]>cut:
                term+=weight
                count+=n
        lo,hi=F(term,h*S),F(term+count,h*S)
        e=F(wid,100)
        cap=2*e*(F(1,2)+e)/F(12,100)**2
        assert hi<cap or lo>cap
        rates.append((count,lo,hi,lo>cap))
    return rates


def boundary_mobius(p,h,fs):
    # Proper prime-indexed rows stay fixed in B1_29, so include only
    # composite j. This is a finite diagnostic for one fixed κ.
    K=power(p,41,100)
    stats=Counter()
    weighted=0
    for f in fs:
        j=prod(f[:-1])
        if f[-1]<=h or j<=K or len(f)<3:
            continue
        distinct=set(f[:-1])
        R=prod(distinct)
        vals={1:1}
        for ell in distinct:
            vals.update({d*ell:-v for d,v in vals.items()})
        b=sum(v for d,v in vals.items() if d<=K)
        assert b== -vals[R]*sum(v for d,v in vals.items() if d*K<R)
        Ssmall=prod(ell for ell in distinct if ell*K<R)
        if R<=K or (Ssmall>1 and Ssmall*K<R):
            assert b==0
            stats['filtered']+=1
        stats['eligible']+=1
        if b:
            stats['nonzero']+=1
            weighted+=abs(b)*lg(f[-1])
            stats['log count']+=abs(b)
    assert F(stats['log count'],S*h)<F(1,10**14)
    return stats['eligible'],stats['filtered'],stats['nonzero'],round(weighted/(S*h),8)


def old_witness():
    p,h=1327,73
    rs=(223,227,229,233)
    assert power(p,1,6)==3 and power(p,1,4)==6
    for j,r in [(6,r) for r in rs]+[(10,137),(15,89)]:
        assert r>h and p<j*r<=p+h and r in primes(r)
    # Changes measured in units of L=sum(log r) on the deleted row 6.
    amounts={1:-1,6:-1,10:1,15:1}
    drows=[sum(v for j,v in amounts.items() if j%k==0) for k in range(1,7)]
    assert drows==[0,0,0,0,2,-1]
    lo=sum(lg(r) for r in rs)
    print('old 1327 witness unit/H',float(F(lo,h*S)),float(F(lo+len(rs),h*S)),
          'row changes k=1..6 in units of L',drows)


def main():
    old_witness()
    starts=(*RECORDS,LARGE)
    theta=primes(RECORDS[-1]+isqrt(4*RECORDS[-1])+1)
    for p in starts:
        assert all(p%q for q in primes(isqrt(p)))
        h=isqrt(4*p)+1
        fs=segment(p,h)
        gap=next(i for i,ff in enumerate(fs,1) if len(ff)==1)
        for kind,L in [('full',h),('interior',gap-1)]:
            data=cofactor_data(p,L,fs[:L])
            transfer_detail,changes=transfer(p,L,fs) if kind=='full' else ((),{})
            observations=[row_norm(p,L,data,c,theta if p!=LARGE and kind=='full' else None,changes)
                          for c in CONFIG]
            scores=[v[0] for v in observations]
            for l,u in scores:
                assert u<=F(1,10) or l>F(1,10)
            print(p,kind,'H/g-1',L,'L1/H',*[f'{float(v[0]):.8f}' for v in scores],
                  'above .1',*[v[0]>F(1,10) for v in scores],flush=True)
            if kind=='full':
                print('new rows: candidates receivers bin donors-mass direct increase Mobius',
                      *transfer_detail,'post L1/H',
                      *[f'{float(v[1][0]):.8f}' for v in observations],flush=True)
                print('boundary counts, normalized weights, cap-fails',
                      [(n,round(float(l),7),bad) for n,l,u,bad in prime_band(p,L,data)],flush=True)
                print('boundary eligible, filtered, nonzero, log-mass/H',
                      *boundary_mobius(p,L,fs),flush=True)


if __name__=='__main__':
    main()
