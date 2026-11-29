"""B3_04. Exact finite gates for factorable linear sieve inputs and rough sites.

Run python3 -B research/scratch/b3_04_factorable_sieve.py. Python stdlib only.
"""
from collections import Counter
from decimal import Decimal, localcontext
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations
from math import gcd, isqrt, lcm, prod

RECORDS = (7,23,113,1327,31397,370261,492113,1357201,2010733)
CASES = ((F(3,10),F(25613,100000)), (F(31,100),F(5120,100000)),
         (F(781,2500),F(2048,1000000)))
SCALE = 10**18


@lru_cache(None)
def factors(n):
    fs = []
    rem = n
    k = 2
    while k*k<=rem:
        while rem%k==0:
            fs.append(k)
            rem//=k
        k=k+1 if k==2 else k+2
    if rem>1:
        fs.append(rem)
    return tuple(fs)


def floor_power(p,v):
    target = p**v.numerator
    z = int(p**float(v))  # Correct and certify by exact powers below.
    while (z+1)**v.denominator<=target:
        z+=1
    while z**v.denominator>target:
        z-=1
    return z


@lru_cache(None)
def log_bounds(n):
    if n==1:
        return 0,0
    with localcontext() as ctx:
        ctx.prec=60
        val=Decimal(n).ln()
        lo=(F(val.next_minus())*SCALE).__floor__()
        assert lo==(F(val.next_plus())*SCALE).__floor__()
        return lo,lo+1


def coefficient_gates():
    for v,c in CASES:
        r=F(5,8)/v-1
        lo=log_bounds(r.numerator)[0]-log_bounds(r.denominator)[1]
        hi=log_bounds(r.numerator)[1]-log_bounds(r.denominator)[0]
        assert c<F(16*lo,5*SCALE)<=F(16*hi,5*SCALE)<c+F(1,100000)
    assert F(5,8)/F(5,16)==2 and F(5,8)/F(313,1000)<2
    assert F(2,957)>F(101161,10**8)


def min_product(sites):
    hits={}
    for i,n in enumerate(sites):
        for q in set(factors(n)):
            assert q<n
            hits[q]=hits.get(q,0)|(1<<i)
    masks={}
    for q,mask in sorted(hits.items()):
        if not any(mask & b == mask for b in masks.values()):
            masks[q]=mask
    cols=[tuple(q for q,b in masks.items() if (b>>i)&1) for i in range(len(sites))]

    @lru_cache(None)
    def go(mask):
        if not mask:
            return 1
        opts=min((c for i,c in enumerate(cols) if (mask>>i)&1),key=len)
        return min(q*go(mask & ~masks[q]) for q in opts)

    ans=go((1<<len(sites))-1)
    labels=[q for q in masks if ans%q==0]
    assert prod(labels)==ans and all(any(n%q==0 for q in labels) for n in sites)
    return ans


def true_ranges(starts,name):
    stats={}
    for p in starts:
        H=isqrt(4*p)+1
        ns=range(p+1,p+H+1)
        gap=next(n-p for n in ns if len(factors(n))==1)
        for v,c in CASES:
            z=floor_power(p,v)
            for kind,L in [('full',H),('interior',gap-1)]:
                row=stats.setdefault((v,kind),Counter())
                sites=range(p+1,p+L+1)
                holes=sum(len(factors(n))==1 for n in sites)
                hard=[n for n in sites if len(factors(n))>1 and factors(n)[0]>z]
                assert sum(factors(n)[0]>z for n in sites)==holes+len(hard)
                cost=min_product(hard) if kind=='interior' else prod({factors(n)[0] for n in hard})
                cap=1+(L-1)//(z+1)
                assert cost>=(z+1)**((len(hard)+cap-1)//cap)
                pl,ph=log_bounds(p)
                ml,mh=log_bounds(cost)
                for key,lo,hi in [('rough',(len(hard)+holes)*pl,(len(hard)+holes)*ph),
                                ('period',holes*pl+cap*ml/v,holes*ph+cap*mh/v)]:
                    lo=F(lo,L*SCALE)
                    hi=F(hi,L*SCALE)
                    assert hi-lo<F(1,10**14) and (hi<c or lo>=c)
                    row[key+' fails']+=hi<c
                row['cases']+=1
                row['nonempty composite residual']+=bool(hard)
                row['windows with prime holes']+=bool(holes)
                if name=='records' and v==F(3,10):
                    print('record',p,kind,L,z,len(hard)+holes,holes,len(hard),cost.bit_length())
    for (v,kind),row in stats.items():
        print(name,str(v),kind,dict(row))


def smooth_squarefree(d,z):
    f=factors(d)
    return all(q<=z for q in f) and len(f)==len(set(f))


def discrepancy(p,H,d):
    return F((p+H)//d-p//d)-F(H,d)


def max_bilinear(mat):
    """Exact sup over independently 1-bounded real weights on a fixed split."""
    if not mat:
        return 0,1
    totals=[sum(v) for v in zip(*mat)]
    best=sum(abs(a) for a in totals)
    prev=0
    # A global sign flip makes sign 0 positive. Gray steps change one row.
    for k in range(1,1<<(len(mat)-1)):
        g=k^(k>>1)
        j=(g^prev).bit_length()-1
        step=-2 if (g>>j)&1 else 2
        totals=[t+step*v for t,v in zip(totals,mat[j+1])]
        best=max(best,sum(abs(a) for a in totals))
        prev=g
    return best,1<<(len(mat)-1)


def matrix_gate(p):
    H=isqrt(4*p)+1
    z=floor_power(p,F(3,10))
    E1=floor_power(p,F(1,4))
    E2=floor_power(p,F(23,64))  # D exponent 39/64 = 5/8 - 1/64.
    rows=[i for i in range(E1//2+1,E1+1) if smooth_squarefree(i,z)]
    cols=[j for j in range(E2//2+1,E2+1) if smooth_squarefree(j,z)]
    if not rows or not cols:
        return None
    den=lcm(*rows)*lcm(*cols)
    mat=[]
    sign_conv=0
    mob_conv=0
    for i in rows:
        vals=[]
        for j in cols:
            r=discrepancy(p,H,i*j)*den
            assert r.denominator==1
            value=int(r)*int(gcd(i,j)==1)
            vals.append(value)
            w=(-1)**(len(factors(i))+len(factors(j)))
            sign_conv+=w*value
            mob_conv+=w*int(r)*sum((-1)**len(factors(k)) for k in range(1,gcd(i,j)+1)
                                     if gcd(i,j)%k==0 and len(factors(k))==len(set(factors(k))))
        mat.append(vals)
    assert sign_conv==mob_conv
    opt,vertices=max_bilinear(mat)
    unconstrained=sum(sum(abs(a) for a in row) for row in mat)
    assert abs(sign_conv)<=opt<=unconstrained
    return F(opt,den),F(unconstrained,den),vertices


def rank_witness(p):
    H=isqrt(4*p)+1
    E1=floor_power(p,F(1,4))
    E2=floor_power(p,F(23,64))
    z=floor_power(p,F(3,10))
    left=[r for r in range(2,E1+1) if len(factors(r))==1]
    right=[r for r in range(E1+1,min(E2,z)+1) if len(factors(r))==1]
    def sign(x):
        return int(x>0)-int(x<0)
    for a,b in combinations(left,2):
        for h,k in combinations(right,2):
            if a*h<=E2:
                continue
            block=[[sign(discrepancy(p,H,i*j)) for j in (h,k)] for i in (a,b)]
            det=block[0][0]*block[1][1]-block[1][0]*block[0][1]
            if abs(det)==2:
                return p,a,b,h,k,block,det


def sign_gate():
    dense=[p for p in range(1000,20001) if len(factors(p))==1]
    sampled=sorted(set(RECORDS)|set(dense[::53]))
    nonempty=separated=vertices=viol=0
    maxratio=F(0)
    worst=None
    for p in sampled:
        checked=matrix_gate(p)
        if checked is None:
            continue
        opt,mass,vs=checked
        nonempty+=1
        separated+=mass>opt
        vertices+=vs
        pl,ph=log_bounds(p)
        H=isqrt(4*p)+1
        if opt*ph**2<H*SCALE**2:
            pass
        else:
            assert opt*pl**2>H*SCALE**2
            viol+=1
        if opt and mass/opt>maxratio:
            maxratio=mass/opt
            worst=p
    witnesses=[w for p in sampled if (w:=rank_witness(p))]
    assert witnesses and separated
    print('dyadic top blocks',len(sampled),nonempty,vertices,separated,viol,
          'max unattainable entrywise/bilinear ratio',worst,float(maxratio))
    print('global convolution rank witnesses',len(witnesses),'first',witnesses[0])


if __name__=='__main__':
    coefficient_gates()
    sign_gate()
    true_ranges(RECORDS,'records')
    true_ranges([p for p in range(1000,20001) if len(factors(p))==1],'dense')
