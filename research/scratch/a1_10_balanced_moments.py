"""Exact gates for the balanced A,B,C length box and fifth prime convolution."""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations_with_replacement, product
from math import comb, factorial, prod

from b1_23_richert_gate import RECORDS, primes_to, root_floor


def exponents(a,b,s,t):
    c=1-a-b
    target=2*a*(1-s)+2*c*(1-t)
    head=2*a*(1-s)
    A1=Q(1,2)+a*(1-2*s)
    A2=Q(1,2)+a*(4-6*s)
    C1=10*c*(1-t)
    C2=Q(1,2)+5*c*(1-2*t)
    mix=lambda v:(7*A1+A2+2*v)/10
    direct=min(max(head,min(A1,A2)),max(C1,C2))
    combined=max(head,mix(C1),mix(C2))
    gaps=tuple(target-v for v in (head,mix(C1),mix(C2)))
    expected=(2*c*(1-t),Q(9,10)*a-Q(2,5),Q(9,10)*a+c-Q(1,2))
    assert gaps==expected
    assert direct<=combined
    return target-direct,gaps


def shapes():
    # Coefficients of (1,a,c,a*sigma_A,c*sigma_C); equality of vectors
    # checks the polynomial identities on all real length and value exponents.
    target=(0,2,2,-2,-2)
    head=(0,2,0,-2,0)
    tail1=(Q(1,2),1,0,-2,0)
    tail2=(Q(1,2),4,0,-6,0)
    cterms=((0,0,10,0,-10),(Q(1,2),0,5,0,-10))
    assert tuple(t-h for t,h in zip(target,head))==(0,0,2,0,-2)
    expected=((Q(-2,5),Q(9,10),0,0,0),(Q(-1,2),Q(9,10),1,0,0))
    for ct,goal in zip(cterms,expected):
        assert tuple(t-Q(7*u+v+2*w,10) for t,u,v,w in zip(target,tail1,tail2,ct))==goal
    # If the Huxley head dominates its tails the global comparison uses head.
    # Otherwise the direct bound is at most both tails and the larger C term,
    # hence at most their convex combination, before taking the larger C term.
    low,high=Q(447,1000),Q(453,1000)
    # The gaps are affine in shape after bounding t<=4/5 for the first one.
    vertices=list(product((low,high),repeat=2))
    mins=tuple(min(exponents(a,b,Q(3,4),Q(4,5))[1][i] for a,b in vertices) for i in range(3))
    assert mins==(Q(47,1250),Q(23,10000),Q(17,10000))
    grid=cases=0
    for i,j in product(range(447,454),repeat=2):
        a,b=Q(i,1000),Q(j,1000)
        c=1-a-b
        assert [w for w in range(2,21) if Q(1,2*w+1)<c<=Q(1,2*w-1)]==[5]
        # Actual intersection of both Huxley tails and the larger C^5 moment.
        balance=1-(1-a)/(20*c) if 5*c>=Q(1,2) else Q(1,2)+a/(20*c)
        assert 0<balance<Q(4,5)
        actual,g=exponents(a,b,Q(3,4),balance)
        assert actual==min(g) and min(g[1:])==actual
        grid+=1
        for s,t in product((Q(-1),Q(0),Q(1,2),Q(3,4),Q(4,5),Q(1)),
                           (Q(-1),Q(0),Q(1,2),balance,Q(4,5))):
            residual,branches=exponents(a,b,s,t)
            assert residual>=min(branches)>=mins[-1]
            cases+=1
    a=b=high
    t=Q(1393,1880)
    assert exponents(a,b,Q(3,4),t)[0]==Q(17,10000)
    # The first two controls test the actual min/max exponent, not just the mix.
    for a,b,s,t,expected in (
        (Q(4,9),Q(4,9),Q(3,4),Q(3,4),Q(0)),
        (Q('.45'),Q('.46'),Q(3,4),Q(3,4),Q(-1,200)),
        (high,high,Q(1),Q(1),Q(0)),
    ):
        got,_=exponents(a,b,s,t)
        assert got==expected,(a,b,s,t,got)
    print('box vertices',len(vertices),'minimum branch margins',*map(str,mins),
          'balanced shapes',grid,'height tests',cases,'sharp true margin',Q(17,10000))
    print('true-margin controls at length boundary, outside length, and at both unit heights',
          Q(0),Q(-1,200),Q(0))


def energy_by_shape(m):
    """Count products by their prime multiplicities, including empty support."""
    result=Counter()
    for shape in ((5,),(4,1),(3,2),(3,1,1),(2,2,1),(2,1,1,1),(1,1,1,1,1)):
        k=len(shape)
        if k>m:
            continue
        # Ordered choices of k distinct primes, forgetting equal multiplicities.
        count=prod(range(m-k+1,m+1))//prod(factorial(v) for v in Counter(shape).values())
        coeff=120//prod(factorial(v) for v in shape)
        result[coeff]+=count
    assert sum(result.values())==comb(m+4,5)
    assert sum(k*v for k,v in result.items())==m**5
    return result


def enumerate_products(support):
    coeffs={}
    weighted_energy=0
    # Rational coefficients (-1)^j*(j mod 3 + 1)/3. Work after multiplying
    # the whole fifth power by 3^5, so the exact energy comparison is integral.
    numerators={p:(-1)**j*(j%3+1) for j,p in enumerate(support)}
    for tup in combinations_with_replacement(support,5):
        n=prod(tup)
        c=120//prod(factorial(v) for v in Counter(tup).values())
        assert n not in coeffs  # unique factorization of the sorted tuple
        coeffs[n]=c
        weighted_energy+=(c*prod(numerators[p] for p in tup))**2
    assert Counter(coeffs.values())==energy_by_shape(len(support))
    assert weighted_energy<=120*sum(z*z for z in numerators.values())**5
    if len(support)<=7:
        assert Counter(prod(a) for a in product(support,repeat=5))==coeffs
        signed=Counter()
        for tup in product(support,repeat=5):
            signed[prod(tup)]+=prod(numerators[p] for p in tup)
        assert weighted_energy==sum(z*z for z in signed.values())
    return len(coeffs)


def arithmetic():
    scales=sorted(set(RECORDS+(10**3,10**4,10**5,10**6,10**7,10**20,10**30)))
    bins=Counter()
    for x in scales:
        top=root_floor(2**10*x,1,10)
        primes=[p for p in primes_to(top) if p**10>x]
        assert all(x<p**10<=2**10*x for p in primes)
        m=len(primes)
        hist=energy_by_shape(m)
        mass=sum(c*c*n for c,n in hist.items())
        assert mass<=120*m**5
        if m>=2:
            assert mass>m**5
            assert hist[1]==m and hist[5]==m*(m-1)
        if m>=5:
            assert hist[120]==comb(m,5)
        # Beyond 21 primes the exact shape formula covers the entire bin;
        # check actual integer products independently on a deterministic spread.
        sample=primes if m<=21 else [primes[i*(m-1)//11] for i in range(12)]
        actual=enumerate_products(sample)
        bins['empty']+=m==0
        bins['singleton']+=m==1
        bins['two-prime']+=m==2
        bins['full enumeration']+=m<=21
        bins['direct ordered']+=len(sample)<=7
        bins['actually enumerated products']+=actual
        if m==2:
            # Over one positive-frequency beat period 2π/log(q/p), all nonzero
            # Fourier modes of |p^(-it)+q^(-it)|^10 integrate to zero.
            assert mass==sum(comb(5,k)**2 for k in range(6))==comb(10,5)==252
        print('x',x,'primes',m,'products',sum(hist.values()),'energy',mass,
              '120*m^5',120*m**5,'enumerated primes/products',len(sample),actual)
    print('support bins',len(scales),dict(bins))
    # Dropping prime support invalidates even the factorial ENERGY constant.
    geom=[8**(4-j)*9**j for j in range(5)]
    assert all(4095<n<=8190 for n in geom)
    coeff=Counter(prod(t) for t in product(geom,repeat=5))
    energy=sum(c*c for c in coeff.values())
    assert len(coeff)==21 and energy>120*5**5
    print('composite progression',geom,'products',len(coeff),'max multiplicity',max(coeff.values()),
          'energy',energy,'rejected upper',120*5**5)


if __name__=='__main__':
    shapes()
    arithmetic()
