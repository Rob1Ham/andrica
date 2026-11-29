"""Directed enclosures of the actual paired Perron kernel on its inverse-width band."""
from decimal import Decimal, localcontext
from fractions import Fraction as Q
from functools import cache
from itertools import product
from math import isqrt

from a1_03_tent_gate import RECORDS, add, log_int, positive_sincos, scale


@cache
def log_ratio(y):
    assert y>0
    return add(log_int(y.numerator),scale(log_int(y.denominator),-1))


@cache
def damp(s):
    # Decimal.ln/exp are correctly rounded. Enclose division as well, before exp.
    with localcontext() as ctx:
        ctx.prec=65
        x=-Decimal(s.numerator)/Decimal(s.denominator)
        return Q(x.next_minus().exp().next_minus()),Q(x.next_plus().exp().next_plus())


def square(I):
    l,u=I
    return (Q(0) if l<=0<=u else min(l*l,u*u),max(l*l,u*u))


def root(I):
    S=10**24
    return (Q(isqrt((I[0]*S*S).__floor__()),S),
            Q(isqrt((I[1]*S*S).__floor__())+1,S))


@cache
def chord(width,t):
    phase=scale(log_ratio(1+width),t)
    # The shared routine reduces the argument with rational pi bounds and
    # encloses sine/cosine using degree-60 Taylor polynomials and remainders.
    sine,cosine=positive_sincos(phase)
    return (cosine[0]-1,cosine[1]-1),sine


@cache
def normalized(d,f,y,L):
    """Enclose exp(-eta*t)*|K_d(t)-K_b(t)/f|/d, where f=b/d, y=t*d, L=eta*t."""
    assert d>0 and f>0 and y>=0
    b=f*d
    if y==0:
        assert L==0
        raw=scale(add(log_ratio(1+d),scale(log_ratio(1+b),-1/f)),1/d)
        return root(square(raw))
    t=y/d
    re,im=chord(d,t)
    re2,im2=chord(b,t)
    real=add(re,scale(re2,-1/f))
    imag=add(im,scale(im2,-1/f))
    l,u=root(add(square(real),square(imag)))
    lo,hi=damp(L)
    return lo*l/y,hi*u/y


def report(label,inputs):
    least=None
    widest=Q(0)
    total=left=right=width_edge=damping_edge=0
    for d,f,y,L in inputs:
        assert 0<d<=1 and f>=16 and 1<=y<=2 and L<=Q(1,2)
        l,u=normalized(d,f,y,L)
        assert l>=Q(7,48)>Q(1,16)
        assert u-l<Q(1,10**21)
        total+=1
        left+=y==1
        right+=y==2
        width_edge+=f==16
        damping_edge+=L==Q(1,2)
        widest=max(widest,u-l)
        if least is None or l<least[0]:
            least=(l,u,d,f,y,L)
    l,u,*point=least
    print(label,'cases',total,'td endpoints',left,right,'b=16d',width_edge,'eta*t=1/2',
          damping_edge,'failures',0,'smallest lower enclosure in millionths',
          ((l*10**6).__floor__(),(u*10**6).__ceil__()),'at',point,'max width',float(widest))


def controls():
    # Every expression is evaluated independently of the analytic upper certificate.
    # d=b: the two chords are exactly identical for any t.
    # At t=0 the continuous kernel is log(1+d). For f=16 the normalized
    # difference is between 0 and 8*d by x-x²/2 <= log(1+x) <= x.
    # At td=64, both chord lengths are at most 2, hence the ratio <= (2+2/16)/64.
    # At L=4, exp(4)>40 (sum the first six positive Taylor terms).
    # For d=1024 use |K_d|<=log(1+d), with logs of 1025 and 16385 below
    # 8 and 10 respectively, and apply the triangle inequality.
    for label,point,upper in (
        ('equal widths',(Q(1,4),Q(1),Q(3,2),Q(1,4)),Q(0)),
        ('no low-frequency cutoff',(Q(1,256),Q(16),Q(0),Q(0)),Q(8,256)),
        ('no high-frequency cutoff',(Q(1,4),Q(16),Q(64),Q(1,4)),Q(34,1024)),
        ('unbounded damping',(Q(1,4),Q(16),Q(1),Q(4)),Q(17,320)),
        ('unbounded width',(Q(1024),Q(16),Q(1),Q(0)),Q(8,1024)+Q(10,16384)),
    ):
        lo,hi=normalized(*point)
        assert hi<Q(1,16)
        if upper:
            assert hi<=upper
        else:
            assert lo==0 and point[1]==1
        print('removed hypothesis',label,'actual normalized enclosure in millionths',
              (lo*10**6).__floor__(),(hi*10**6).__ceil__())


def records():
    for p in RECORDS:
        H=1+isqrt(4*p)
        # At scale p the shorter endpoint is p+H or p+1. Wider endpoints
        # p+16H and p+32H (or p+16, p+32) are actual integers at that scale.
        print('record endpoints',p,p+H,p+16*H,p+32*H,flush=True)
        for h,f,y,L in product((1,H),(16,32),(Q(1),Q(3,2),Q(2)),(Q(0),Q(1,2))):
            d=Q(h,p)
            assert p*(1+d)==p+h and p*(1+f*d)==p+f*h
            yield d,Q(f),y,L


if __name__=='__main__':
    report('parameter grid',product(
        (Q(1),Q(1,2),Q(1,8),Q(1,16),Q(1,256),Q(1,4096)),
        (Q(16),Q(16)+Q(1,1024),Q(17),Q(32),Q(128)),
        (Q(1),Q(65,64),Q(5,4),Q(3,2),Q(7,4),Q(127,64),Q(2)),
        (Q(-1,4),Q(0),Q(1,4),Q(1,2))))
    report('actual integer endpoint grid',records())
    controls()
