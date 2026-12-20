"""Absolute spectral comparison, numerical audit independent of the old code.
Rational input. Upper cost and lower gain throughout. No CAS or search.
"""
from fractions import Fraction as Q
from functools import cache
from math import isqrt
if not __debug__:raise RuntimeError("assertions needed")
PRE=10**25

def down(x):return Q((x*PRE)//1,PRE)
def up(x):return -down(-x)
@cache
def core(x):
    assert 1<=x<=2
    # For r=(x-1)/(x+1) in [0,1/3], integrate the geometric series.
    # The error from the omitted terms is bounded above by the first term
    # times 9/8.  Integer scaling avoids accumulating large denominators.
    r=(x-1)/(x+1)
    assert type(r)==Q
    a,b=r.as_integer_ratio()
    z=a*PRE//b
    l=h=0
    for i in range(1,63,2):
        l+=2*z//i
        # floor after each recurrence loses < 1 + 1/9 + ... < 2
        h+=-(-(2*(z+2))//i)
        z=(z*a*a)//(b*b)
    h+=-(-(2*(z+2)*9)//(8*63))
    return Q(l,PRE),Q(h,PRE)
lg2=core(Q(2))
@cache
def logs(x):
    x=Q(x);assert x>0
    e=x.numerator.bit_length()-x.denominator.bit_length()
    f=Q(2)**e
    if x<f:e-=1;f/=2
    l,h=core(x/f)
    a,b=lg2 if e>=0 else lg2[::-1]
    return l+e*a,h+e*b
def lo(x):return logs(x)[0]
def hi(x):return logs(x)[1]
def lm(a,x):return a*(lo(x) if a>=0 else hi(x))
def lu(a,x):return -lm(-a,x)
def fp(a,x):return lu(a*x,x) if x else Q(0)
def show(*xs):print(*(f'{float(t):.12g}' if type(t)==Q else t for t in xs))
def rootup(a,k):
    a=Q(a);assert a>0 and k>=2
    x=a.numerator*PRE**k
    den=a.denominator
    bot=0;top=1<<(-(-x.bit_length()//k))
    while top>bot+1:
        z=(bot+top)//2
        if z**k*den>=x:top=z
        else:bot=z
    assert bot**k*den<x<=top**k*den
    return Q(top,PRE)
def gamma_lower():
    # Gamma=EulerGamma+log(2*pi); H_N-log N-1/(2N) increases to EulerGamma.
    N=2**15
    g=Q(sum(PRE//i for i in range(1,N+1)),PRE)-hi(N)-Q(1,2*N)
    # pi>3.14159 by inscribed polygon: double from sin(pi/4).
    chord=Q(isqrt(2*PRE**2),PRE)
    n=4
    while n<4096:
        c=rootup(4-chord**2,2)
        # chord' = chord/sqrt(2+sqrt(4-chord^2))
        chord=down(chord/rootup(2+c,2))
        n*=2
    piL=n*chord/2
    assert piL>Q('3.14159')
    assert g+lo(2*piL)>Q('2.41509')
    # same rational lower bound as used in the inputs
    return Q('2.41509')
GAMMA=gamma_lower()
def metric(t):return hi(2)/2+lu(Q(2*t-1,4),3)
def length(a,b):return 1/a-1/b

class Step:
    def __init__(self,l,h,r):
        # Two overlaid order-one windows in the original frequency variable
        l,h,r=map(Q,(l,h,r))
        assert 1<=l<h<=r<=5
        self.windows=[(Q(1),r),(l,h)]
        self.R=sum(length(a,b) for a,b in self.windows)
        self.delta=length(l,h)/self.R
        N=sorted({Q(1),l,h,r})
        self.parts=[(a,b,self.order((a+b)/2)) for a,b in zip(N,N[1:])]
        self.phi=self.cost()
        self.seen=set()
    def order(self,z):return sum(a<=z<b for a,b in self.windows)
    def cost(self):
        # Collect coefficients of F(t)=t log(t) *before* rounding.
        P=[(1/b,1/a,Q(k)) for a,b,k in reversed(self.parts)]
        fees={}
        C=0
        def add(x,m):fees[x]=fees.get(x,0)+m
        for i,(a,b,k) in enumerate(P):
            add(b,k*k/2);add(a,-k*k/2);add(b-a,-k*k/2)
            C-=k*k*(b-a)*GAMMA/2
            for c,d,j in P[i+1:]:
                assert b<=c
                # same side, one unordered pair
                for x,s in ((a,1),(b,-1)):
                    for y,t in ((c,1),(d,-1)):add(y-x,s*t*k*j/2)
        # opposite sides: bilinear sum on both complete windows
        for a,b in self.windows:
            for c,d in self.windows:
                for x,s in ((1/a,1),(1/b,-1)):
                    for y,t in ((1/c,1),(1/d,-1)):add(x+y,Q(s*t,4))
        C+=sum(fp(f,x) for x,f in fees.items())
        # Scalar contact by the orbit weights: ordered occupied pairs s<t.
        for p in (2,3):
            W=Q(0)
            for a,b,k,j,h in self.orbits(p):
                W+=length(a,b)*(Q(k*j,p)+Q(k*h+j*h,p*p))
            C+=W*hi(p)
        return up(C/(2*self.R))
    def orbits(self,p):
        cuts={Q(1),Q(p)}
        for u,v in self.windows:
            for a in (u,v):
                z=a
                while z>=p:z/=p
                cuts.add(z)
        s=sorted(cuts)
        for a,b in zip(s,s[1:]):
            z=(a+b)/2
            yield (a,b,self.order(z),self.order(p*z),self.order(p*p*z))
    @cache
    def at(self,p,c,e,w=0,t=0):
        c,e,w=map(Q,(c,e,w))
        assert c>=0 and e<=c and w>=0 and t in (0,1)
        V=-w*metric(t)
        if not p:
            for a,b,k in self.parts:
                V+=integral(a,b,w,iso(c,e,k))
        else:
            assert p in (2,3)
            for a,b,k,j,h in self.orbits(p):
                self.seen.add((p,k,j,h))
                V+=integral(a,b,w,pair(p,k,j,c,e))
                if h:V+=extra(a,b,w,p,k,j,h,c,e)
        return down(V/self.R)
    def shortlong(self,c,e,s,l,p=0):
        return self.at(p,c,e,s,0)+self.at(p,c,e,l,1)

# Lines as (constant, coefficient of t=wz). After the two-slot formula
# all minima are over explicit affine functions, not over procedural cases.
def iso(c,e,k):
    if k==1:return ((0,Q(1,2)),(c,Q(-1,2)))
    if k==2:return ((0,1),(e,0),(2*c,-1))
    assert k==0
    return ((0,0),)
def pair(p,k,j,c,e):
    if not k:return [(Q(a)/p,Q(b)) for a,b in iso(c,e,j)]
    if not j:return iso(c,e,k)
    # Concave minima in (R,S,T,Y,U,1), expand R=p min(t,c),S=min(pt,c).
    # T=c+pt, Y=p(e+t), U=e+pt.
    R=[(0,p),(p*c,0)]
    S=[(0,p),(c,0)]
    T=[(c,p)]; Y=[(p*e,p)]; U=[(e,p)]
    def plus(*q,fee=0):
        P={(Q(fee),Q(0))}
        for A in q:P={(u+x,v+y) for u,v in P for x,y in A}
        return P
    if (k,j)==(1,1):
        X=plus(T)|plus(R,S,fee=1)
    elif (k,j)==(1,2):
        X=plus(T,S)|plus(R,S,S,fee=2)|plus(R,U,fee=1)
    elif (k,j)==(2,1):
        X=plus(R,T)|plus(Y,S,fee=1)|plus(R,R,S,fee=2)
    else:
        assert k==j==2
        X=(plus(T,T)|plus(R,R,S,S,fee=4)|plus(R,T,S,fee=1+int(p==2))
           |plus(Y,S,S,fee=2)|plus(R,R,U,fee=2)|plus(Y,U,fee=2))
    return [(u/p,v/p-Q(k+j,2)) for u,v in X]
def integral(a,b,w,lines):
    assert 0<a<b
    lines=set((Q(x),Q(y)*w) for x,y in lines)
    # Exact active interval by intersection against every other affine line.
    area=covered=Q(0)
    for d,m in lines:
        l,r=a,b
        for f,n in lines:
            if m==n:
                if d>f:l=r;break
            elif m>n:r=min(r,(f-d)/(m-n))
            else:l=max(l,(f-d)/(m-n))
        if r>l:
            covered+=r-l
            area+=d*length(l,r)+lm(m,r/l)
    assert covered==b-a
    return area
def extra(a,b,w,p,k,j,h,c,e):
    assert p==2
    if h==2 or not (k*j):
        return integral(a,b,w,[(Q(x)/4,y) for x,y in iso(c,e,h)])
    assert h==1
    # min(2+4t,max(1,c)) for the basic rule.
    def plain(l,r):return integral(l,r,w,[(Q(1,2),Q(1,2)),(max(Q(1),c)/4,Q(-1,2))])
    if k==1 and j==2 and e<=0 and c>=Q(3,2)+e:
        z=b if w==0 else min(b,max(a,c/(2*w)))
        val=integral(a,z,w,[(Q(1,2),Q(1,2)),((c+1)/4,Q(-1,2)),((c-2*e)/4,Q(1,2))]) if z>a else Q(0)
        return val+(plain(z,b) if z<b else Q(0))
    return plain(a,b)

