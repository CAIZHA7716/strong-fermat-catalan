"""Cubic projective directions from the A18 base map. Pure integers.
One row for each initial projective choice. No root finding at prime powers.
Coefficient tuple f=(A,B,C,D) means AX^3+3BX^2Y+3CXY^2+DY^3.
"""
from math import gcd,comb,prod
from functools import cache
if not __debug__:raise RuntimeError("assertions required")

def F(f,x,y):
    a,b,c,d=f
    return x*x*(a*x+3*b*y)+y*y*(3*c*x+d*y)
def H(f,x,y):
    a,b,c,d=f
    return (b*x+c*y)**2-(a*x+b*y)*(c*x+d*y)
def invariants(f):
    a,b,c,d=f
    u=b*b-a*c;v=a*d-b*c;w=c*c-b*d
    return u,v,w,v*v-4*u*w
def transform(f,e,r):
    x,y=e;t,w=r
    assert abs(x*w-t*y)==1
    def cross(x,y,t,w):
        a,b,c,d=f
        return t*(a*x*x+2*b*x*y+c*y*y)+w*(b*x*x+2*c*x*y+d*y*y)
    return F(f,x,y),cross(x,y,t,w),cross(t,w,x,y),F(f,t,w)

@cache
def coeff(n):
    assert n>=1
    return (-1)**n*comb(3*n-1,n-1)
def series(q,k,M):
    if k==5:
        t=q*(-1+q*(5+q*(-28+165*q)))%M
    else:
        t=0
        for i in range(k-1,0,-1):t=((t+coeff(i))*q)%M
    assert (t*(1+2*t)**2+q*(1+3*t)**3)%M==0
    return t
def row(f,d,m,e,r,k=None):
    g=gcd(3,m);M=m//g
    assert M>1 and (g==1 or m%9==0)
    a,b,c,h=fe=transform(f,e,r)
    u,v,w,delta=invariants(fe)
    assert delta==4*d and gcd(u,m)==1
    if g==3:
        assert a%9==0
        B=a//3
        q=delta*(a*a//27)*pow(u**3,-1,M)%M
    else:
        B=a*pow(3,-1,M)%M
        q=delta*a*a*pow(27*u**3,-1,M)%M
    if k is None:
        k=1;z=q
        while z:
            assert k<M.bit_length()
            k+=1;z=z*q%M
    assert k>=1 and pow(q,k,M)==0
    t=series(q,k,M)
    X=(-b*u-B*v-(2*b*u+a*v)*t)%M
    Y=B*u%M
    x=(X*e[0]+Y*r[0])%M;y=(X*e[1]+Y*r[1])%M
    assert gcd(x,y,M)==gcd(H(f,x,y),m)==1 and F(f,x,y)%m==0
    return y,-x,M

def at3(f):
    return [(x,y) for x,y in [(0,1),(1,0),(1,-1),(1,1)] if F(f,x,y)%9==0 and H(f,x,y)%3]
def count11(f,d):
    a,b,c,t=f
    u,v,w,delta=invariants(f)
    assert delta==4*d and d
    if gcd(u,w,d)!=1:return 0
    if d%3:return 1
    assert a%3==t%3==0
    if d%9!=6:return 1
    return 3 if (a if b%3 else t)%9==0 else 0
def rows11(f,d):
    """d is signed c. Input has passed the mandatory A,D divisible by 3 when 3|c."""
    n=abs(d)
    if not count11(f,d):return ()
    if n==1:return ((0,0,1),)
    m=n**5
    frames=at3(f) if n%3==0 else [(1,None)]
    assert len(frames)==count11(f,d)
    while n%3==0:n//=3
    result=[]
    for x,y in frames:
        # First change the chart if its 3-adic point is at infinity.
        swap=x==0
        u=H(f,0,1) if swap else H(f,1,0)
        h=n
        while (a:=gcd(u,h))>1:h//=a
        # h retains exactly the prime powers where u was a unit.
        t=h
        if y is not None:
            j=0 if swap else y
            t=h*next(v for v in [1,-1,3] if (h*v-j)%3==0)
        if h==n and (y is None or swap or y==0):t=0
        e,r=((t,1),(1,0)) if swap else ((1,t),(0,1))
        z=row(f,d,m,e,r,5)
        if y is not None:assert (x*z[0]+y*z[1])%3==0
        result.append(z)
    return tuple(result)

def frame(pts):
    """Make a primitive integer first column with these residues in P^1."""
    x=prod(p for p,i,j in pts if i==0)
    y=0;M=1
    for p,i,j in pts:
        assert i in (0,1) and (i or j==1)
        z=x*j if i else 1
        y+=M*((z-y)*pow(M,-1,p)%p)
        M*=p
    assert gcd(x,y)==1
    t=-pow(y,-1,x)
    return (x,y),(t,(1+t*y)//x)
def local_choices(f,d,p,roots):
    if p==3:return at3(f)
    if 4*d%p:return roots(f,p)
    if H(f,1,0)%p:return [(1,0)]
    if H(f,0,1)%p:return [(0,1)]
    return []
def rows12(f,d,ps,roots):
    """ps contains the prime-power exponents of m. roots returns all simple
    projective roots (1,j) or (0,1) modulo a prime not dividing 6*d.
    """
    from itertools import product
    m=prod(p**k for p,k in ps)
    if m==1:
        yield (0,0,1)
        return
    primes=[p for p,k in ps]
    choices=[local_choices(f,d,p,roots) for p in primes]
    for picked in product(*choices):
        e,r=frame([(p,i,j) for p,(i,j) in zip(primes,picked)])
        yield row(f,d,m,e,r,max(k for p,k in ps))
