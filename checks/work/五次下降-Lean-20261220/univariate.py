"""Independent of points5.json. Only univariate root tests mod p and
integer masks on the two rectangles. A resultant can add directions,
which weakens this sieve and never eliminates a solution.
"""
from math import isqrt
from functools import lru_cache
if not __debug__:raise RuntimeError('assertions required')
def primes(n):
    return [p for p in range(7,n+1) if all(p%q for q in range(2,isqrt(p)+1))]
def f0(z,b):
    # d=1, g=z
    L=b-2*z*z; N=z*b*b-1
    return 2*(-b**3+4*z)*L*L - 4*b*z*N*L+N*N
def f1(u,v,r):
    # b=r-a; d=u+a-3r; g=v-e
    M=(2,-8*r+4*u-8*v,6*r*r-8*r*u+12*r*v+2*u*u-4*u*v+4*v*v)
    N=(4,-12*r+4*u-4*v,17*r*r-12*r*u+4*r*v+2*u*u)
    P=(-2,10*r-4*u+4*v,-8*r*r+6*r*u-12*r*v-u*u+4*u*v)
    if v==1:
        A,B,C=[m-r*z for m,z in zip(M,P)]
        D,E,F=[n-(u-2*r)*z for n,z in zip(N,P)]
    else:
        assert (u,v)==(1,0)
        A,B,C=P
        D,E,F=[(u-2*r)*m-r*n for m,n in zip(M,N)]
    return (A*F-C*D)**2-(A*E-B*D)*(B*F-C*E)
def ratio(x,y,p):
    return x*pow(y,-1,p)%p if y%p else p
@lru_cache(None)
def image(j,p):
    if not j:
        S={0}
        for z in range(p):
            if any(f0(z,b)%p==0 for b in range(p)):
                S.add(ratio(2,1+5*z,p))
        return S
    # When v=1, u=-4 and r=-1 the two quadratics drop to linear
    # equations with determinant -54. Their common projective root
    # is at infinity, so p>=7 excludes this spurious resultant zero.
    return {ratio(6*v-u,5*(u+2*v),p)
            for u,v in [(i,1) for i in range(p)]+[(1,0)]
            if any(f1(u,v,r)%p==0 and not ((u+4*v)%p==0 and (r+v)%p==0)
                   for r in range(p))}
def allowed(x,y,S,p):
    return x*pow(y,-1,p)%p in S if y%p else (not x%p or p in S)
def scan(j,n):
    X,Y=((1568,3073),(547,1667))[j]
    base=(1<<(2*X+1))-1
    A=[base]*(Y+1)
    for y in range(Y+1):
        if not j or not y:A[y]^=1<<X
        if not j and y%3==0 and 0<4*y<=3*X:A[y]^=1<<(X-4*y//3)
    print('j',j,'initial nonspecial pairs',sum(x.bit_count() for x in A))
    for p in primes(n):
        S=image(j,p)
        repeat=sum(1<<i for i in range(0,2*X+1,p))
        T=[]
        for y in range(p):
            period=sum(1<<i for i in range(p) if allowed(i-X,y,S,p))
            T.append((period*repeat)&base)
        A=[row&T[y%p] for y,row in enumerate(A)]
        k=sum(row.bit_count() for row in A)
        print('j',j,'p',p,'directions',len(S),'left',k)
        if not k:return p
    print('survivors',[(i-X,y) for y,row in enumerate(A) if row for i in range(2*X+1) if row>>i&1][:30])
    raise ArithmeticError('need other primes')
if __name__=='__main__':
    for j in (0,1):print('stop',j,scan(j,241))
