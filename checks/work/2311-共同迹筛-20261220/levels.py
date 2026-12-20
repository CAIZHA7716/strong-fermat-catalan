"""Check the dimensions and exhibit all 22 rational forms without looking up any database.
Only the Tate algorithm branches actually met by the listed curves are implemented.
"""
from local import M
from itertools import product
from collections import Counter
from functools import lru_cache
from math import gcd,prod
if not __debug__:raise RuntimeError('enable assertions')
curves=M+((0,0,0,-9,0),)
twists=((1,),(1,-3),(1,-1,3,-3),(1,3),(1,-1,3,-3),(1,-1,3,-3),(1,-1,3,-3),(1,))
def tw(i,d):
    a,b,c,k,e=curves[i]
    if d==1:return curves[i]
    if a or c:
        assert (i,d)==(1,-3)
        return (-1,2,0,108,-216)
    return (0,b*d,0,k*d*d,e*d**3)
def inv(T):
    a,b,c,d,e=T
    B=a*a+4*b;D=a*c+2*d;H=c*c+4*e;U=a*a*e-a*c*d+4*b*e+b*c*c-d*d
    assert 4*U==B*H-D*D
    return B*B-24*D,-B**3+36*B*D-216*H,-B*B*U-8*D**3-27*H*H+9*B*D*H,H,U
def shift(T,r,s,t):
    a,b,c,d,e=T
    return a+2*s,b-a*s+3*r-s*s,c+a*r+2*t,d-s*c+2*b*r-a*(t+r*s)+3*r*r-2*s*t,e+r*d+r*r*b+r**3-t*c-a*r*t-t*t
def v(x,p):
    if not x:return 100
    i=0
    while x%p==0:x//=p;i+=1
    return i
def cond(i,d,p):
    T=tw(i,d)
    q,r,h=inv(curves[i])[:3]
    c4,c6,D=inv(T)[:3]
    assert (c4,c6,D)==(d*d*q,d**3*r,d**6*h) and D and abs(D)==2**v(D,2)*3**v(D,3)
    n=v(D,p)
    if n>=12:
        for a,b,c in product(range(p**2),range(p),range(p**3)):
            R=shift(T,a,b,c)
            w=[p**k for k in (1,2,3,4,6)]
            if all(t%m==0 for t,m in zip(R,w)):
                T=tuple(t//m for t,m in zip(R,w))
                assert inv(T)[2]*p**12==D
                n-=12
                break
    if n==0:return 0,'good'
    if inv(T)[0]%p:return 1,'mult'
    if p==3 and i==2 and abs(d)==3:
        assert h%3==0 and q%3!=0
        return 2,'ramified twist of mult'
    for h1,h2,h3 in product(range(p**2),range(p),range(p**3)):
        t=shift(T,h1,h2,h3)
        a,b,c,k,e=[v(x,p) for x in t]
        if min(a,b,c,k,e)<1:continue
        A,B,D,G,H=inv(t)
        assert A==inv(T)[0] and B==inv(T)[1] and v(D,p)==n
        if e==1:return n,'II'
        if v(H,p)==2:return n-1,'III'
        if v(G,p)==2:return n-2,'IV'
        if min(c,k)<2 or e<3:continue
        u,w,z=t[1]//p,t[3]//p**2,t[4]//p**3
        if (u*u*w*w-4*w**3-4*u**3*z-27*z*z+18*u*w*z)%p:return n-4,'I0*'
        if b<2 or k<3 or e<4:continue
        if v(G,p)==4:return n-6,'IV*'
        if c<3 or e<5:continue
        if k==3:return n-7,'III*'
        if e==5:return n-8,'II*'
    raise ValueError(i,d,p,T)
def trace(T,q):
    a,b,c,d,e=T
    return q-sum(((2*y+a*x+c)**2-((a*x+c)**2+4*(x**3+b*x*x+d*x+e)))%q==0 for x in range(q) for y in range(q))
@lru_cache(None)
def divisors(N):return [k for k in range(1,N+1) if N%k==0]
def genus(N):
    index=N
    for p in (2,3):
        if N%p==0:index+=index//p
    cusps=sum(sum(gcd(k,m)==1 for k in range(m)) for d in divisors(N) for m in [gcd(d,N//d)])
    a=sum((x*x+1)%N==0 for x in range(N))
    b=sum((x*x+x+1)%N==0 for x in range(N))
    g=12+index-6*cusps-3*a-4*b
    assert g>=0 and g%12==0
    return g//12
@lru_cache(None)
def new(N):
    n=genus(N)-sum(len(divisors(N//d))*new(d) for d in divisors(N) if d<N)
    assert n>=0
    return n
def check():
    levels=[3,6,9,18,27,54,96,288,864]
    primes=(5,7,11,13,17,19)
    seen=set()
    dims=Counter()
    for i,D in enumerate(twists):
        for d in D:
            e,t=cond(i,d,2);f,u=cond(i,d,3)
            N=2**e*3**f
            assert N in levels
            V=tuple(trace(tw(i,d),q) for q in primes)
            assert V not in seen
            seen.add(V)
            dims[N]+=1
            print(N,i+1,d,t,u,V)
    assert len(seen)==22
    for N in levels:
        n=new(N)
        print('level',N,'genus',genus(N),'new',n,'rational',dims[N])
        assert dims[N]==n-(4 if N==864 else 0)
    # Extra CM model cannot be a permitted twist of any of the seven.
    B=tuple(trace(curves[-1],q) for q in primes)
    assert all(tuple(abs(z) for z in B)!=tuple(abs(trace(C,q)) for q in primes) for C in M)
if __name__=='__main__':check()
