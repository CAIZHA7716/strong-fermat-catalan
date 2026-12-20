"""Common domain for binary cubic restrictions; no external libraries."""
from math import gcd,isqrt
from itertools import product
from collections import Counter
from struct import Struct
from pathlib import Path
import sys,time
if not __debug__:raise RuntimeError('keep assertions')
fmt=Struct('<ii i q q i')
def records(name):
    return fmt.iter_unpack(Path(name+'.bin').read_bytes())
def invs(f):
    a,b,g,d=f
    return b*b-a*g,a*d-b*g,g*g-b*d
def disc(f):
    U,V,W=invs(f)
    return V*V-4*U*W
def form(f,x,y):
    a,b,g,d=f
    return ((a*x+3*b*y)*x+3*g*y*y)*x+d*y*y*y
def hess(f,x,y):
    U,V,W=invs(f)
    return (U*x-V*y)*x+W*y*y
def pol(f,u,v):
    a,b,g,d=f
    x,y=u
    return v[0]*(a*x*x+2*b*x*y+g*y*y)+v[1]*(b*x*x+2*g*x*y+d*y*y)
def transform(f,u,v):
    return (form(f,*u),pol(f,u,v),pol(f,v,u),form(f,*v))
def plus(u,v,k=1):
    return (u[0]+v[0]*k,u[1]+v[1]*k)
def scale(k,v):
    return k*v[0],k*v[1]
def det(u,v):
    return u[0]*v[1]-v[0]*u[1]
def dot(u,v):
    return u[0]*v[0]+u[1]*v[1]

def lift(f,e,w,k,q,Q,g=1):
    # F(e+k w)=0 mod g*q. Its derivative divided by g is a unit mod q.
    v=plus(e,w,k)
    assert form(f,*v)%(q*g)==0 and gcd((3//g)*pol(f,v,w),q)==1
    n=q
    while n<Q:
        n=min(Q,n*n)
        k=(k-(form(f,*v)//g)*pow((3//g)*pol(f,v,w),-1,n))%n
        v=plus(e,w,k)
    assert form(f,*v)%(g*Q)==0 and gcd(hess(f,*v),Q)==1
    # Row (y,-x) has a primitive kernel containing v modulo Q.
    return (v[1],-v[0],Q)
def small(f,p,Q):
    g=3 if p==3 else 1
    if p==3 and (f[0]%3 or f[3]%3):return []
    out=[]
    for i in range(p+1):
        e,w,z=((1,0),(0,1),i) if i<p else ((0,1),(1,0),0)
        v=plus(e,w,z)
        if form(f,*v)%(p*g) or hess(f,*v)%p==0:continue
        out.append(lift(f,e,w,z,p,Q,g))
    return out
def ordinary(f,n,swap,h):
    if swap:f=f[::-1]
    U,V,W=invs(f)
    assert gcd(6*U,n)==1
    l=V*pow(2*U,-1,n)%n
    e,w=(1,0),(l,1)
    a,b,z,d=transform(f,e,w)
    if z%n or d%n or gcd(3*b,n)>1:return []
    k=-a*pow(3*b,-1,n)%n
    u,v,m=lift(f,e,w,k,n,n**h)
    return [(v,u,m) if swap else (u,v,m)]
def groups(f,c,h=5):
    assert disc(f)==4*c and abs(c)>=1
    n=abs(c)
    for p in (2,3):
        r=1
        while n%p==0:n//=p;r*=p
        if r>1:
            yield small(f,p,r**h//(3 if p==3 else 1))
    if n>1:
        U,V,W=invs(f)
        k=gcd(n,U)
        while k!=gcd(n,k*k):k=gcd(n,k*k)
        if k>1:
            if gcd(W,k)>1:yield [];return
            yield ordinary(f,k,True,h)
        if n//k>1:yield ordinary(f,n//k,False,h)

def build(rows):
    # Triangular lattice basis x=G*t, y=S*t (mod H).
    G,H,S=1,1,0
    for a,b,m in rows:
        assert gcd(a,b,m)==1 and gcd(m,G*H)==1
        v=gcd(m,b)
        h=m//v
        j=(-a*G*pow(b//v,-1,h))%h
        S=S*v
        S+=H*((j-S)*pow(H,-1,h)%h)
        G*=v
        H*=h
        S%=H
    u,w=(G,S),(0,H)
    while True:
        if dot(u,u)>dot(w,w):u,w=w,u
        m=dot(u,u)
        h=dot(u,w)
        if abs(2*h)<=m:break
        w=plus(w,u,-((2*h+m)//(2*m)))
    assert abs(det(u,w))==G*H
    assert all((a*x+b*y)%m==0 for a,b,m in rows for x,y in (u,w))
    return u,w
def lattices(f,c,h=5):
    m=abs(c)**h
    g=gcd(3,c)
    for rows in product(*groups(f,c,h)):
        u,v=build(rows)
        assert abs(det(u,v))*g==m
        J=transform(f,u,v)
        assert all(j% (m//g)==0 for j in J) and J[0]%m==J[3]%m==0
        # Ordinary integer coefficients of F(Ux+Vy)/m
        poly=(J[0]//m,3*J[1]//m,3*J[2]//m,J[3]//m)
        yield u,v,poly

def crt_ceiling(a):
    # smallest z>=0 with z^3>=a
    if not a:return 0
    x=1<<((a.bit_length()+2)//3)
    while True:
        y=(2*x+a//(x*x))//3
        if y>=x:return x+(x**3<a)
        x=y
def bounds(f,c,u,h=5,b_cap=2**141):
    # t=|c|^(1/6), L=||P u||, R=||P v||. t0<=t, L^2<=l2, R^2<=r2.
    m=abs(c)**h
    g=gcd(3,c)
    M=m//g
    t2=max(1,crt_ceiling(abs(c))-1)
    t0=isqrt(t2)
    l2=2*crt_ceiling(form(f,*u)**2)+abs(hess(f,*u))//t2+1
    r2=2*crt_ceiling(m*m)+b_cap//t2+1
    L=isqrt(l2)+1
    # |y| <= L R/(tM), where v = x*u + y*w.
    top=isqrt(l2*r2//(t2*M*M))
    # If R <= 8g/t or R^2 <= 2g L / t, use direct tests up to 'small'.
    small=isqrt(l2*max(64*g*g,2*g*L*t0)//(t0**4*M*M))
    return top,min(top,small)
def items(names=('forms','zero')):
    for name in names:
        for a,b,z,d,c,m in records(name):
            f=(a,b,z,d)
            assert disc(f)==4*c
            yield f,c,m
def reduced(f,c):
    return f[0]==0 or 27*f[0]**4<=256*abs(c) and 3*invs(f)[0]**2<=4*abs(c)
def chart():
    t=time.perf_counter()
    d=Counter()
    largest=[]
    for f,c,mask in items():
        d['forms']+=1
        if abs(c)==1:d['units']+=1
        if not reduced(f,c):continue
        d['reduced']+=1
        for u,v,J in lattices(f,c):
            d['lattices']+=1
            top,low=bounds(f,c,u)
            d['max '+str(top.bit_length()//10)]+=1
            if top:d['CF or small']+=1
            if low:largest.append((low,top,c,f))
            if J[0]==0:d['vertical']+=1
            if abs(J[0])==1:d['horiz']+=1
    print(d)
    print('direct required',len(largest),sorted(largest,reverse=True)[:6])
    print('elapsed',time.perf_counter()-t)
if __name__=='__main__':chart()
