"""Reuse the cubic recovery of the 13-full test verbatim, with a fast F_p polynomial root routine for large primes."""
from shells import *
from all import checkone as prior_check, forms, plus, pol, hess, form, build, lift, det, scale, invs, product, crt_ceiling
from finish import candidates,on_y,value,test
from functools import lru_cache
from roots import affine
@lru_cache(maxsize=8192)
def roots(f,p):
    # All simple directions V with H(V) a unit. At 3, check F=0 mod 9.
    U,V,W=invs(f)
    a,b,c,r=f
    choices=[]
    if p>=5 and (V*V-4*U*W)%p==0:
        # F mod p = a unit times L^2*T with independent L,T for any possible target.
        if U%p:
            x,y=(3*b*U+a*V)%p,-a*U%p
        elif W%p:
            x,y=-r*W%p,(3*c*W+r*V)%p
        else:return ()
        if not (x or y):return ()
        if x:choices.append((1,y*pow(x,-1,p)%p))
        else:choices.append((0,1))
    else:
        j=9 if p==3 else p
        # y=1 first, then the missing point at infinity.
        if p<401:choices=[(x,1) for x in range(p) if ((a*x+3*b)*x*x+3*c*x+r)%j==0]
        else:choices=[(x,1) for x in affine(f,p)]
        if a%j==0:choices.append((1,0))
    return tuple((x,y) for x,y in choices if hess(f,x,y)%p and form(f,x,y)%(9 if p==3 else p)==0)
@lru_cache(maxsize=16384)
def directions(f,p,k):
    g=3 if p==3 else 1
    Q=p**k//g
    assert Q>=p
    out=[]
    for x,y in roots(f,p):
        if x==1:e,w,r=(1,0),(0,1),y
        else:
            assert y==1
            e,w,r=(0,1),(1,0),x
        h=lift(f,e,w,r,p,Q,g)
        out.append(h)
    return tuple(out)
def latt(f,z,m,fac):
    data=[]
    for p,k in fac:
        rows=directions(f,p,k)
        if not rows:return
        data.append(rows)
    g=gcd(m,3)
    for sample in product(*data):
        u,v=build(sample)
        assert abs(det(u,v))*g==m
        left=form(f,*u)
        assert left%m==0
        yield u,v,left,g

@lru_cache(maxsize=4096)
def tscale(d):
    b=max(1,crt_ceiling(d)-1)
    return b,isqrt(b)
@lru_cache(maxsize=4096)
def mu9(f):
    return frozenset(form(f,x,y)%9 for x in (-1,0,1) for y in (-1,0,1) if x or y)
def checkone(f,z,N,m,fac,h,stat,ans,logs):
    stat['pairs']+=1
    if m%3 and m%9 not in mu9(f):return
    if m%2 and not ((f[0]|f[3]|(f[1]+f[2])) & 1):return
    stat['local']+=1
    for u,v,left,g in latt(f,z,m,fac):
        stat['lattices']+=1
        M=m//g
        T,t=tscale(abs(z))
        l2=2*crt_ceiling(left*left)+abs(hess(f,*u))//T+1
        B=1<<((h+2)//3)
        r2=2*crt_ceiling(m*m)+B//T+1
        den=T*M*M
        top=isqrt(l2*r2//den)
        if top==0 and abs(left)!=m:
            stat['projection']+=1
            continue
        small=min(top,isqrt(l2*max(64*g*g,2*g*(isqrt(l2)+1)*t)//(t**4*M*M)))
        stat['small']+=small
        stat['cf']+=int(top>small)
        tr=(left,3*pol(f,u,v),3*pol(f,v,u),form(f,*v))
        assert all(j%m==0 for j in tr)
        G=tuple(j//m for j in tr)
        for x,y in set(candidates(G,top,small,z)):
            stat['vectors']+=1
            assert gcd(x,y)==1 and 0<=y<=top
            a0=value(on_y(G,y),x)
            if abs(a0)!=1:continue
            stat['unit']+=1
            w=plus(scale(x,u),v,y)
            assert form(f,*w)==a0*m
            if gcd(*w)!=1:continue
            b=-hess(f,*w)
            if not b or abs(b)>=B or gcd(b,N)!=1:continue
            sq=z*m*m-b**3
            if sq<=0:continue
            a=isqrt(sq)
            if a*a!=sq:continue
            stat['match']+=1
            ans.add((a,b,z*m*m))
            logs.append((f,z,m,w,a,b))
