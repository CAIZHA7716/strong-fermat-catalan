"""Test the necessary valuation at primitive points of a ternary quartic."""
from klein7 import *
from functools import lru_cache
@lru_cache(None)
def row(i,x,p):
    return tuple((j,comb(i,j)*p**j*x**(i-j)) for j in range(i+1) if x or i==j)
@lru_cache(None)
def translate(i,j,x,y,p):
    return tuple(((a,b),u*v) for a,u in row(i,x,p) for b,v in row(j,y,p))
def sub2(f,x,y,p):
    T=Counter()
    for (i,j),w in f.items():
        for q,r in translate(i,j,x,y,p):T[q]+=w*r
    return {k:v for k,v in T.items() if v}
def box(G,p):
    assert G and all(vp(u,p)<10000 for u in G.values())
    z=vp(G.get((0,0),0),p)
    t=min(vp(u,p) for u in G.values())
    if t==z and all(vp(u,p)>z for k,u in G.items() if k!=(0,0)):return z,z
    return t,10000
def chart(f,k):return {(a[(k+1)%3],a[(k+2)%3]):v for a,v in f.items()}
def candidates(G,p,e):
    f,h,k=G
    if box(f,p)[1]!=10000:return False
    l,r=box(h,p);u,v=box(k,p)
    s=max(-e,min(7*l,3*u-e));t=min(7*r,3*v-e)
    assert s+42<9900
    return (s+(7*(-e)-s)%42)<=t
def solve(f,p,L=9):
    h,k=forms(f)
    e=vp(1728*invariant(f),p)
    stats=Counter()
    def rec(G,lev):
        if lev==L:return False
        for x,y in product(range(p),repeat=2):
            stats[lev]+=1
            g=sub2(G[0],x,y,p)
            if box(g,p)[1]!=10000:continue
            H=[g]+[sub2(T,x,y,p) for T in G[1:]]
            if not candidates(H,p,e):continue
            if not rec(H,lev+1):return False
        return True
    ok=all(rec([chart(g,m) for g in (f,h,k)],0) for m in range(3))
    return ok,list(stats.values())

def exponents(f,p):
    h,k=forms(f)
    e=vp(1728*invariant(f),p)
    out=set()
    for m in range(3):
        for x,y in product(range(p),repeat=2):
            G=[sub2(chart(l,m),x,y,p) for l in (f,h,k)]
            if box(G[0],p)[1]!=10000:continue
            l,r=box(G[1],p);u,v=box(G[2],p)
            s=max(-e,min(7*l,3*u-e));t=min(7*r,3*v-e)
            assert t<9900
            out.update(x//7 for x in range(s+(-7*e-s)%42,t+1,42))
    return sorted(out)
def verify():
    for i in range(1,7):
        g=hk if i==1 else rev
        f=prim(g(*params[i]))
        ok,stats=solve(f,2,8)
        assert ok
        print('excluded',names[i],g.__name__,2,stats)
    print('model g v2(d) v3(d) v7(d) d sixth_root')
    for j,want in enumerate((1,72,-12,4,8,8,Q(1,2)),4):
        f=F[j];g=1728*invariant(f)
        d=Q(1 if g<0 else -1)
        pp=(2,3,7)
        b=abs(g)
        D=[]
        for p in pp:
            b//=p**vp(b,p)
            z,=exponents(f,p)
            D.append(z); d*=Q(p)**z
        assert b==1 and d==want
        V=-g*d**7
        assert V.denominator==1 and V>0
        n=1
        for p in pp:n*=p**(vp(int(V),p)//6)
        assert V==n**6
        print(j,g,*D,d,n)
if __name__=='__main__':verify()
