"""Only necessary conditions on the Frey traces, configurable prime."""
from pathlib import Path
from runpy import run_path
from math import gcd,isqrt,prod
from functools import lru_cache
if not __debug__:raise RuntimeError('enable assertions')
top=Path(__file__).resolve().parents[2]
prev=run_path(str(top/'thirteen-sieve-bands.py'))
M=prev['MODELS']; D=prev['TWISTS']
prime=prev['prime'];bits=prev['bits']
plan=prev['plan'];split=prev['split']
def moduli(n,p):return [q for q in range(5,n+1) if q!=p and prime(q)]
@lru_cache(None)
def char(q):
    L=[-1]*q
    for x in range(1,q):L[x*x%q]=1
    L[0]=0
    return L
@lru_cache(None)
def traces(q):
    L=char(q)
    return tuple(-sum(L[((a*x+c)**2+4*(x**3+b*x*x+d*x+e))%q] for x in range(q))
                 for a,b,c,d,e in M)
class Local:
    def __init__(self,p,q,mult=False):
        assert p>=7 and prime(p) and q!=p and q>=5 and prime(q)
        self.q=q; self.p=p
        L=char(q)
        c=[x**3%q for x in range(q)]
        T=traces(q)
        key=self.key=[t*L[d%q]%p for t in T for d in D]
        # Use any sign of a, so the two signs of d give identical projected columns.
        B=[[0]*q for _ in range(p)]
        for a in range(1,q):
            val=-sum(L[(x-2*a)%q] for x in c)
            B[val%p][a*a%q]|=1
        for b in range(1,q):
            val=-sum(L[(y+3*b*x)%q] for x,y in enumerate(c))
            B[val%p][c[b]]|=1<<b
        square=[(x*x%q,pow(x,6,q),L[x]) for x in range(1,q)]
        for u in range(1,q-1):
            val=-sum(L[(y+u*(3*x-2))%q] for x,y in enumerate(c))
            k=u*u*(u+1)%q
            for t,r,h in square:B[val*h%p][k*r%q]|=1<<(u*t%q)
        assert all(B[v]==B[v*L[-1]%p] for v in range(p))
        Z=(1<<q)-1
        A=sum(1<<(-x*x%q) for x in range(1,(q+1)//2)) # b = -X^2 at a node
        for v in range(p):
            B[v][0]=Z if not mult else A if v in ((q+1)%p,(-q-1)%p) else 0
        self.B=B
        self.rhs=[pow(t,p,q) for t in range(q)]
        self.lists=[[B[t][c] for c in self.rhs] for t in key]
        self.ns=[sum(bool(x) for x in a) for a in self.lists]
    def row(self,z,i):
        return self.lists[i][z%self.q]
    def test(self,z,i):
        return bool(self.row(z,i))
def table(p,n,mult=False):return [Local(p,q,mult) for q in moduli(n,p)]
def pool(i,U,L):
    good=(1<<(2*U))-1
    for loc in L:
        q=loc.q
        if loc.ns[i]==q:continue
        B=sum(1<<j for j in range(q) if loc.test(j-U,i))
        good &= B*(((1<<(q*((2*U+q-1)//q)))-1)//((1<<q)-1))
        if not good:break
    for k,x in enumerate(good.to_bytes((2*U+7)//8,'little')):
        for bit in bits(x):
            c=8*k+bit-U
            if 1<abs(c)<U:yield c
def compare(p,L):
    ts=run_path(str(top/'trace_sieve.py'))
    for x in L:
        if x.q>41:break
        old=ts['table'](x.q,p)
        for i in range(28):
            for c in range(1,x.q):
                v=old[pow(c,p,x.q)]
                assert tuple(bits(x.row(c,i)))==v[2*i]==v[2*i+1]
    for i in range(28):
        assert list(pool(i,503,L))==[c for c in range(-502,503) if abs(c)>1 and all(x.test(c,i) for x in L)]
    assert any(all(x.row(1,i)>>((-2)%x.q)&1 for x in L) for i in range(28))

