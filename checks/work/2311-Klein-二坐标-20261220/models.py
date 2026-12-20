"""Fisher, On families of n-congruent elliptic curves, Theorem 1.4.
Homogeneous polynomial keys are sorted tuples of variable indices.
The integral polynomial called Cstar is 2^18 times the invariant c4.
"""
from math import gcd,prod
from itertools import combinations_with_replacement as mons, combinations,product,permutations
from functools import lru_cache
from fractions import Fraction as Q

if not __debug__:raise RuntimeError("Assertions required")
base=((0,0,1,0,-7),(1,-1,0,12,8),(0,1,0,-2,0),(0,0,0,3,0),
      (0,0,0,-3,6),(0,0,0,-24,48),(0,0,0,24,-16))
names=('27a','54a','96a','288a','864a','864b','864c')
params=((0,2),(21,26),(-21,20),(3,0),(-3,6),(-6,6),(6,-2))
labels=[k+s for k in names for s in 'FG']
I=range(5)
identity=tuple(tuple(int(i==j) for j in I) for i in I)
def checkcurves():
    for (a1,a2,a3,a4,a6),(a,b),t in zip(base,params,(Q(-2,3),Q(4,3),3,1,1,Q(1,2),Q(1,2))):
        v=a1*a1+4*a2
        w=a1*a3+2*a4
        u=a3*a3+4*a6
        assert 48*a==(24*w-v*v)*t*t and 864*b==(v**3-36*v*w+216*u)*t**3
checkcurves()
def raw(k):
    if k=='K':return {tuple(sorted([i,i,(i+1)%5])):1 for i in I},1
    a,b=params[names.index(k[:-1])]
    D=4*a**3+27*b*b
    if k[-1]=='F':
        c=dict(vvv=1,vvz=a,vxx=-2*a,vxy=4*a,vxz=-6*b,vyy=a,vyz=6*b,vzz=a*a,
               www=-1,wwz=a,wxx=-4*a,wxz=-12*b,wzz=a*a,xxx=-2*b,xxy=3*b,xxz=2*a*a,
               xyy=6*b,xzz=4*a*b,yyy=b,yyz=-a*a,yzz=a*b,zzz=2*b*b)
        psi=-4*D*D
    else:
        assert k[-1]=='G'
        c=dict(vvz=1,vwy=2,vxy=4,wwx=2,wwz=-a,wxx=2,wyy=-2*a,wyz=-6*b,
               xxx=6,xxz=-6*a,xzz=2*a*a,yyy=b,yyz=-2*a*a,yzz=-5*a*b,zzz=-b*b)
        psi=8*D
    return {tuple('vwxyz'.index(t) for t in m):v for m,v in c.items() if v},psi
def add(D,C,w=1):
    for k,v in C.items():
        z=D.get(k,0)+v*w
        if z:D[k]=z
        else:D.pop(k,None)
    return D
def divide(F,n):
    assert n and all(v%n==0 for v in F.values())
    return {k:v//n for k,v in F.items()}
def mul(F,G):
    P={}
    for r,a in F.items():
        for s,b in G.items():
            k=tuple(sorted(r+s))
            P[k]=P.get(k,0)+a*b
    return {k:v for k,v in P.items() if v}
def subst(F,M):
    vec=[{(i,):v for i,v in enumerate(row) if v} for row in M]
    D={}
    for m,a in F.items():
        A={():a}
        for i in m:A=mul(A,vec[i])
        add(D,A)
    return D
def at(F,x):
    return sum(v*prod(x[j] for j in k) for k,v in F.items())
def diff(F,i):
    return {m[:m.index(i)]+m[m.index(i)+1:]:m.count(i)*a for m,a in F.items() if i in m}
def hess(F):
    return [[diff(diff(F,i),j) for j in I] for i in I]
@lru_cache(None)
def signed(n):
    return [(s,(-1)**sum(1 for i,j in combinations(range(n),2) if s[i]>s[j])) for s in permutations(range(n))]
def det(M):
    return sum(w*prod(M[i][j] for i,j in enumerate(s)) for s,w in signed(len(M)))
def detpol(M):
    D={}
    for s,w in signed(len(M)):
        A={():w}
        for i,j in enumerate(s):A=mul(A,M[i][j])
        add(D,A)
    return D
def invariants(F):
    A=hess(F)
    H=detpol(A)
    B=hess(H)
    C={}
    # Laplace expansion into 2 x 2 blocks from A and 3 x 3 blocks from B.
    for u in combinations(I,2):
        for v in combinations(I,2):
            a=detpol([[A[i][j] for j in v] for i in u])
            b=detpol([[B[i][j] for j in I if j not in v] for i in I if i not in u])
            add(C,mul(a,b),(-1)**(sum(u)+sum(v)+1))
    return H,C
def minors(F):
    A=hess(F)
    return [detpol([[A[i][j] for j in I if j!=v] for i in I if i!=u]) for u,v in mons(I,2)]
def vp(t,p):
    if t==0:return 100000
    e=0
    while t%p==0:t//=p;e+=1
    return e
def content(P):
    return gcd(*P.values())
@lru_cache(None)
def model(k):
    import json
    from pathlib import Path
    F,D=raw(k)
    if k=='K':return F,D
    t,M=json.loads(Path(__file__).with_name('change.json').read_text())[k]
    q=D*det(M)**3
    assert q%t**5==0 and q
    return divide(subst(F,M),t),q//t**5
@lru_cache(None)
def Cstar(k):
    return invariants(model(k)[0])[1]
if __name__=='__main__':
    for k in ['K']+labels:
        F,psi=model(k)
        H,C=invariants(F)
        print(k,psi,[vp(psi,p) for p in (2,3,11)],len(H),len(C),content(H),content(C),at(C,identity[0]),flush=True)
