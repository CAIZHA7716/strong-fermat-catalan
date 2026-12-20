"""Build quartics from short Weierstrass coefficients. No table of quartics or points."""
from itertools import product,permutations
from math import gcd,factorial
from collections import Counter
from functools import cache
from fractions import Fraction as Q
if not __debug__:raise RuntimeError("Run with assertions")
refs=[(0,2),(21,26),(-21,20),(3,0),(-3,6),(-6,6),(6,-2)]
names=['27a','54a','96a','288a','864a','864b','864c']
def quotient3(a,b,r):
    assert 3*r**4+6*a*r*r+12*b*r-a*a==0 and r**3+a*r+b
    return a-10*(3*r*r+a), b-14*(5*r**3+3*a*r+2*b)
def poly(row):
    return {tuple(map(int,f'{i:03d}')):v for i,v in row.items() if v}
def hk(a,b):
    return poly({400:a,301:7*b,220:3,202:-3*a*a,112:-6*b,103:-5*a*b,
                 31:2,22:3*a,13:2*a*a,4:-4*b*b})
def rev(a,b):
    return poly({400:-a*a,310:2*a*b,301:-12*b,220:-6*a**3-36*b*b,202:6*a,130:2*a*a*b,
                 121:-12*a*b,112:18*b,40:3*a**4+19*a*b*b,31:-8*a**3-42*b*b,22:6*a*a,13:-8*a,4:3})
def cases():
    assert quotient3(*refs[0],0)==(0,2*(-3)**3)
    yield names[0]+'+',hk(*refs[0])
    for tag,E in zip(names[2:],refs[2:]):yield tag+'+',hk(*E)
    yield names[1]+'-',hk(*quotient3(*refs[1],-3))
def add(*args):
    z=Counter()
    for a in args:z.update(a)
    return {t:u for t,u in z.items() if u}
def mul(*args):
    f={(0,0,0):1}
    for g in args:
        if type(g) is int:g={(0,0,0):g}
        h=Counter()
        for (i,j,k),c in f.items():
            for (x,y,z),d in g.items():h[i+x,j+y,k+z]+=c*d
        f={t:u for t,u in h.items() if u}
    return f
def content(f):
    return gcd(*f.values())
def cancel(f,n):
    assert all(c%n==0 for c in f.values())
    return {t:c//n for t,c in f.items()}
def col(i):
    return tuple(int(i==j) for j in range(3))
Id=tuple(map(col,range(3)))
def combine(A,B):
    # tuple of columns
    return tuple(tuple(sum(r*s for r,s in zip(a,b)) for a in zip(*A)) for b in B)
def det3(M):
    a,b,c=M
    return sum(a[i]*(b[(i+1)%3]*c[(i+2)%3]-b[(i+2)%3]*c[(i+1)%3]) for i in range(3))
@cache
def image(M,t):
    return tuple(mul(*(dict((col(i),a) for i,a in enumerate(r) if a)
                 for r,n in zip(zip(*M),t) for _ in range(n))).items())
def act(f,M):
    s=Counter()
    for t,a in f.items():
        for u,b in image(M,t):s[u]+=a*b
    return {t:c for t,c in s.items() if c}
def vp(x,p):
    if x==0:return 10**6
    k=0
    while x%p==0:x//=p;k+=1
    return k
def neighbors(p):
    for j in range(3):
        for u in product(range(-(p//2),p-p//2),repeat=2-j):
            # point and plane, pivot j
            v=(0,)*j+(1,)+u
            for point in (False,True):
                A=[list(r) for r in Id]
                if point:
                    for i in range(3):
                        if i==j:A[i]=list(v)
                        else:A[i][i]=p
                else:
                    for i in range(3):A[i][j]=p if i==j else -v[i]
                T=tuple(map(tuple,A))
                assert det3(T)==p**(1+point)
                yield 1+point,T
def sign(t):
    return (-1)**sum(a>b for i,a in enumerate(t) for b in t[i+1:])
@cache
def contractions():
    c=Counter()
    for rows in product(permutations(range(3)),repeat=4):
        u=1
        for r in rows:u*=sign(r)
        key=tuple(sorted(tuple(col.count(j) for j in range(3)) for col in zip(*rows)))
        for t in key:
            for h in t:u*=factorial(h)
        c[key]+=u
    return c
def I(f):
    s=sum(w*f.get(a,0)*f.get(b,0)*f.get(c,0) for (a,b,c),w in contractions().items())
    assert s%5184==0
    return s//5184
def norm(f):
    # 12 times squared Euclidean norm of the symmetric tensor
    return sum(x*x*factorial(i)*factorial(j)*factorial(k)//2 for (i,j,k),x in f.items())
def descend(f,p):
    for e,T in neighbors(p):
        h=act(f,T)
        k=content(h);t=vp(k,p)
        assert k==p**t
        if t*3>4*e:
            H=cancel(h,k)
            yield 4*e-3*t,norm(H),T,k,H
def minimal(f):
    D=content(f)
    g=cancel(f,D);M=Id
    steps=[]
    for p in [2,3]:
        while (h:=min(descend(g,p),default=None)):
            d,_,T,k,g=h
            steps.append((p,d));M=combine(M,T);D*=k
    assert act(f,M)==mul(D,g)
    assert I(f)*det3(M)**4==I(g)*D**3
    return g,M,D,steps
def shears(n=1):
    for i in range(3):
        for j in range(3):
            if j==i:continue
            for k in (-n,n):
                M=[list(t) for t in Id];M[i][j]=k
                yield tuple(map(tuple,M))
@cache
def neighborsR():
    vm=[v for v in product((0,1,-1),repeat=3) if next((t for t in v if t),0)==1]
    from itertools import combinations
    return tuple(M for M in combinations(vm,3) if abs(det3(M))==1)
def contract(g,M=Id):
    score=norm(g)
    while True:
        def trials(Ts):
            for T in Ts:
                h=act(g,T)
                if (c:=norm(h))<score:yield c,T,h
        best=min(trials(shears()),default=None)
        if not best:best=min(trials(neighborsR()),default=None)
        if not best:break
        score,T,g=best
        M=combine(M,T)
    return g,M
def reduce(f):
    g,M,D,_=minimal(f)
    g,M=contract(g,M)
    assert act(f,M)==mul(D,g)
    return g,M,D
def fmt(g):
    return ' '.join(str(i)+str(j)+str(k)+'='+str(c) for (i,j,k),c in sorted(g.items(),reverse=True))
if __name__=='__main__':
    for i,(tag,f) in enumerate(cases(),4):
        g,M,D=reduce(f)
        print(i,tag,I(g),norm(g),det3(M),D,M)
        print(fmt(g))
