"""General Klein-curve formulas at p=7. Only use small models 4..10 as targets."""
from pathlib import Path
import sys
base=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(base/'237-拐点格筛-20261220'))
from invariants import F,forms,val,vp,Q,times,add,derivative,det,invariant
sys.path.insert(0,str(base/'2311-Klein-二坐标-20261220'))
from models import params,names
from math import gcd,lcm,comb
from itertools import product
from collections import Counter
if not __debug__:raise RuntimeError('enable assertions')
def poly(L):
    return {tuple(map(int,f'{i:03d}')):v for i,v in L.items() if v}
def prim(f):
    k=lcm(*(Q(v).denominator for v in f.values()))
    g={t:int(k*v) for t,v in f.items() if v}
    h=gcd(*g.values())
    return {t:v//h for t,v in g.items()}
def hk(a,b):
    return poly({400:a,301:7*b,220:3,202:-3*a*a,112:-6*b,103:-5*a*b,31:2,22:3*a,13:2*a*a,4:-4*b*b})
def rev(a,b):
    return poly({400:-a*a,40:a*(3*a**3+19*b*b),4:3,22:6*a*a,202:6*a,
                 220:-6*(a**3+6*b*b),121:-12*a*b,112:18*b,310:2*a*b,301:-12*b,
                 31:-2*(4*a**3+21*b*b),130:2*a*a*b,13:-8*a})
def sub(f,u,v,w):
    L=[poly(dict(zip((100,10,1),r))) for r in zip(u,v,w)]
    return add(*(times({(0,0,0):r},*[l for j,l in zip(i,L) for _ in range(j)]) for i,r in f.items()))
def lin(*U):
    A,V=zip(*U)
    return tuple(sum(a*b for a,b in zip(A,col)) for col in zip(*V))
def vec(j):return tuple(int(i==j) for i in range(3))
def standardize(f,v):
    assert val(f,v)==0
    du=[val(derivative(f,i),v) for i in range(3)]
    i=next(i for i in range(3) if du[i])
    w=vec(i)
    for j in range(3):
        u=lin((1,vec(j)),(-Q(du[j],du[i]),w))
        g=sub(f,u,v,w)
        if g.get((2,2,0)):break
    a=g[2,2,0];c=g[0,3,1]
    e=g.get((3,1,0),0)
    u=lin((1,u),(-Q(e,2*a),v))
    h=sub(f,u,v,w)
    assert not h.get((3,1,0),0)
    w=lin((1,w),(-Q(h.get((1,2,1),0),2*a),u))
    h=sub(f,u,v,w)
    w=lin((1,w),(-Q(h.get((0,2,2),0),3*c),v))
    w=lin((Q(2*a,3*c),w))
    h={q:Q(3*r,a) for q,r in sub(f,u,v,w).items()}
    w=lin((1,w),(h.get((4,0,0),0)*Q(1,2),v))
    h={q:Q(3*r,a) for q,r in sub(f,u,v,w).items()}
    return u,v,w,Q(a,3),h

P=[(0,1,0),(1,1,1),(1,-1,0),(0,1,0),(0,0,1),(0,0,1),(1,0,0)]
def quotient3(a,b,r):
    assert r**3+a*r+b and 3*r**4+6*a*r*r+12*b*r-a*a==0
    return a-10*(3*r**2+a),b-14*(5*r**3+3*a*r+2*b)
def verify():
    assert quotient3(*params[0],0)==(0,-54)
    assert quotient3(*params[1],-3)==(-459,3834)
    assert pow(3,3,7)==6 and pow(-1,3,7)==6
    print("model reference w A B factor columns")
    for j,(v,t) in enumerate(zip(P,[1,Q(1,6),1,Q(1,2),-1,Q(-1,3),Q(-1,6)]),4):
        i=0 if j==4 else (1 if j==10 else j-3)
        a,b=params[i] if j!=10 else quotient3(*params[1],-3)
        u,v,w,f,h=standardize(F[j],v)
        a*=t**2;b*=t**3
        assert f and h==hk(a,b)
        assert sub(F[j],u,v,w)=={q:f*r for q,r in hk(a,b).items()}
        assert sum(u[k]*(v[(k+1)%3]*w[(k+2)%3]-v[(k+2)%3]*w[(k+1)%3]) for k in range(3))
        print(j,names[i]+('^- ' if j==10 else '+'),t,a,b,f,*[','.join(map(str,l)) for l in [u,v,w]])
if __name__=='__main__':verify()
