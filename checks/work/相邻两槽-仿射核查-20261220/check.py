"""Exact comparison over real cones, including equalities.
The original joint.lines and the new raw are evaluated symbolically.
No sampled heights or floating point comparisons enter."""
from pathlib import Path
from itertools import product
from math import gcd,lcm
from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
import sys
from affine import raw
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'相邻频率-行列式-20261220'))
from joint import lines
if not __debug__:raise RuntimeError("assertions required")
def unit(i):
    return tuple(int(i==j) for j in range(4))
def neg(a):return tuple(-x for x in a)
def dot(a,b):return sum(x*y for x,y in zip(a,b))
def prim(v):
    w=lcm(*(x.denominator for x in v))
    t=tuple(int(w*x) for x in v)
    g=gcd(*t)
    return tuple(x//g for x in t) if g else t
@lru_cache(None)
def restrict(V,a):
    pos=[];neg=[];zero=[]
    for v in V:
        b=dot(a,v)
        if b>0:pos.append((v,b))
        elif b<0:neg.append((v,b))
        else:zero.append(v)
    out=set(zero)
    out.update(v for v,_ in pos)
    for v,b in pos:
        for w,c in neg:
            out.add(prim(tuple(b*y-c*x for x,y in zip(v,w))))
    return tuple(sorted(out))
def feasible(V,strict):
    return bool(V) and all(any(dot(a,v)>0 for v in V) for a in strict)
class Split(Exception):pass
def nonneg(a):
    a=prim(a)
    s=[dot(a,v) for v in cone]
    if min(s)>=0:return True
    if max(s)<0:return False
    left=restrict(cone,a)
    if not feasible(left,opened):return False
    raise Split((left,opened),(restrict(cone,neg(a)),opened+(neg(a),)))
def make(x):
    if isinstance(x,Expr):return x
    assert isinstance(x,(int,Q))
    return Expr((0,0,0,x))
class Expr:
    def __init__(self,c):self.c=c
    def __add__(self,o):return Expr(tuple(a+b for a,b in zip(self.c,make(o).c)))
    __radd__=__add__
    def __neg__(self):return Expr(neg(self.c))
    def __sub__(self,o):return self+-make(o)
    def __rsub__(self,o):return make(o)+-self
    def __mul__(self,o):
        if isinstance(o,Expr):
            if not any(self.c[:3]):return o*self.c[3]
            assert not any(o.c[:3])
            o=o.c[3]
        assert isinstance(o,(int,Q))
        v=tuple(o*x for x in self.c)
        return Expr(v) if any(v[:3]) else Q(v[3])
    __rmul__=__mul__
    def __ge__(self,o):return nonneg((self-o).c)
    def __le__(self,o):return nonneg((o-self).c)
    def __gt__(self,o):return not (self<=o)
    def __lt__(self,o):return not (self>=o)
d,e,t=(Expr(unit(i)) for i in range(3))
def boundaries():
    for sign in (1,-1):
        V=(unit(0),tuple(sign*x for x in unit(1)),unit(2),unit(3))
        yield V,(unit(3),)
def third(k,j,h):
    if not h:return 0
    b=4*t
    if h==2:return min(2*min(b,d),e+b)-b
    y=min(b,d)
    if k*j:
        y=max(1,min(d,2+b))
        if (k,j)==(1,2) and 2*t<=d and e<=0 and d>=e+Q(3,2):
            y=min(2+b,d+1,d+b-2*e)
    return y-2*t
def check(p,k,j,h):
    global cone,opened
    pending=list(boundaries())
    C=Counter()
    while pending:
        cone,opened=pending.pop()
        assert feasible(cone,opened)
        C['max']=max(C['max'],len(cone))
        try:
            old=min(l(t) for l in lines(p,k,j,d,e,t,h))
            new=Q(1,p)*raw(p,k,j,d,e,t)-Q(k+j,2)*t+Q(1,p*p)*third(k,j,h)
            delta=make(old-new).c
            assert all(dot(delta,v)==0 for v in cone),(p,k,j,h,cone,delta)
            C['pieces']+=1;C['checks']+=len(cone)
        except Split as z:
            pending.extend(z.args)
    return C
if __name__=='__main__':
    count=Counter()
    for p,h in ((2,0),(3,0),(2,1),(2,2)):
        for k,j in product(range(3),repeat=2):
            c=check(p,k,j,h)
            print('slot',p,k,j,h,'pieces',c['pieces'],'rays',c['checks'],'largest',c['max'])
            count['cases']+=1
            for a in ('pieces','checks'):count[a]+=c[a]
    print('PASS',dict(count))
