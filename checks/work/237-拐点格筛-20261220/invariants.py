"""Homogeneous forms, integer operations only. PSS numbering."""
from model_input import F,invariant,val,derivative,recover,permutations,sign,exact
from collections import Counter,defaultdict
from fractions import Fraction as Q
if not __debug__:raise RuntimeError
def add(*args):
    result=Counter()
    for a in args:result.update(a)
    return {v:q for v,q in result.items() if q}
def times(*args):
    out={(0,0,0):1}
    for a in args:
        if type(a) is int:a={(0,0,0):a}
        f=Counter()
        for (i,j,k),c in out.items():
            for (x,y,z),t in a.items():f[i+x,j+y,k+z]+=t*c
        out={v:b for v,b in f.items() if b}
    return out
def divexact(f,n):return {v:exact(c,n) for v,c in f.items()}
def det(a):
    return add(*(times(sign(g),*(v[j] for v,j in zip(a,g))) for g in permutations(range(len(a)))))
def forms(f):
    A=[[derivative(derivative(f,i),j) for j in range(3)] for i in range(3)]
    p=divexact(det(A),-54)
    r=[derivative(p,i) for i in range(3)]
    q=divexact(det([a+[v] for a,v in zip(A,r)]+[r+[{}]]),9)
    return p,q
def vp(v,p):
    if v==0:return 10000
    a=0
    while v%p==0:a+=1;v//=p
    return a
def num(i):
    f=F[i];a=invariant(f)
    h,k=forms(f)
    assert all(sum(v)==6 for v in h) and all(sum(v)==14 for v in k)
    return f,h,k,1728*a
if __name__=='__main__':
    for i in range(1,11):
        f,h,k,g=num(i)
        print(i,g,len(h),len(k),max(map(abs,h.values())),max(map(abs,k.values())))
