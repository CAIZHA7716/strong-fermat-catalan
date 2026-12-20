"""Repeat local integrals on a different partition. This tests the integrator, not the mathematical jet estimates."""
import height as H
from height import F,lo,hi,lm,metric
import importlib.util as iu
from pathlib import Path
here=Path(__file__).resolve().parent
spec=iu.spec_from_file_location('piece_checks',here.parent/'相邻频率-行列式-20261220'/'audit.py')
audit=iu.module_from_spec(spec)
spec.loader.exec_module(audit)
scalar=audit.scalar
from functools import lru_cache
from math import lcm
from itertools import product
import eightfull as E
import family as family
import bound11 as B
import quartic
import joint
from collections import Counter
old=joint.joint
calls=Counter()
def collect(f,p,c,e,w=0,t=0,exact=True):
    assert exact
    calls[f,p,F(c),F(e),F(w),t]+=1
    return old(f,p,c,e,w,t)
def check(f,p,c,e,w,t):
    # All branch boundaries for this scalar check are at multiples of 1/(D*w) in z.
    # Work first on a 1/24 grid including c and e denominators; refine on nonlinearity.
    global checks,rows
    T=old(f,p,c,e,w,t)
    def ord(x):
        return sum(k for a,b,k in f.seg if a<=x<b)
    s=-w*metric(t)
    q={F(1),F(p)}
    for a,b,k in f.seg:
        for x in (a,b):
            for d in (1,p,p*p):
                if 1<x/d<p:q.add(x/d)
    m=lcm(c.denominator,e.denominator,24)
    if w:
        for n in range(1,int(m*w*p)+1):
            if w<n/F(m)<w*p:q.add(n/(m*w))
    def one(a,b,k,j,h,depth=0):
        global checks,rows
        assert depth<32
        u,v=(7*a+b)/8,(a+7*b)/8
        x=scalar(p,k,j,h,c,e,w*u)
        y=scalar(p,k,j,h,c,e,w*v)
        r=(x-y)/(u-v)
        t=x-u*r
        for l in range(1,8):
            z=(l*a+(8-l)*b)/8
            checks+=1
            if scalar(p,k,j,h,c,e,w*z)!=r*z+t:
                mid=(a+b)/2
                return one(a,mid,k,j,h,depth+1)+one(mid,b,k,j,h,depth+1)
        rows+=1
        return t*(1/a-1/b)+lm(r,b/a)
    points=sorted(q)
    for a,b in zip(points,points[1:]):
        u=(a+b)/2
        s+=one(a,b,ord(u),ord(u*p),ord(u*p*p))
    delta=abs(s/f.R-T)
    assert delta<F(1,10**15),(p,c,e,w,t,float(delta))
def test():
    global checks,rows
    checks=rows=0
    for ns in (H,E,family,B,quartic):ns.joint=collect
    H.l36()
    H.a18()
    for v,w in product([0,12,13,15,17,19,21],[0,12,13,14,15]):H.bounds(v,w)
    E.l24()
    E.b60()
    print('calls',sum(calls.values()),'unique',len(calls),flush=True)
    for a in calls:check(*a)
    print('integrated pieces',rows,'scalar checks',checks,flush=True)
def identities():
    # Polynomial identities by interpolation. Largest degree 12.
    for x in range(14):
        A=4*x-1
        assert A**3-27*x==(x-1)*(8*x+1)**2
        assert (x*(4*x-1)**3-(4-x)**3)==(x*x-1)*(64*x*x-47*x+64)
        assert (1+4*x)**3-1-3*x==x*(3+8*x)**2
        assert (1+3*x)*(3+8*x+16*x)-3*x*(3+8*x)==3*(1+4*x)**2
        P=x*x-x+1
        Q=x*(x-1)
        D=(x+1)*(2*x-1)*(x-2)
        assert D**2==4*P**3-27*Q**2
        assert (6*x*x-6*x-3)*Q-D*(2*x-1)==2*P**2
        for y in range(14):
            assert 2*(6*x**5*y-60*x**3*y**3+54*x*y**5)==12*x*y*(x*x-y*y)*(x*x-9*y*y)
    print('identities PASS')
if __name__=='__main__':
    identities()
    test()
