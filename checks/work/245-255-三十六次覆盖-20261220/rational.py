"""Common signed quartic test. Uses rational formulas, no rank calculations."""
from pathlib import Path
from fractions import Fraction as F
from math import gcd,isqrt
from runpy import run_path
from map5 import lo
if not __debug__:raise RuntimeError('enable assertions')
f=run_path(str(Path(__file__).resolve().parents[2]/'equal-fifths.py'))
root=f['root'];sqrtq=f['sqrtq'];large=f['large'];valid=f['valid']

def twists():
    for A,B in ((-10,5),(50,125),(-50,125)):
        assert A*A==20*B and A%5==B%5==0
        for c in (A,-A//2):
            if c<0:continue
            m=32 if c==50 else 4
            squares={a*a%m for a in range(m)}
            residues={(-a**4+c*a*a*b*b-B*b**4)%m for a in range(m)
                      for b in range(m) if (a|b)&1}
            assert not residues&squares
            print('C, B, modulus, excluded residues',c,B,m,sorted(residues))
def stages():
    assert 2*F(114,5)<66*lo(2) and 4*16*5**4<2**16
    b=[68]
    while b[-1]>6:b.append((b[-1]+19)//4)
    z=b[-1];cap=isqrt((1<<z)-1)
    S={F(m*m,n*n) for m in range(1,cap+1) for n in range(1,cap+1)
       if gcd(m,n)==1 and root(m**4+10*m*m*n*n+5*n**4)!=None}
    print('starting box',cap)
    yield z,S
    for z in reversed(b[:-1]):
        S={F(1)}|{u for t in S for u in f['children'](t) if large(u)<1<<z}
        assert all(valid(u) for u in S)
        yield z,S

def check():
    twists()
    for k,T in stages():print(k,len(T))
    assert k==68 and T==list(f['stages'](k))[-1][1] and len(T)==8
    a245=[];a255=[]
    for X in sorted(T,key=large):
        s=sqrtq(X)
        u,v=s.numerator,s.denominator
        h=1 if u%2 and v%2 else 2
        print(s,'255 S',h*u,'245 S',u if h==2 else '-')
        if root(h*u)!=None:
            m,n=h*(u+v)//2,h*(u-v)//2
            assert gcd(m,n)==1
            a=root(m**5+n**5)
            assert a and m+n==h*u
            a255.append((m,n,a))
        if h==2 and root(u)!=None:
            m,n=u+v,u-v
            assert gcd(m,n)==1 and m%2 and n%2
            b=root((m**5+n**5)//2)
            assert b and 2*b*b==m**5+n**5
            A,c=(m**5-n**5)//2,-m*n
            assert A**2-b**4==c**5
            a245.append((m,n,A,b,c))
    assert a255==[(1,0,1)] and a245==[(3,-1,122,11,3)]
    print('up to interchange',a255,a245)
if __name__=='__main__':check()
