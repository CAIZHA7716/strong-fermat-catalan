"""Exact Newton polygon edges for the covers used at 2 and 3.
Each pair (constant,slope) is a statement for EVERY u>=0.
Uses rational polynomial coefficients and two expressions for the same fibre.
"""
from fractions import Fraction as Q
from math import comb
from functools import cache
if not __debug__:raise RuntimeError('need assertions')
def trim(x):
    a=list(map(Q,x))
    while a and not a[-1]:a.pop()
    return tuple(a)
def add(*terms):
    z=[0]*max(map(len,terms))
    for t in terms:
        for i,x in enumerate(t):z[i]+=x
    return trim(z)
def mul(*terms):
    a=(Q(1),)
    for t in terms:
        if isinstance(t,(Q,int)):t=(Q(t),)
        z=[0]*(len(a)+len(t)-1)
        for i,u in enumerate(a):
            for j,v in enumerate(t):z[i+j]+=u*v
        a=trim(z)
    return a
def powp(t,n):return mul(*([t]*n))
def diff(f):return trim(i*f[i] for i in range(1,len(f)))
def shift(f,c):
    return trim(sum(f[i]*Q(c)**(i-j)*comb(i,j) for i in range(j,len(f))) for j in range(len(f)))
def vp(a,p):
    if not a:return None
    u,v=abs(Q(a)).as_integer_ratio()
    n=0
    while u%p==0:n+=1;u//=p
    while v%p==0:n-=1;v//=p
    return n
X=(0,1)
L=(1,-1,1)
G=mul((1,1),(-1,2),(-2,1))
P=(12,15,6,1);B=(27,14,3);D=(27,135,144,72,18,2)
maps={'L':(mul(4,powp(L,3)),mul(27,X,X,(-1,1),(-1,1))),
      'A':(powp((-1,4),3),mul(27,X)),
      'B':(mul(4,X,powp(P,3)),mul(-27,B))}
def identities():
    for key,fact in (('L',mul(G,G)),('A',mul((-1,1),(1,8),(1,8))),('B',mul(D,D))):
        A,C=maps[key]
        assert add(A,mul(-1,C))==fact
    # G=(T+1)(2T-1)(T-2)/(T(T-1)) and derivative identities.
    R=mul(X,(-1,1))
    assert add(mul(diff(G),R),mul(-1,G,diff(R)))==mul(2,L,L)
    assert add(mul(2,diff(D),B),mul(-1,D,diff(B)))==mul(48,P,P)
    # B60, shifts x+1 and x+7/3
    assert shift(P,-1)==(2,6,3,1) and shift(B,-1)==(16,8,3)
    assert shift(D,Q(-7,3))==tuple(map(Q,['-5696/243','1681/81','-704/27','116/9','-16/3','2']))
    assert shift(B,Q(-7,3))==(Q(32,3),0,3)
    assert shift(P,Q(-7,3))==(Q(-82,27),Q(10,3),-1,1)
    assert 17**2+2*56**2==81**2 and 3213**2+2*1080**2<3560**2
    # L36 rational-mark factorization: u=X+sqrt(-3), by homogeneity.
    h=mul(12,X,(-1,0,1),(-9,0,1))
    assert h==trim(2*comb(6,i)*(-3)**((5-i)//2) if i%2 else 0 for i in range(7))
    # A18 reciprocal difference (omit common W powers).
    assert add(mul(X,powp((-1,4),3)),mul(-1,powp((4,-1),3)))==mul((-1,0,1),(64,-47,64))
    print('PASS polynomial and derivative identities')
def aff(x):return tuple(map(Q,x if isinstance(x,tuple) else (x,0)))
def lin(x,y,a=1):return tuple(t+a*z for t,z in zip(aff(x),aff(y)))
def ge(a,b,strict=False):
    if a is None:return True
    return a[1]>=b[1] and (a[0]>b[0] if strict else a[0]>=b[0])
def fmt(x):
    a,b=aff(x)
    return str(a)+(('+' if b>0 else '')+str(b)+'u' if b else '')
@cache
def orders(key,p,c):
    A,C=maps[key]
    return [(vp(z,p),vp(z-h,p),vp(h,p)) for z,h in zip(shift(A,c),shift(C,c)+(0,)*(len(A)-len(C)))]
def check(key,p,j,l,c,edges):
    # entries are the orders of j and 1-j at p, then a centre
    # Check all roots of F=A-j*C=(A-C)+(1-j)*C, about x=c.
    coeff=orders(key,p,c)
    assert sum(n for x,n in edges)==len(coeff)-1
    exp=sorted([(aff(x),n) for x,n in edges],reverse=True)
    assert all(ge(x,y,True) for (x,n),(y,m) in zip(exp,exp[1:]))
    start=0
    for x,num in exp:
        end=start+num
        # choose the common lower face line from the known endpoint terms
        def costs(i):
            a,g,b=coeff[i]
            def val(t,z=0):
                return None if t is None else lin(lin(t,z),x,i)
            return [(val(a),val(b,j)),(val(g),val(b,l))]
        level={v for pair in costs(start) for v in pair if v is not None}
        def valid(i,y):
            options=costs(i)
            if i==start or i==end:
                return any((a==y and ge(b,y,True)) or (b==y and ge(a,y,True)) for a,b in options)
            return any(all(ge(t,y,i<start or i>end) for t in pair) for pair in options)
        levels=[z for z in level if all(valid(i,z) for i in range(len(coeff)))]
        assert len(levels)==1,(key,p,j,l,c,x,num,start,costs(start),costs(end),level)
        start=end
    print(key,p,fmt(j),fmt(l),'centre',c,'roots',', '.join(fmt(x)+' ['+str(n)+']' for x,n in exp))
def run():
    identities()
    print('cover p v(j) v(1-j) centre h roots v(x-h) [number], u>=0')
    half=Q(1,2); third=Q(1,3)
    # L: T, 1-T, and inversions; the n>0 checks include 8,9,10.
    for p,q in [(2,5),(3,Q(5,2))]:
        for c in [0,1]:check('L',p,(-8,-1),(-8,-1),c,[((q,half),2),(0,2),((-q,-half),2)])
    check('L',2,0,(2,2),0,[(1,2),(0,2),(-1,2)])
    check('L',2,0,(2,2),2,[((2,1),2),(0,2),(-1,2)])
    for c in [0,1]:check('L',2,(3,3),0,c,[(0,6)])
    for j,l,w in [((3,3),0,half),(0,0,half),(0,2,Q(5,6))]:
        check('L',3,j,l,-1,[(w,6)])
    for c in [-1,half,2]:check('L',3,0,(4,2),c,[(1,4),((Q(3,2),1),2)])
    # A: W
    check('A',2,0,(2,2),1,[((2,2),1),(-3,2)])
    check('A',2,0,(2,2),Q(-1,8),[((-2,1),2),(-3,1)])
    check('A',2,(3,3),0,Q(1,4),[((Q(-5,3),1),3)])
    check('A',2,(-12,-1),(-12,-1),0,[((12,1),1),((-9,-half),2)])
    check('A',3,(3,3),0,1,[(1,3)])
    check('A',3,0,0,1,[(1,3)])
    check('A',3,0,2,1,[(Q(5,3),3)])
    check('A',3,0,(4,2),1,[(2,2),((3,2),1)])
    check('A',3,0,(4,2),Q(-1,8),[(2,1),((Q(5,2),1),2)])
    check('A',3,(-12,-1),(-12,-1),0,[((9,1),1),((Q(-9,2),-half),2)])
    # B: x
    for m in [3,6,9]:
        check('B',2,m,0,0,[(Q(m-2,4),4),(0,6)])
    check('B',2,(12,3),0,0,[((4,3),1),(2,3),(0,6)])
    check('B',2,3,0,-1,[(0,4),(Q(1,4),4),(1,2)])
    check('B',2,(6,3),0,-1,[(0,4),(half,6)])
    check('B',2,0,(2,2),0,[(0,2),(Q(-1,4),8)])
    for r in (1,2,3,4):
        check('B',2,0,2*r if r<4 else (8,2),Q(-7,3),[(min(6,Q(5,2)+r),2),(Q(-1,4),8)])
    for c in (0,Q(-7,3)):
        check('B',2,(-8,-1),(-8,-1),c,[(0 if c==0 else Q(5,2),2),((Q(-5,4),Q(-1,8)),8)])
    check('B',3,(3,3),0,0,[(third,9),((6,3),1)])
    check('B',3,0,0,0,[(third,9),(3,1)])
    check('B',3,0,2,0,[(Q(5,9),9),(1,1)])
    check('B',3,0,(4,2),0,[(Q(3,5),10)])
    for n in range(8,13):
        check('B',3,-n,-n,0,[(Q(3-n,9),9),(3,1)])
    check('B',3,(-13,-1),(-13,-1),0,[((Q(-9,8),Q(-1,8)),8),(-1,1),(3,1)])
    print('PASS all affine Newton polygons over the indicated rays')
if __name__=='__main__':run()

