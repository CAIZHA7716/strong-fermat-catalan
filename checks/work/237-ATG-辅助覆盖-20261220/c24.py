"""A 24-sheeted denominator comparison via the dual X1(7) parameter.
Outputs a conditional inequality, not a bound on M by itself.
"""
import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'2311-ATG-辅助覆盖-20261220'))
from costs import F,lo,hi,metric,Profile
from math import comb,gcd
from functools import lru_cache
def plus(*args):
    return [sum(t[i] for t in args if i<len(t)) for i in range(max(map(len,args)))]
def times(a,b):
    C=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):C[i+j]+=x*y
    return C
def power(a,d):
    b=[1]
    for j in range(d):b=times(a,b)
    return b
def mul(*a):
    y=[1]
    for x in a:y=times(y,[x] if isinstance(x,int) else x)
    return y
def derivative(a):
    return [i*v for i,v in enumerate(a) if i]
def trim(a):
    while a and not a[-1]:a.pop()
    return a
def by(a,f):
    a=a.copy()
    assert f[-1]==1
    B=[0]*max(0,(len(a)-len(f)+1))
    while len(a)>=len(f):
        j=len(a)-len(f)
        B[j]=a[-1]
        for i,r in enumerate(f):a[i+j]-=r*B[j]
        trim(a)
    return B,a
def digits(a,f,p):
    b=[]
    while a:
        a,r=by(a,f)
        q=gcd(*r)
        i=0
        if q:
            while q%p==0:i+=1;q//=p
        else:i=1000
        b.append(i)
    return b
def norm7(a):return sum(abs(v) for v in a)
x=[0,1];U=[0,-1,1];Q=[1,5,-8,1];P=[1,-1,1]
V=[1,510,-14631,80090,-218058,316290,-253239,131562,-70998,37950,-8955,-522,1]
g=mul(P,plus(power(Q,2),mul(245,Q,U),mul(2401,U,U)))
N=power(g,3)
D=mul(1728,U,power(Q,7))
J=plus(mul(7,derivative(Q),U),mul(derivative(U),Q))
assert power(P,3)==plus(power(Q,2),mul(13,U,Q),mul(49,U,U))
assert trim(plus(N,mul(-1,D)))==power(V,2)
assert trim(plus(mul(3,derivative(g),Q,U),mul(-1,g,J)))==V
assert trim(plus(mul(2,derivative(V),Q,U),mul(-1,V,J)))==power(g,2)
assert trim(plus(mul(4,power(P,3)),mul(-27,power(U,2))))==power(mul([1,1],[2,-1],[-1,2]),2)
def sub(a,u,v,d):
    return plus(*(mul(t,power(u,i),power(v,d-i)) for i,t in enumerate(a)))
for a in (N,D):assert trim(sub(a,[1],[1,-1],24))==a
forms=[(P,2),([1,1],3),([1,1,-1,1],3),([-5,1],7)]
A=[([1000,3,3,3,0],[3,3,3,2,2,2,0]),
   ([1,1,0,5,0,0,0,0,0],[3,2,2,0,2,1,1,1,1,0,1,1,0]),
   ([1,1,0],[3,2,2,0,0]),
   ([6,5,5,4,3,3,2,0,0],[7,7,7,6,6,5,4,4,3,2,4,1,0])]
for (f,p),D0 in zip(forms,A):
    assert (digits(g,f,p),digits(V,f,p))==D0
    assert len(f)==2 or all(sum(a*r**i for i,a in enumerate(f))%p for r in range(p))
assert digits(Q,[-5,1],7)==[2,1000,1,0]

# Binary form Gauss average. K = Q(r), r^2-r+1=0.
def add(a,b):return a[0]+b[0],a[1]+b[1]
def mt(a,b):
    u,v=a;s,t=b
    return (u*s-v*t,u*t+v*s+v*t)
def norm(a):
    u,v=a
    return u*u+u*v+v*v
def binary(a,d):
    # row: (r-(1-r)Z,1-Z)
    def expand(P,u,v):
        b=[(0,0)]*(len(P)+1)
        for j,t in enumerate(P):
            b[j]=add(b[j],mt(t,u))
            b[j+1]=add(b[j+1],mt(t,v))
        return b
    R=[(0,0)]*(d+1)
    for i,y in enumerate(a):
        q=[(y,0)]
        for j in range(i):q=expand(q,(0,1),(-1,1))
        for j in range(d-i):q=expand(q,(1,0),(-1,0))
        R=list(map(add,R,q))
    return R
assert binary(Q,3)==[(8,-3),(0,0),(0,0),(-5,-3)]
assert binary(g,8)==[(0,0),(-1488,-2088),(0,0),(0,0),(5145,0),(0,0),(0,0),(-3576,2088),(0,0)]
def weight(i,d,n,k):
    def intp(l):
        return sum(comb(d-i,j)*(-1)**j*F(l,n)**(i+j+1)/(i+j+1) for j in range(d-i+1))
    return n*(intp(k+1)-intp(k))
def arch(coefs,d,n,logk):
    N=[[norm(y) for y in a] for a in coefs]
    s=F(d,2)-d*logk
    for j in range(n):
        v=[weight(i,d,n,j) for i in range(d+1)]
        w=max(sum(x*y for x,y in zip(Z,v)) for Z in N)
        s+=hi(w)/(2*n)
    return s
def check():
    m=Profile([(1,'1.90',2)])
    sigma=F('1.05359')
    assert m.phi<F('-.39847')
    assert 3*m.isolated(7,6,'4.849',0)>7*sigma
    assert 3*m.isolated(4,3,'2.711',0)>4*F('.95831')
    # Worst charges. At 2 and 3, n=0,7 or n>=14.
    d2=max(24*m.delta,7*sigma+21*m.delta*F(6,7),6*sigma)
    d3=max(12*m.delta,7*sigma+21*m.delta*F(3,7)-4*F('.95831'),3*sigma)
    # At v_7(a)>0 all 24 roots, not 21, reduce to 5.
    # The constant term of V at 5 has order 7 so it loses no digit.
    d=F(7,12)
    rho=min(h-(h%7!=0)+j*d for j,h in enumerate(A[-1][1]))
    assert rho==F(25,4)
    assert min(F(49,8)+1-1,rho)+F(7,4)-2*F(49,12)==-F(7,24)
    d7=max(24*m.delta*F(7,24),21*m.delta/3)
    K=arch([binary(a,24) for a in (N,D,power(V,2))],24,32,lo(3)/4)
    e=K+24*m.phi+d2*hi(2)+d3*hi(3)+d7*hi(7)
    # Rational labels, at most three (reduction at p=2).
    extra=sigma*(hi(2)/3-lo(3)/2-(lo(2)/2-hi(3)/4))
    assert extra<F('-.39847')
    # |g^3| or |1728 U Q^7| >= P^12/C for integral real chart.
    C=F((500**2+13*500+49)**4,1728)
    assert C>10**12
    assert 1- F(245,500)-F(2401,500**2)>F(49,100)
    assert 1+F(13,500)+F(49,500**2)<2
    K0=hi(C)+3*hi(3)+14*hi(7)+24*metric(0)
    r=(sigma-1)/8
    assert K<F('24.960') and e+r*K0<F('42.893')
    assert (e+r*K0+sigma*hi(2))/(sigma-1-r)<931
    print('Karch, Phi, charges at 2 3 7',*(float(a) for a in [K,m.phi,d2,d3,d7]))
    print('total, rational numerator constant',float(e),float(K0))
    print('lambda *',float(sigma),'<= (1+',float(r),')H +',float(e+r*K0))
    print('if C>=B or C>=A: H upper bound',float((e+r*K0+sigma*hi(2))/(sigma-1-r)))
if __name__=='__main__':check()
