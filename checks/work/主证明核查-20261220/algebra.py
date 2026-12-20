"""Polynomial identities by bounded-degree grids and exact truncated convolution."""
from cubic18 import F,H,invariants,coeff
from itertools import product
from fractions import Fraction as R
if not __debug__:raise RuntimeError('assertions needed')
def covariants():
    # Degree <=10 in each polar coefficient and <=3 in T.
    n=0
    for f in product(range(-5,6),repeat=4):
        a,b,c,d=f
        u,v,w,s=invariants(f)
        E=2*b*u+a*v
        assert E*E==4*u**3+s*a*a
        x=-3*b*u-a*v
        y=a*u
        assert H(f,x,y)==9*u**4+2*s*a*a*u
        for t in (-1,0,1,2):
            assert F(f,x-3*E*t,y)==-a*E*(27*u**3*t*(1+2*t)**2+s*a*a*(1+3*t)**3)
            n+=1
    print('covariant identities: all',n,'nodes of degree grid')
    k=0
    for b,c,d,x,y in product(range(-2,3),repeat=5):
        f=0,b,c,d
        u,v,w,s=invariants(f)
        assert s==b*b*(4*b*d-3*c*c)
        rx=H(f,x,y)*(6*b*x*y+3*c*y*y)-F(f,x,y)*(2*u*x-v*y)
        assert rx==-(2*b*x+c*y)*(4*b*d-3*c*c)*y**3
        k+=1
    print('row annihilation in chart A=0: all',k,'nodes of degree grid')
def series():
    # T+4T^2+4T^3+q(1+9T+27T^2+27T^3)
    n=112
    t=[0]+[coeff(i) for i in range(1,n)]
    def mul(u,v):return [sum(u[j]*v[i-j] for j in range(i+1)) for i in range(n)]
    r=mul(t,t);s=mul(r,t)
    assert t[1:6]==[-1,5,-28,165,-1001]
    for i in range(1,n):
        assert t[i]+4*r[i]+4*s[i]+(i==1)+9*t[i-1]+27*r[i-1]+27*s[i-1]==0
    print('integral binomial coefficients: exact identity modulo q^'+str(n))
def maps():
    # These are polynomial checks after clearing all denominators.
    n=0
    for b,t in product(range(-6,7),repeat=2):
        A2=(t**3+3*b*t)**2
        fourN=A2+4*b**3
        p=t*t+b;s=t*t+4*b
        assert p*p*s==fourN and 4*p-s==3*t*t
        assert 2*p+s==3*(t*t+2*b)
        assert 2*s+p==3*(t*t+3*b)
        assert 4*(s-p)**3==27*(4*b**3)
        n+=1
    for t in range(-12,13):
        p=t*t-t+1
        w=-(t-1)**2;v=4*t
        assert (4*w-v)**3*27*t*t*(t-1)**2==4*p**3*27*w*v*v
        h=t*t+14*t+1
        assert (4*v-w)**3*108*t*(t-1)**4==h**3*27*v*w*w
        assert h**3-108*t*(t-1)**4==(t+1)**2*(t*t-34*t+1)**2
    # The univariate relation W=-T/(4(1+2T)) gives j via A18.
    for t in range(1,16):
        w=R(-t,4*(1+2*t));q=R(-t*(1+2*t)**2,(1+3*t)**3)
        assert (4*w-1)**3/(27*w)==-4/(27*q)
    print('P^2 S, A18, both degree-six maps, and the inverse series parameter: PASS')
if __name__=='__main__':
    covariants()
    series()
    maps()
