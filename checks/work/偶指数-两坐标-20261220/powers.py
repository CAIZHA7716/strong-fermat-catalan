"""Real quadratic, Eisenstein and pure cubic coordinates, k=4,5. 
The three cases are R for a^2+c^(2k), E and C for the two parities of c^k+-a."""
from math import gcd,isqrt,comb
from itertools import product
from functools import lru_cache
from pathlib import Path
from dataclasses import dataclass
import sys
if not __debug__:raise RuntimeError('enable assertions')
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'239-二坐标投影-20261220'))
from project import primes
def mul(D,x,y):
    if D=='R':
        a,b=x;c,d=y
        return (a*c+3*b*d,a*d+b*c)
    if D=='E':
        a,b=x;c,d=y
        return (a*c-b*d,a*d+b*c-b*d)
    a,b,c=x;d,e,f=y
    return (a*d+2*b*f+2*c*e,a*e+b*d+2*c*f,a*f+b*e+c*d)
def power(D,x,k):
    y=(1,)+(0,)*(len(x)-1)
    for _ in range(k):y=mul(D,y,x)
    return y
def invert(u):return (u[0],-u[1])
def norm(D,x):
    if D=='C':
        a,b,c=x
        return a**3+2*b**3+4*c**3-6*a*b*c
    a,b=x
    return a*a-3*b*b if D=='R' else a*a-a*b+b*b
def root(n,k):
    assert n>=0
    l=0;r=1<<(n.bit_length()//k+1)
    while l+1<r:
        t=(l+r)//2
        if t**k>n:r=t
        else:l=t
    return l
def perfect(n,k):
    if n<=0:return False
    return root(n,k)**k==n

@dataclass(frozen=True,order=True)
class Twist:
    D:str
    k:int
    i:int
    h:int=0
    def name(self):
        return f'{self.D}{self.k}_{self.i}_{self.h}'
    def constant(self):
        if self.D=='C':return power('C',(1,1,1) if self.i>=0 else (-1,1,0),abs(self.i))
        if self.D=='E':return (1,-1) if self.h else (1,0)
        a=power('R',(2,1) if self.i>=0 else (2,-1),abs(self.i))
        return mul('R',a,(0,1)) if self.h else a
    def image(self,x):
        return mul(self.D,self.constant(),power(self.D,x,self.k))
    def scalar(self,x):
        u=self.image(x)
        return u[2] if self.D=='C' else (u[0] if self.D=='R' else sum(u))
    def factor(self):
        assert self.D!='C'
        return (1 if self.D=='R' else 2)*3**((self.k-1)*self.h)
    def box(self):
        if self.D=='E':return (182000,182000) if self.k==4 else (16600,16600)
        if self.D=='R':return (200000,116000) if self.k==4 else (18000,11000)
        return (150000,120000,96000) if self.k==4 else (21500,17200,13800)
    def reconstruct(self,x):
        assert gcd(*x)==1
        D,k=self.D,self.k
        if D=='C':
            r,t,z=self.image(x)
            assert z==0
            if not r*t or not r%2 or gcd(r,t)!=1:return
            c=abs(norm('C',x))
            if abs(r**3+2*t**3)!=c**k:return
            a=abs(r**3-2*t**3)
            b=2*r*t
            N=c**(2*k)
        else:
            d=self.factor()
            u=self.scalar(x)
            if not u or u%d or not perfect(abs(u)//d,k):return
            if D=='R':
                t,r=self.image(x)
                if not t*r or gcd(r,t)!=1 or (r-t)%2==0:return
                n=abs(t*(3*r*r-t*t))
                a=abs(r*(r*r-3*t*t))
                b=-(r*r+t*t)
                N=-n**2
            else:
                r,t=self.image(x)
                if not r*t or not (r*t)%2 or gcd(r,t)!=1:return
                n=abs(r**3+t**3)//2
                a=abs(r**3-t**3)//2
                b=r*t
                N=n**2
            if not perfect(n,k):return
            c=root(n,k)
        assert a*a+b**3==N and abs(N)==c**(2*k)
        if a*b*c and gcd(a,b)==1:return (k,a,b,c if N>0 else -c)
def models():
    for k in (4,5):
        for h in range(2):
            yield Twist('E',k,0,h)
            for i in range(-1 if k==4 else -2,3):yield Twist('R',k,i,h)
        for i in ([-1,0] if k==4 else range(-2,3)):yield Twist('C',k,i)
def pivot(t):
    return next(i for i in range(3) if t.scalar([int(j==i) for j in range(3)]))
def coords(t,u,v,x):
    A=[u,v]
    A.insert(pivot(t),x)
    return tuple(A)
if __name__=='__main__':
    for t in models():
        if t.D=='C':print(t.name(),t.constant(),[t.scalar([int(j==i) for j in range(3)]) for i in range(3)],pivot(t))
