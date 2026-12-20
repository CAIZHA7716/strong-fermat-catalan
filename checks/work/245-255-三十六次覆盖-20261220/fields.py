"""Decompose two small rational algebras over F_p and enumerate projective square roots.
Odd p other than 5. Multiplication with polynomial representatives in ascending order.
"""
from itertools import product
from functools import lru_cache
from math import isqrt
if not __debug__:raise RuntimeError('Assertions required')
def mul(a,b,p):
    c=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):c[i+j]+=x*y
    return tuple(x%p for x in c)
def div(a,b,p):
    a=list(a)
    assert b[-1]==1
    n=len(b)-1
    q=[0]*(len(a)-n)
    for j in range(len(q)-1,-1,-1):
        v=a[j+n]%p;q[j]=v
        if v:
            for i,x in enumerate(b):a[i+j]-=x*v
    a+=[0]*n
    return tuple(q),tuple(x%p for x in a[:n])
def plus(a,b,p):
    assert len(a)==len(b)
    return tuple((u+v)%p for u,v in zip(a,b))
def scale(a,s,p):return tuple(u*s%p for u in a)
def times(a,b,f,p):return div(mul(a,b,p),f,p)[1]
def power(a,d,f,p):
    v=(1,)+(0,)*(len(f)-2)
    while d:
        if d%2:v=times(a,v,f,p)
        d//=2
        if d:a=times(a,a,f,p)
    return v
def rank(a,p):
    A=[list(x) for x in a]
    n=len(a);r=0
    for i in range(n):
        pos=next((k for k in range(r,n) if A[k][i]%p),None)
        if pos is None:continue
        A[r],A[pos]=A[pos],A[r]
        y=pow(A[r][i],-1,p)
        A[r]=[u*y%p for u in A[r]]
        for k in range(r+1,n):
            v=A[k][i]
            A[k]=[(a-v*b)%p for a,b in zip(A[k],A[r])]
        r+=1
    return r
class Field:
    def __init__(self,f,p):
        self.f,self.p=f,p
        n=self.n=len(f)-1
        self.one=(1,)+(0,)*(n-1)
        self.zero=(0,)*n
        # Frobenius fixed space has dimension one, and x^(p^n)=x.
        x=div((0,1),f,p)[1]
        assert self.pow(x,p**n)==x
        A=[plus(self.pow(x,i*p),scale(self.pow(x,i),-1,p),p) for i in range(n)]
        assert rank(A,p)==n-1
        q=self.q=p**n
        u=q-1
        while u%2==0:u//=2
        self.odd=u
        m=scale(self.one,-1,p)
        if (q-1)//u>2:
            for b in product(range(p),repeat=n):
                if self.pow(b,(q-1)//2)==m:break
            else:raise ValueError
            w=self.pow(b,u)
            self.corr={}
            v=self.one
            for i in range((q-1)//(2*u)):
                self.corr[self.mul(v,v)]=v
                v=self.mul(v,w)
            assert v==m and len(self.corr)==(q-1)//(2*u)
        else:self.corr={self.one:self.one}
        self.adjust={self.pow(z,q-2):v for z,v in self.corr.items()}
    def mul(self,a,b):return times(a,b,self.f,self.p)
    def pow(self,a,d):return power(a,d,self.f,self.p)
    def sqrt(self,a):
        if a==self.zero:return (a,)
        w=self.pow(a,(self.odd-1)//2)
        t=self.mul(a,w)
        d=self.mul(t,w)
        b=self.adjust.get(d)
        if b is None:
            assert self.pow(d,(self.q-1)//(2*self.odd))==scale(self.one,-1,self.p)
            return ()
        y=self.mul(t,b)
        assert self.mul(y,y)==a
        return (y,scale(y,-1,self.p))
class Ring:
    def __init__(self,f,p,ff):
        self.f,self.p=f,p
        self.n=n=len(f)-1
        a=(1,)
        for b in ff:a=mul(a,b,p)
        assert tuple(i%p for i in f)==a and len(set(ff))==len(ff)
        self.fields=[Field(b,p) for b in ff]
        self.units=[1,next(i for i in range(2,p) if pow(i,(p-1)//2,p)==p-1)]
        self.cols=[]
        for F in self.fields:
            b=F.f
            g,r=div(f,b,p);assert r==F.zero
            u=F.pow(div(g,b,p)[1],F.q-2)
            h=mul(g,u,p)
            assert len(h)==n and div(h,b,p)[1]==F.one
            self.cols.append([div((0,)*j+h,f,p)[1] for j in range(F.n)])
    def squareroots(self,a):
        # Return one of the opposite pair for each simultaneous sign choice.
        p=self.p
        for u in self.units:
            A=scale(a,u,p)
            S=[]
            for F,C in zip(self.fields,self.cols):
                Y=F.sqrt(div(A,F.f,p)[1])
                if not Y:break
                b=tuple(sum(x*y for x,y in zip(Y[0],row))%p for row in zip(*C))
                S.append((b,) if len(Y)==1 else (b,scale(b,-1,p)))
            else:
                for l in product(*S):
                    v=tuple(sum(z)%p for z in zip(*l))
                    if next(x for x in v if x)>p//2:continue
                    assert times(v,v,self.f,p)==A
                    yield v
def ring5(p):
    f=(-2,0,0,0,0,1)
    roots=[i for i in range(p) if pow(i,5,p)==2]
    if not roots:ff=[(p-2,0,0,0,0,1)]
    else:
        ff=[((-r)%p,1) for r in roots]
        if len(ff)==1:
            if p%5!=4:ff.append(div(f,ff[0],p)[0])
            else:
                r=roots[0]
                ff+=[(r*r%p,-u*r%p,1) for u in range(p) if not (u*u+u-1)%p]
    return Ring(f,p,ff)
def primes(n):
    return [i for i in range(3,n+1,2) if i!=5 and all(i%j for j in range(2,isqrt(i)+1))]
if __name__=='__main__':
    for p in primes(103):
        f=ring5(p)
        assert sum(1 for v in f.squareroots((1,0,0,0,0)))>0
        print(p,[F.n for F in f.fields])
