from powers import *
import numpy as np
@lru_cache(None)
def monomials(t):
    B=[]
    for i in range(t.k+1):
        for j in range(t.k+1-i):
            y=t.k-i-j
            exponent=j+2*y
            w=[0]*3
            w[exponent%3]=2**(exponent//3)*comb(t.k,i)*comb(t.k-i,j)
            d=mul('C',w,t.constant())[2]
            if d:
                row=[i,j,y]
                q=row.pop(pivot(t))
                B.append((d,*row,q))
    assert max(w[3] for w in B)==t.k
    return B
def evaluate(t,u,v,x):
    return sum(d*u**a*v**b*x**c for d,a,b,c in monomials(t))
def valid_plane(t,p):
    # y=1. For each u test all choices of the missing x. Also test u=1,y=0.
    a=np.arange(p,dtype=np.int64)
    powers=[np.ones(p,dtype=np.int64)]
    for _ in range(t.k):powers.append((powers[-1]*a)%p)
    assert p<2000 and len(monomials(t))*max(abs(d) for d,*_ in monomials(t))*p*p<2**62
    b=np.zeros((p,p),dtype=np.int64)
    z=np.zeros(p,dtype=np.int64)
    for d,i,j,k in monomials(t):
        b+=d*powers[i][:,None]*powers[k][None,:]
        if j==0:z+=d*powers[k]
    assert any(k==t.k and d%p for d,i,j,k in monomials(t))
    L=tuple(map(int,np.flatnonzero(np.any(b%p==0,axis=1))))
    inf=bool(np.any(z%p==0))
    return L,inf
def test():
    for t in models():
        if t.D!='C':continue
        for u,v,x in product([0,1,-1,2,-3],repeat=3):
            assert evaluate(t,u,v,x)==t.scalar(coords(t,u,v,x))
        a=[]
        for p in primes(113):
            L,inf=valid_plane(t,p)
            d=tuple(u for u in range(p) if any(t.scalar(coords(t,u,1,x))%p==0 for x in range(p)))
            b=any(t.scalar(coords(t,1,0,x))%p==0 for x in range(p))
            assert d==L and b==inf
            a.append((len(L)+inf)/(p+1))
        print(t.name(),'density',round(sum(a)/len(a),4),*[round(x,2) for x in a[:12]])
if __name__=='__main__':test()
