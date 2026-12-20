"""Traces of the powers of T5 on S_2(864)^new.
No modular-form database, no modular-symbol library, no signed subspace.
Project to the required level by the inverse divisor-count function.
"""
from functools import cache
from math import gcd
from itertools import product
from collections import Counter
import numpy as np
if not __debug__:raise RuntimeError("assertions required")
def cusps(n):
    ans=[]
    for t in range(1,n+1):
        if n%t==0:
            h=gcd(t,n//t)
            assert 12%h==0
            ans.extend((t,h,x) for x in range(h) if gcd(x,h)==1)
    return ans
def matrix(n):
    # n=2^i*3^j, with i>=3,j>=1. Get P^1(Z/n) from two local charts.
    K=n
    while K%3==0:K//=3
    M=n//K
    assert K>=8 and M>=3 and K&(K-1)==0
    def chart(p,m,c,d):
        if c%p:return d*pow(c,-1,m)%m
        return m+(c*pow(d,-1,m)%m)//p
    def key(c,d):return chart(2,K,c,d),chart(3,M,c,d)
    def lifts():
        yield (0,1)
        for r in range(1,n+1):
            for i in range(1,r+1):
                if gcd(i,r)!=1:continue
                yield r,i
                yield r,-i
                yield i,r
                yield i,-r
            if r==1:yield (1,0)
    idx={};rep=[]
    for c,d in lifts():
        k=key(c,d)
        if k not in idx:
            idx[k]=len(rep)
            rep.append((c,d))
            if len(rep)==2*n:break
    N=len(rep)
    assert N==2*n
    def pos(c,d):return idx[key(c,d)]
    # Oriented edge involution S. Each order-three relation gives a vertex.
    S=[pos(d,-c) for c,d in rep]
    R=[pos(d,-d-c) for c,d in rep]
    assert all(S[S[i]]==R[R[R[i]]]==i and i!=S[i] and i!=R[i] for i in range(N))
    vertex=[min(i,R[i],R[R[i]]) for i in range(N)]
    tree=set()
    parent={vertex[0]:None}
    order=[vertex[0]]
    for a in order:
        for i in (a,R[a],R[R[a]]):
            j=S[i];b=vertex[j]
            if b not in parent:
                parent[b]=j;tree.update([i,j]);order.append(b)
    assert len(parent)==N//3 and len(tree)==2*(N//3-1)
    chosen=[i for i in range(N) if i<S[i] and i not in tree]
    dim=len(chosen)
    assert dim==n//3+1
    # Sparse exact recursion. Each child edge is minus the other two.
    v={}
    for h,i in enumerate(chosen):v[i]={h:1};v[S[i]]={h:-1}
    for b in order[:0:-1]:
        j=parent[b]
        assert j not in v and S[j] not in v
        w=Counter(v[R[j]])
        w.update(v[R[R[j]]])
        v[j]={k:-t for k,t in w.items() if t}
        v[S[j]]={k:t for k,t in w.items() if t}
    assert len(v)==N
    for i in range(N):
        u=Counter(v[i]);u.update(v[S[i]])
        assert not any(u.values())
        h=Counter(v[i]);h.update(v[R[i]]);h.update(v[R[R[i]]])
        assert not any(h.values())
    # Compute the Hecke action by six actual image paths. No Heilbronn matrices.
    @cache
    def path(x,y):
        # infinity to x/y, by ordinary continued fractions
        if not y:return {}
        if y<0:x,y=-x,-y
        a,b,c,d=0,1,1,0
        s=Counter()
        while y:
            m,r=divmod(x,y)
            a,b,c,d=c,d,a+m*c,b+m*d
            sign=c*b-a*d
            assert abs(sign)==1
            s.update(v[pos(d,sign*b)])
            x,y=y,r
        return {k:t for k,t in s.items() if t}
    @cache
    def image(x,y):
        s=Counter(path(5*x,y))
        for j in range(5):s.update(path(x+j*y,5*y))
        return {k:t for k,t in s.items() if t}
    mat=np.zeros((dim,dim),dtype='int64')
    images=[]
    for i,(c,d) in enumerate(rep):
        if c:a=pow(d,-1,c);b=(a*d-1)//c
        else:a,b=1,0
        assert a*d-b*c==1
        w=Counter(image(a,c));w.subtract(image(b,d))
        images.append({k:t for k,t in w.items() if t})
    for i in range(N):
        a=Counter(images[i]);a.update(images[S[i]])
        assert not any(a.values())
        b=Counter(images[i]);b.update(images[R[i]]);b.update(images[R[R[i]]])
        assert not any(b.values())
    for i,j in enumerate(chosen):
        for k,x in images[j].items():
            assert abs(x)<10**5
            mat[i,k]=x
    # All cusps as orbits of the stabilizer of infinity. Also verify labels,
    # and verify the induced boundary map directly for every relative symbol.
    C=cusps(n)
    def cusp(x,y):
        assert gcd(x,y)==1
        t=gcd(y,n); h=gcd(t,n//t)
        return (t,h,(x*(y//t))%h)
    lab=[cusp(pow(d,-1,c) if c else 1,c) for c,d in rep]
    seen=set();orbits=set()
    for i in range(N):
        if i in seen:continue
        assert lab[i] not in orbits
        orbits.add(lab[i])
        j=i
        while j not in seen:
            assert lab[j]==lab[i]
            seen.add(j); c,d=rep[j]; j=pos(c,c+d)
        assert j==i
    assert orbits==set(C)
    def P(z):
        t,h,x=z
        return (t,h,5*x%h)
    assert all(P(P(t))==t for t in C)
    for i,w in enumerate(images):
        a=Counter()
        for k,x in w.items():
            r=chosen[k]
            a[lab[r]]+=x; a[lab[S[r]]]-=x
        a[P(lab[i])]-=6; a[P(lab[S[i]])]+=6
        assert not any(a.values())
    return mat
def traces(n):
    T=matrix(n)
    dim=len(T)
    B=int(np.abs(T).sum(axis=1).max())
    assert dim*B**4<2**63
    rel=[dim];A=T
    for i in range(1,5):
        rel.append(int(np.trace(A)))
        if i<4:A=A@T
    C=cusps(n)
    bd=[(sum(pow(5,i,h)*x%h==x for d,h,x in C)-1)*6**i for i in range(5)]
    assert all((a-b)%2==0 for a,b in zip(rel,bd))
    cusp=[(a-b)//2 for a,b in zip(rel,bd)]
    assert cusp[0]==1+n//6-len(C)//2
    print(n,'index',2*n,'relative',rel,'boundary',bd,'S2',cusp,'B',B)
    return cusp
def newton(s):
    # Characteristic polynomial from the power traces.
    a=[1]
    for i in range(1,s[0]+1):
        b,r=divmod(-sum(a[k]*s[i-k] for k in range(i)),i)
        assert not r
        a.append(b)
    return a
def main():
    M=(1,-2,1)
    s=[0]*5
    for i,j in product(range(3),repeat=2):
        a=traces(864//2**i//3**j)
        s=[r+M[i]*M[j]*v for r,v in zip(s,a)]
    print('864 new, traces of powers 0..4',s)
    # Derive the rational part at 864 from explicit curves, just at 5.
    tr=[]
    for a,b in [(-3,6),(-24,48),(24,-16)]:
        for e in (1,-1,3,-3):
            tr.append(5-sum((y*y-x**3-a*e**2*x-b*e**3)%5==0 for x,y in product(range(5),repeat=2)))
    assert tr==[-1,-1,1,1,2,2,-2,-2,-2,-2,2,2]
    print('12 rational a5',tr)
    t=[x-sum(z**k for z in tr) for k,x in enumerate(s)]
    print('remaining traces',t,'polynomial',newton(t))
    assert t[0]==4 and newton(t)==[1,0,-26,0,169]
    assert all((k*k-13)%7 for k in range(7))
    print('PASS no residual eigenvalue in F7 among the remaining four forms')
if __name__=='__main__':main()
