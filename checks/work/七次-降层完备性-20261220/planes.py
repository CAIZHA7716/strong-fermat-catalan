"""Directly certify Fisher forms -> real-sieve coordinates.
No project model module is imported. Use scalar evaluators, total-degree
interpolation, finite differences and the actual input of the arc verifier.
"""
from pathlib import Path
from fractions import Fraction as Q
from itertools import permutations,product
from collections import Counter
from functools import cache
from math import factorial,gcd,prod,isqrt
from ast import literal_eval
if not __debug__:raise RuntimeError('do not optimize')
root=Path(__file__).resolve().parents[1]
source=root/'相邻频率-行列式-20261220'/'fresh7.txt'
points=root/'实弧-高度敏感性-20261220'/'just11.txt'
R=range(3)
def forward(a,b,x,y,z):
    return (a*x**4+7*b*x**3*z+3*x*x*y*y-3*a*a*x*x*z*z-6*b*x*y*z*z
          -5*a*b*x*z**3+2*y**3*z+3*a*y*y*z*z+2*a*a*y*z**3-4*b*b*z**4)
def reverse(a,b,x,y,z):
    return (-a*a*x**4+2*a*b*x**3*y-12*b*x**3*z-(6*a**3+36*b*b)*x*x*y*y
        +6*a*x*x*z*z+2*a*a*b*x*y**3-12*a*b*x*y*y*z+18*b*x*y*z*z
        +(3*a**4+19*a*b*b)*y**4-(8*a**3+42*b*b)*y**3*z+6*a*a*y*y*z*z-8*a*y*z**3+3*z**4)
def quotient(a,b,r):
    assert 3*r**4+6*a*r*r+12*b*r-a*a==0 and r**3+a*r+b
    return a-10*(3*r*r+a),b-14*(5*r**3+3*a*r+2*b)
assert quotient(0,2,0)==(0,-54)
refs=[(0,2),(21,26),(-21,20),(3,0),(-3,6),(-6,6),(6,-2)]
E=refs[:1]+refs[2:]+[quotient(*refs[1],-3)]
maps=[
 (16,((2,0,0),(0,2,0),(0,0,1))),
 (-157464,((8,-3,-5),(32,-3,25),(2,-3,1))),
 (-27,((0,0,-3),(-3,0,0),(1,1,0))),
 (32,((-1,0,2),(-3,4,-2),(-1,0,0))),
 (8,((-2,0,0),(-2,-4,-2),(-1,-1,0))),
 (72,((-2,0,0),(-2,-4,6),(0,1,0))),
 (746496,((0,-9,21),(-72,-189,81),(0,-1,1)))]
def grid(d):return ((x,y) for x in range(d+1) for y in range(d-x+1))
def dic(fn):
    # Recover integral coefficients from 15 evaluations at z=1.
    M={(i,j,4-i-j):Q(fn(i,j,1)) for i,j in grid(4)}
    cols=list(M)
    T=[[Q(x**a*y**b) for a,b,_ in cols]+[M[x,y,z]] for x,y,z in cols]
    for i in range(15):
        j=next(j for j in range(i,15) if T[j][i])
        T[i],T[j]=T[j],T[i]
        T[i]=[a/T[i][i] for a in T[i]]
        for j in range(15):
            if i!=j:T[j]=[a-b*T[j][i] for a,b in zip(T[j],T[i])]
    t=[r[-1] for r in T]
    assert all(x.denominator==1 for x in t)
    d=gcd(*map(int,t))
    return {u:int(c)//d for u,c in zip(cols,t) if c}
def at(f,v):
    x,y,z=v
    return sum(c*x**i*y**j*z**k for (i,j,k),c in f.items())
def quot(n,d):
    a,b=divmod(n,d)
    assert not b
    return a
def invariant(f):
    # Three copies of the 4th derivative tensor.
    signed=[(i,1 if (i[1]-i[0])%3==1 else -1) for i in permutations(R)]
    def tensor(u):
        a,b,c=(u.count(i) for i in R)
        return f.get((a,b,c),0)*factorial(a)*factorial(b)*factorial(c)
    T={u:tensor(u) for u in product(R,repeat=4)}
    s=0
    for S in product(signed,repeat=4):
        a,b,c=zip(*(i[0] for i in S))
        s+=T[a]*T[b]*T[c]*prod(j for i,j in S)
    return quot(s,5184)
def minor(H,i,j):
    a,b=(i+1)%3,(i+2)%3;c,d=(j+1)%3,(j+2)%3
    return H[a][c]*H[b][d]-H[a][d]*H[b][c]
def det(H):return sum(H[0][j]*minor(H,0,j) for j in R)
def cov(f):
    def part(f,i):
        return {tuple(v-(k==i) for k,v in enumerate(t)):t[i]*c for t,c in f.items() if t[i]}
    h=[[part(part(f,i),j) for j in R] for i in R]
    D=[[[part(h[i][j],k) for j in R] for i in R] for k in R]
    @cache
    def evalhk(v):
        # For symmetric H its cofactor matrix C equals adj(H).
        H=[[at(z,v) for z in w] for w in h]
        C=[[minor(H,i,j) for j in R] for i in R]
        u=quot(-det(H),54)
        r=[quot(-sum(C[i][j]*at(D[k][i][j],v) for i in R for j in R),54) for k in R]
        return u,quot(-sum(C[i][j]*r[i]*r[j] for i in R for j in R),9)
    return evalhk
def vp(x,p):
    if not x:return None
    k=0
    while x%p==0:k+=1;x//=p
    return k
def interval(A,p):
    # The gcd of all values on this p-adic box equals the gcd on the grid
    # in the sense of p-adic ideals. Same statement for value differences.
    q=gcd(*A)
    assert q
    r=vp(q,p)
    if all((x-A[0])%p**(r+1)==0 for x in A):return r,r
    return r,None
def local(f,hk,g,p):
    e=vp(g,p);V=set();stats=Counter()
    def test(i,x,y,m):
        stats[m]+=1
        def pt(a,b):
            v=[x+m*a,y+m*b];v.insert(i,1)
            return tuple(v)
        if at(f,pt(0,0))%p:return
        if interval([at(f,pt(a,b)) for a,b in grid(4)],p)[1] is not None:return
        l,r=interval([hk(pt(a,b))[0] for a,b in grid(6)],p)
        u,v=interval([hk(pt(a,b))[1] for a,b in grid(14)],p)
        lo=min(7*l,3*u-e)
        hi=min(([7*r] if r is not None else [])+([3*v-e] if v is not None else []),default=None)
        # force the minimum to equal 7d with d+e divisible by 6
        a=lo+(-7*e-lo)%42
        if hi is not None and a>hi:return
        if hi is not None and a+42>hi:
            V.add(quot(a,7));return
        assert m<p**6
        for s,t in product(range(p),repeat=2):test(i,x+m*s,y+m*t,m*p)
    # use all three charts, even where they overlap
    for i,x,y in product(R,range(p),range(p)):test(i,x,y,p)
    return sorted(V),dict(stats)
def main():
    data={}
    for row in source.read_text('ascii').splitlines():
        if not row.startswith('F '):continue
        i,*t=map(int,row.split()[1:])
        assert i not in data and len(t)%4==0
        f={tuple(t[j:j+3]):t[j+3] for j in range(0,len(t),4)}
        assert len(f)*4==len(t) and all(min(u)>=0 and sum(u)==4 for u in f)
        data[i]=f
    assert sorted(data)==list(range(4,11))
    for i,(a,b) in enumerate(refs[1:],2):
        method=forward if i==2 else reverse
        f=dic(lambda x,y,z:method(a,b,x,y,z))
        g=invariant(f)*1728
        assert g
        vals,stats=local(f,cov(f),g,2)
        print('excluded',i,'+' if i==2 else '-',g,vals,stats,flush=True)
        assert not vals
    sols=set();count=hits=0
    for i,(f,(a,b),(k,L)) in enumerate(zip([data[i] for i in range(4,11)],E,maps),4):
        assert k and det(L)
        for x,y in grid(4):
            v=tuple(r*x+s*y+t for r,s,t in L)
            assert forward(a,b,*v)==k*at(f,(x,y,1))
        hk=cov(f);g=invariant(f)*1728
        assert g and 2**vp(g,2)*3**vp(g,3)==abs(g)
        d=Q(-1 if g>0 else 1);n=Q(1)
        vals=[]
        for p in (2,3,7):
            (v,),stats=local(f,hk,g,p)
            vals.append(v)
            d*=Q(p)**v
            n*=Q(p)**quot(vp(g,p)+7*v,6)
        assert -g*d**7==n**6
        print('chart',i,'det',det(L),'factor',k,'I',g//1728,'orders',vals,'d,n',d,n,flush=True)
        for row in points.read_text('utf8').splitlines():
            if not row.startswith('point '+str(i)+' '):continue
            raw,z=row.split(' gives ')
            v=literal_eval(raw.split(' ',2)[-1])
            assert not at(f,v) and gcd(*v)==1
            h,K=hk(v)
            b0,c0=-K/n**2,h/d
            r=c0**7-b0**3
            sol=None
            if b0 and c0 and r>0 and b0.denominator==c0.denominator==1:
                u,w=map(int,(b0,c0))
                a0=isqrt(int(r))
                if gcd(u,w)==1 and a0*a0==r:
                    sol=(a0,u,w);sols.add(sol);hits+=1
            assert literal_eval(z)==sol,(v,z,sol)
            count+=1
    print('point rows',count,'hits',hits,'solutions',sorted(sols))
    assert (count,hits,len(sols))==(20,6,5)
    print('PASS six exclusions, seven direct changes, signed scales and recovery')
if __name__=='__main__':main()
