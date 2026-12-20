"""Vidunas (24), degree 9. Coefficient pairs a+b xi, xi^2+xi+2=0."""
from c24 import F,lo,hi,metric,Profile,comb,gcd
from functools import lru_cache
from itertools import product
def vec(a):return (a,0) if isinstance(a,int) else a
def norm(v):
    a,b=vec(v)
    return a*a-a*b+2*b*b
def add(v,w):
    a,b=vec(v);c,d=vec(w)
    return a+c,b+d
def mul(v,w):
    a,b=vec(v);c,d=vec(w)
    return a*c-2*b*d,a*d+b*c-b*d
def conj(v):
    a,b=vec(v)
    return a-b,-b
def poly(P):return [vec(z) for z in (P if isinstance(P,list) else [P])]
def plus(*L):
    L=[poly(P) for P in L]
    n=max(map(len,L))
    g=[(0,0)]*n
    for P in L:
        for j,v in enumerate(P):g[j]=add(g[j],v)
    return g
def times(*L):
    g=[(1,0)]
    for a in L:
        p=poly(a);t=[(0,0)]*(len(g)+len(p)-1)
        for i,x in enumerate(g):
            for j,y in enumerate(p):t[i+j]=add(t[i+j],mul(x,y))
        g=t
    return g
def power(p,n):return times(*([p]*n))
def subst(p,u,v,d):
    return plus(*(times(z,power(u,j),power(v,d-j)) for j,z in enumerate(p)))
def der(p):return [mul(i,z) for i,z in enumerate(p) if i]
def evaluate(p,x):
    g=vec(0)
    for v in reversed(p):g=add(mul(g,x),v)
    return g
def pad(p,n):
    return poly(p)+[(0,0)]*(n+1-len(p))
def ordp(a,p):
    if not a:return 10**5
    e=0
    while not a%p:a//=p;e+=1
    return e
s=0
for i in range(1,64):s=(s-(s*s+s+2)*pow(2*s+1,-1,2**i))%2**i
assert not (s*s+s+2)%2**63 and not s%2
def val(v,p):
    a,b=vec(v)
    if p==2:
        n=ordp(a+b*s,2)
        assert n<63 or not (a or b)
        return n
    return F(ordp(norm(v),p),2)
def row(f,p):return tuple(val(t,p) for t in f)
d=(1,2)
f=poly([(-275,87),(-1184,-10208),(9024,10208),(-362,-87)])
r=poly([(31,13),(18,-13)])
x=poly([0,1]);u=poly([-1,1])
N=times(49,power(f,3));D=pad(times(27,x,power(r,7)),9)
L=plus(r,times(7,x,der(r)))
h=plus(times(3,x,r,der(f)),times(-1,L,f))
E=times(mul(-7,d),u,power(h,2))
def identities():
    assert plus(N,times(-1,D))==E
    assert plus(times(x,r,plus(h,times(2,u,der(h)))),times(-1,h,u,L))==times(d,power(f,2))
    for P in [f,r,N,D]:assert list(map(conj,P))==P[::-1]
    assert row(f,2)==(0,5,11,14) and row(r,2)==(0,7) and row(h,2)==(0,6,11,17,21)
    for p,b,A in [
       (3,1,[(1,0,0,0),(0,0),(2,0,1,1,0)]),
       (3,(1,2),[(1,1,0,0),(0,0),(3,2,2,0,0)]),
       (7,1,[(4,F(7,2),2,F(1,2)),(2,F(1,2)),(F(13,2),5,F(7,2),1,1)])]:
        assert [row(subst(t,[b,1],1,len(t)-1),p) for t in (f,r,h)]==A
    # Res(f,r). Leading and trailing terms, h(1), and this norm are supported at 2,3,7.
    R=subst(f,[mul(-1,r[0])],[r[1]],3)[0]
    assert norm(R)==2**28*7**11
    assert norm(f[0])==2**14*7 and norm(r[0])==2**7*7
    assert norm(evaluate(h,1))==3**4*7**13
    assert norm(h[0])==2**21*7**2
def mod_irred_cubic(L):
    for p in (3,5,7,11,13,17,19,23,29,31,37,41,43,47):
        if L[3]%p and all(sum(a*x**j for j,a in enumerate(L))%p for x in range(p)):return p
    raise ValueError(L)
def rational_test():
    J=plus(times(N,D[::-1]),times(-1,D,N[::-1]))
    k=[262144,-167936,-5990144,12615415,-5990144,-167936,262144]
    l=[262144,18096128,-443691072,-1126661143,-443691072,18096128,262144]
    q=times([0,1],[-64,1],[-1,1],[1,1],[-1,64],k,l)
    assert times(J[1],pad(q,18))==times(q[1],J) and norm(J[1])>0
    # Both sextics are reciprocal. A quadratic root in Q(sqrt(-3)) of norm 1
    # has rational w+1/w. A rational root of either sextic has the same property.
    for z in [k,l]:
        T=[z[3]-2*z[1],z[2]-3*z[0],z[1],z[0]]
        print('irreducible trace mod',mod_irred_cubic(T))
def forms(kind):
    if kind=='A':
        return [subst(p,x,1,9) for p in (N,D,E)]
    assert kind=='C'
    return [subst(p,[-1,2,-1],[0,4],9) for p in (N,D,E)]
def arch(kind,n=36):
    L=forms(kind)
    deg=6*(len(L[0])-1)
    if kind=='C':
        assert all(val(a,2)>=16 for P in L for a in P)
    assert all(val(a,7)>=F(7,2) for P in L for a in P)
    k=F(deg,2)+deg*hi(3)/4-F(7,2)*lo(7)-(8*lo(2) if kind=='C' else 0)
    choose=[comb(deg+1,j) for j in range(deg+2)]
    def cdf(x):
        terms=[v*x**j*(n-x)**(deg+1-j) for j,v in enumerate(choose)]
        return [sum(terms[i+1:]) for i in range(0,deg+1,6)]
    a=cdf(0)
    for j in range(1,n+1):
        b=cdf(j)
        W=[F(v-u,(deg+1)*comb(deg,6*i)*n**deg) for i,(u,v) in enumerate(zip(a,b))]
        y=max(sum(norm(t)*w for t,w in zip(P,W)) for P in L)
        k+=hi(y)/(2*n)
        a=b
    return k
if __name__=='__main__':
    identities()
    rational_test()
    for k in ['A','C']:print(k,'arch sup upper',float(arch(k)))
