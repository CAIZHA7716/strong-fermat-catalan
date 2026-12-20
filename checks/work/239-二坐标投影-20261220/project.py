"""Elementary two-coordinate projection sieve. p>3."""
from math import gcd,isqrt,prod
from functools import lru_cache
if not __debug__:raise RuntimeError('enable assertions')
def primes(n):
    return [p for p in range(5,n+1) if all(p%j for j in range(2,isqrt(p)+1))]
def coeff(a,b,c,d):
    y=3*b*(a*a+b*b)+6*(a*(c*c+3*d*d)+6*b*c*d)
    m=3*((a*a+3*b*b)*c+6*a*b*d)+18*d*(c*c+d*d)
    n=3*((a*a+3*b*b)*d+2*a*b*c)+2*c*(c*c+9*d*d)
    return y,m,n
def test(j,y,m,n):
    return ((y,m-n),(y-m,n),(y,m+n),(y-2*m,m-n))[j]
def quadratic(j,c,d,p):
    if j==1:return 3*d%p,6*c%p,2*c*(c*c+9*d*d)%p
    s=-1 if j==2 else 1
    return 3*(c-s*d)%p,6*(3*d-s*c)%p,(18*d*(c*c+d*d)-2*s*c*(c*c+9*d*d))%p
@lru_cache(None)
def roots(p):
    L=[[] for _ in range(p)]
    for x in range(p):L[x*x%p].append(x)
    return L
def pairs(j,c,d,p):
    A,B,C=quadratic(j,c,d,p)
    if A:
        v=pow(2*A,-1,p)
        R=roots(p)
        for b in range(p):
            for x in R[((B*B-12*A*A)*b*b-4*A*C)%p]:
                yield ((x-B*b)*v%p,b)
    else:
        assert B
        if not C:
            for a in range(p):yield a,0
        for b in range(1,p):yield (-C*pow(B*b,-1,p)%p,b)
def present(j,c,d,p):
    for a,b in pairs(j,c,d,p):
        v,w=test(j,*coeff(a,b,c,d))
        assert not w%p
        if not v%p:return True
    return False
@lru_cache(None)
def proj(j,p):
    return tuple(c for c in range(p) if present(j,c,1,p)),present(j,1,0,p)
def masks(j,p,C,fun):
    L,inf=fun(j,p)
    n=2*C+1
    rep=((1<<(p*((n+p-1)//p)))-1)//((1<<p)-1)
    cap=(1<<n)-1
    T=[]
    for d in range(p):
        r=range(p) if not d and inf else ([0] if not d else [(x*d)%p for x in L])
        pat=sum(1<<((c+C)%p) for c in r)
        T.append((rep*pat)&cap)
    for d,v in enumerate(T):
        first=v&((1<<p)-1)
        for i in range(p):
            c=(i-C)%p
            expected=(c*pow(d,-1,p)%p in L) if d else (not c or inf)
            assert bool((first>>i)&1)==expected
        assert v>>p==v&((1<<(n-p))-1)
    return T
def scan(j,C,D,P,fun=proj):
    ps=sorted(P,key=lambda p:(len(fun(j,p)[0])+fun(j,p)[1])/p)
    active=[masks(j,p,C,fun) for p in ps]
    n=2*C+1
    full=(1<<n)-1
    for d in range(D+1):
        v=full
        for p,T in zip(ps,active):
            v&=T[d%p]
            if v==0:break
        while v:
            r=v&-v
            v-=r
            c=(r.bit_length()-1)-C
            yield c,d

def verify_B():
    P=primes(179)
    later=[p for p in primes(223) if p>179]
    for j in range(4):
        L=list(scan(j,72000,42000,P))
        counts=[len(L)]
        for q in later:
            L=[(c,d) for c,d in L if (c%q==d%q==0) or present(j,c,d,q)]
            counts.append(len(L))
        print(('I','II','III','IV')[j],'after primes to 179 then',later,counts,'last',L,flush=True)
        assert L==[(0,0)]
if __name__=='__main__':verify_B()
