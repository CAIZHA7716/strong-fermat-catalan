"""The cubic quotient, prime budgets, and a short test of the lcm identity."""
from bound import F, Profile
from math import gcd,lcm,prod
from minus_two import points
import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'主证明核查-20261220'))
from spectral import Step
if not __debug__:raise RuntimeError('keep assertions')

def verify():
    # Z[zeta] in the basis 1,zeta. Check the polynomial identity, by coefficients.
    def mul(x,y):
        a,b=x;c,d=y
        return a*c-b*d,a*d+b*c-b*d
    def cube(x):
        a,b=x;c,d=mul(x,x)
        return [mul(x,(c,d)),(3*c,3*d),(3*a,3*b),(1,0)]
    z=(0,1)
    f=cube(z);g=cube(mul(z,z))
    assert [(a-c,b-d) for (a,b),(c,d) in zip(f,g)]==[(0,0),(-3,-6),(3,6),(0,0)]
    assert tuple(map(sum,zip(*f)))==tuple(map(sum,zip(*g)))==(-1,0)
    assert sum([6,6]+6*[1])==18 and 12*(3-1)+2*(6-1)==34

    a=Profile([(1,2,1),(2,'3.5',2),('3.5',5,1)])
    b=Step('2','3.5','5')
    assert a.delta==b.delta==F(15,71)
    gains=list(map(F,['.29223','.11053']))
    for i,w in enumerate(map(F,['2.346','1.651'])):
        x=a.isolated(6,5,w,i)/6
        y=b.at(0,6,5,w,i)/6
        assert min(x,y)>gains[i] and abs(x-y)<F(1,10**10)
    eta=3*sum(gains)
    assert eta==F('1.20828')
    gamma=F('1.29102');beta=F('1.15902')
    L=12*F(10,31)+6*(gamma-beta)
    u=6*(gamma-1)/L
    v=(eta-1)/a.delta
    # pi < 22/7. For even n, discard all primes already in Z_(n/2)
    # before subtracting the other imprimitive primes.
    pi=F(22,7)
    odd=u-(1-8/pi**2)
    even=v/4-(F(3,4)-6/pi**2)
    assert u>F(37,100) and v>F(98,100) and odd>F(18,100) and even>F(103,1000)
    print('eta',eta,'u',u,'v',v,'odd lower',odd,'even lower',even)
    # An illustration only. No elliptic facts or asymptotics are inferred from this.
    zs={};ys={}
    for n,x,y,z0 in points(24):
        zs[n]=z0;ys[n]=y
        for j in range(1,n+1):assert gcd(z0,zs[j])==zs[gcd(n,j)]
        primes=[p for p in range(2,n+1) if n%p==0 and all(p%d for d in range(2,p))]
        old=lcm(*(zs[n//p] for p in primes))
        ds=[prod(p for k,p in enumerate(primes) if mask>>k&1) for mask in range(1,1<<len(primes))]
        assert old*prod(zs[n//d] for i,d in enumerate(ds,1) if i.bit_count()%2==0)==prod(
            zs[n//d] for i,d in enumerate(ds,1) if i.bit_count()%2==1)
        if n%2==0:
            assert z0==2*abs(ys[n//2])*zs[n//2]
    print('PASS polynomial and gain checks, both limiting margins, 24 illustrative lcm identities')

if __name__=='__main__':verify()
