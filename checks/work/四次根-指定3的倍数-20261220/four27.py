"""Small obstruction used in three places. Run with Python 3.10+ without -O."""
from math import gcd, isqrt
from bisect import bisect_left
from fractions import Fraction as Q
from pathlib import Path
import sys

# The local estimates are proved in the paper. The function bits uses outward
# logarithms, the integral of the two-layer profile, and the dyadic correction.
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / '七次下降-六根比较-20261220'))
import four
if not __debug__:
    raise RuntimeError('assertions are required')
assert four.m.phi < -Q('0.42175095')
for r in range(1, 9):
    assert max(four.target(r), four.side(r)) <= four.fee(r)
assert four.target(8) == four.target(7) and four.side(8) == four.side(7)

LIM = 2**44
P = [p for p in range(5, isqrt(isqrt(LIM))+1)
     if all(p % t for t in range(2, isqrt(p)+1))]
def emit(limit, start=0, n=1):
    yield n
    for i in range(start, len(P)):
        p = P[i]
        m = n*p**4
        if m >= limit:
            break
        while m < limit:
            yield from emit(limit, i+1, m)
            m *= p
D = sorted(emit(LIM))
assert len(set(D)) == len(D) == 1611

# Independent description, v=4a + b, represented by
#                         4(a-1)+(4+b) when b>0.
def sf(mx):
    yield 1
    for x in range(5, mx+1):
        if gcd(x,6) == 1 and all(x%(t*t) for t in range(2,isqrt(x)+1)):
            yield x
def root(k, n):
    a, b = 0, 1
    while b**k <= n:
        a, b = b, 2*b
    while a+1 < b:
        t = (a+b)//2
        if t**k <= n:
            a = t
        else:
            b = t
    return a
def by_residue(N):
    for u in sf(root(7,N)):
        k = u**7
        for t in sf(root(6,N//k)):
            if gcd(u,t)>1:
                continue
            m = k*t**6
            for s in sf(root(5,N//m)):
                if gcd(s,t*u)>1:
                    continue
                d = m*s**5
                for r in range(1,root(4,N//d)+1):
                    if gcd(r,6)==1:
                        yield d*r**4
assert D == sorted(by_residue(LIM-1))

def factors(q, j, limit):
    n = q**j
    while n < limit:
        yield n
        if j < 4:
            break
        n *= q
def scaled(limit, f):
    for k in f:
        for d in D[:bisect_left(D, (limit+k-1)//k)]:
            yield k*d
def test(X,Y,T):
    count = 0
    for x in X:
        for y in Y:
            count += 1
            if x+y in T or abs(x-y) in T:
                if gcd(x,y)==1:
                    raise AssertionError((x,y))
    return count
total = 0
print('a b bits |D| |F| |G| |FG| pairs')
for b in (3,4):
    for a in range(1,5):
        h = four.bits(a,b if b==3 else 0)
        limit = 1 << h
        assert limit <= LIM
        f,g = list(factors(2,a,limit)),list(factors(3,b,limit))
        T = set(D[:bisect_left(D,limit)])
        F,G,K = [list(scaled(limit,seq)) for seq in (f,g,[i*j for i in f for j in g])]
        n = test(F,G,T) + test(K,T,T)
        total += n
        print(a,b,h,len(T),len(F),len(G),len(K),n)
print('all pairs',total,'primitive hits',0)

