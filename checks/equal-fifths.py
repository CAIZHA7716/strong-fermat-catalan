"""Elementary finite descent for x^5 - y^5 = z^2 at bounded height.
Python 3.10+, no optional packages. The height bound and the lemma
giving the finite recursion are mathematical inputs, explained in
Section 11 of the paper. No generators or rank bounds are used.
"""
from fractions import Fraction as Q
from math import gcd, isqrt
import json

if not __debug__:
    raise RuntimeError("enable assertions")

def root(n):
    if n < 0:
        return None
    u = isqrt(n)
    return u if u*u == n else None

def sqrtq(t):
    u = root(t.numerator)
    v = root(t.denominator)
    if u is not None and v is not None:
        return Q(u, v)
    return None

def large(t):
    return max(abs(t.numerator), t.denominator)

def valid(t):
    return t > 0 and sqrtq(t) is not None and sqrtq(t*t+10*t+5) is not None

def children(t):
    assert valid(t)
    w = sqrtq(t*t+10*t+5)
    u = sqrtq(t)
    for r in (t, -((w+2*u)/(t+1))**2, -((w-2*u)/(t+1))**2):
        assert r == t or (r+1)**2*t*t+(2*r*r+28*r+10)*t+(r+5)**2 == 0
        v = r*(r*r+10*r+5)
        assert v > 0 and sqrtq(v) is not None
        assert r*r != 5
        z = (r*r-5)**2/(4*v)
        yield z

def stages(N):
    # Bounds are strict. The next exponent b' = ceil((b+30)/4).
    B = [N]
    while B[-1] > 11:
        B.append((B[-1]+33)//4)
    lim = isqrt((1<<B[-1])-1)
    data = {Q(u*u,v*v) for u in range(1,lim+1) for v in range(1,lim+1)
            if gcd(u,v) == 1 and root(u**4+10*u*u*v*v+5*v**4) is not None}
    yield B[-1], data
    for b in reversed(B[:-1]):
        data = {z for t in data for z in children(t) if large(z) < 1<<b}
        data.add(Q(1))
        yield b, data

def terminal(t):
    assert valid(t)
    s = sqrtq(t)
    u, v = s.numerator, s.denominator
    # x-y and x+y are either both odd or have gcd 2.
    h = 1 if (u%2 and v%2) else 2
    if root(h*u) is None:
        return []
    hits = []
    for d in (v, -v):
        x,y = h*(u+d)//2,h*(d-u)//2
        assert gcd(x,y) == 1 and Q(x-y,x+y)**2 == t
        z = root(x**5-y**5)
        assert z is not None and z > 0
        hits.append((x,y,z))
    return hits

def run(N=13112):
    history = []
    for b, values in stages(N):
        assert all(large(t) < 1<<b for t in values)
        hits = sorted(h for t in values for h in terminal(t))
        assert hits == [(0,-1,1),(1,0,1)]
        history.append(dict(bits=b, count=len(values), max_bits=max(large(t).bit_length() for t in values)))
    return dict(bound=N, stages=history, primitive=hits)

if __name__ == '__main__':
    print(json.dumps(run(),indent=2))
