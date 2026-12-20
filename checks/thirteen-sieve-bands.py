"""Conditional trace exclusions in high c/P bands for exponent 13.
No mathematical dependencies beyond the inputs in the accompanying note.
Use a normal Python 3.10+ interpreter with assertions enabled.
"""
from math import isqrt, gcd, prod
from fractions import Fraction
from bisect import bisect_left, bisect_right
from itertools import product

if not __debug__:
    raise RuntimeError("run without -O")

MODELS = ((0,0,1,0,-7),(1,-1,0,12,8),(0,1,0,-2,0),(0,0,0,3,0),
          (0,0,0,-3,6),(0,0,0,-24,48),(0,0,0,24,-16))
TWISTS = (1,2,3,6)
ALL = (1 << 28)-1


def prime(q):
    return q >= 2 and all(q % t for t in range(2,isqrt(q)+1))


def bits(m):
    while m:
        x = m & -m
        yield x.bit_length()-1
        m -= x


class Local:
    def __init__(self,q):
        assert q >= 5 and q != 13 and prime(q)
        self.q = q
        chi = [-1]*q
        for a in range(1,q):
            chi[a*a % q] = 1
        chi[0] = 0
        cube = [x**3 % q for x in range(q)]
        E = [-sum(chi[((a1*x+a3)**2 + 4*(cube[x]+a2*x*x+a4*x+a6))%q]
                  for x in range(q)) for a1,a2,a3,a4,a6 in MODELS]
        assert all(t*t <= 4*q for t in E)
        self.idx = [(t*chi[d%q]) % 13 for t in E for d in TWISTS]
        B = [[0]*q for _ in range(13)]
        for a in range(1,q):
            t = -sum(chi[(z-2*a)%q] for z in cube)
            B[t%13][a*a%q] |= 1
        for b in range(1,q):
            t = -sum(chi[(cube[x]+3*b*x)%q] for x in range(q))
            B[t%13][cube[b]] |= 1<<b
        # Off the axes use u=b^3/a^2, l=a/b. The trace is chi(l)*t(u,u).
        scalings = [(pow(l,2,q),pow(l,6,q),chi[l]) for l in range(1,q)]
        for u in range(1,q-1):
            t = -sum(chi[(cube[x]+u*(3*x-2))%q] for x in range(q))
            g = u*u*(u+1)%q
            for l2,l6,sgn in scalings:
                B[(t*sgn)%13][g*l6%q] |= 1 << (u*l2%q)
        # Compress the columns related by the sign of a.
        assert all(B[t] == B[(t*chi[-1])%13] for t in range(13))
        self.B = B
        self.rhs = [pow(c,13,q) for c in range(q)]
        self.possible = [ALL]+[
            sum((1<<i) for i,t in enumerate(self.idx) if B[t][r])
            for r in self.rhs[1:]]

    def row(self,c,i):
        assert c % self.q
        return self.B[self.idx[i]][self.rhs[c%self.q]]


def table(L):
    return [Local(q) for q in range(5,L+1) if q != 13 and prime(q)]


def possibilities(c, columns):
    indices = ALL
    for loc in columns:
        indices &= loc.possible[c%loc.q]
        if not indices:
            return
    seen = set()
    for i in bits(indices):
        row = tuple((loc.q,loc.row(c,i)) for loc in columns if c%loc.q)
        assert all(B for q,B in row)
        if row not in seen:
            seen.add(row)
            yield i,row


def bound_b(N):
    lo, hi = 0, 1 << ((N+2)//3)
    while hi > lo+1:
        mid = (lo+hi)//2
        if mid**3 < 1<<N:
            lo = mid
        else:
            hi = mid
    assert lo**3 < 1<<N <= hi**3
    return lo


def powerful_parts(C, dmin, dmax):
    D = set()
    for d in (1,2,13,26):
        for z in range(1, bound_b(C)+1):
            w = d*z**3
            end = isqrt(((1<<C)-1)//w)
            for y in range(1,end+1):
                n = w*y*y
                if dmin <= n < dmax:
                    D.add(n)
    return sorted(D)


def squarefree_support(J):
    # Odd, squarefree and coprime to 13.
    odd = bytearray([1])*(J+1)
    for a in [2,13] + [j*j for j in range(3,isqrt(J)+1,2)]:
        odd[::a] = bytes(J//a+1)
    return [i for i in range(1,J+1) if odd[i]]


def bases(C, dmin, dmax):
    P = squarefree_support(((1<<C)-1)//dmin)
    for D in powerful_parts(C,dmin,dmax):
        for p in P:
            c = D*p
            if c >= 1<<C:
                break
            if gcd(p,D) == 1:
                yield c,D,p


def plan(row,Y):
    # Heuristic only for ordering and splitting. All selected residue
    # combinations will be checked by an exact interval CRT.
    trial = sorted(row,key=lambda z: Fraction(z[1].bit_count()**4,z[0]))
    M,W = 1,1
    best = None
    for i,(q,mask) in enumerate(trial):
        M *= q
        W *= mask.bit_count()
        if M>Y:
            key = (4*isqrt(W)+Y*W//M,i+1)
            if best is None or key<best:
                best = key
    assert best is not None
    score,n = best
    return score,trial[:n],trial[n:]

def split(main):
    M = prod(q for q,B in main)
    pieces = [[],[]]
    sizes = [1,1]
    for q,B in sorted(main,key=lambda z: -z[1].bit_count()):
        i = int(sizes[0] > sizes[1])
        step = M//q * pow(M//q,-1,q)
        pieces[i].append(tuple(b*step%M for b in bits(B)))
        sizes[i] *= B.bit_count()
    if sizes[0] > sizes[1]:
        pieces.reverse()
        sizes.reverse()
    return M,pieces,sizes


def negative_crt(main,Y):
    M,pieces,sizes = split(main)
    assert M > Y and sizes[0] <= 200_000
    left = sorted(sum(a)%M for a in product(*pieces[0]))
    for a in product(*pieces[1]):
        right = sum(a)%M
        for j in (M-right,2*M-right):
            if j <= left[0] or j-Y > left[-1]:
                continue
            for i in range(bisect_left(left,j-Y),bisect_left(left,j)):
                b = left[i]-j
                assert -Y <= b < 0
                yield b


def experiment(T,N,C,lo,hi):
    c0 = 0
    rows = []
    Y = bound_b(N)
    eligible = 0
    for c,D,p in bases(C,lo,hi):
        c0 += 1
        eligible += int(p>3)
        for signed in (c,-c):
            for i,row in possibilities(signed,T):
                score,main,rest = plan(row,Y)
                _,_,sizes = split(main)
                rows.append((signed,i,Y,main,rest,sizes,score))
    return (c0,eligible), rows


def audit_rows(rows):
    crt = 0
    pairs = sum(sum(z[5]) for z in rows)
    maxleft = max((z[5][0] for z in rows),default=0)
    assert pairs < 6_000_000 and maxleft <= 200_000
    for c,i,Y,main,rest,sizes,score in rows:
        rest.sort(key=lambda z:Fraction(z[1].bit_count(),z[0]))
        for b in negative_crt(main,Y):
            crt += 1
            if gcd(b,c) == 1 and all((mask >> (b%q)) & 1 for q,mask in rest):
                raise AssertionError(("unresolved",c,i,b))
    return pairs,maxleft,crt


def check_samples(T):
    # Direct comparison with the older brute-force tables for small q.
    # This comparison never supplies a residue to the new sieve.
    import trace_sieve
    for col in T:
        q = col.q
        if q>31:
            break
        old = trace_sieve.table(q,13)
        for c in range(1,q):
            for i in range(28):
                actual = tuple(bits(col.row(c,i)))
                expect = old[pow(c,13,q)]
                assert actual == expect[2*i] == expect[2*i+1]
    trace_sieve.table.cache_clear()
    trace_sieve.local.cache_clear()
    # The known unit solution a=3,b=-2,c=1 survives the trace filters.
    assert any(all((mask >> ((-2)%q)) & 1 for q,mask in row)
               for i,row in possibilities(1,T))
    # Exercise endpoints and both wraps of the one-sided CRT interval.
    for Y in (1,7,13,34):
        small = [(5,0b11011), (7,0b1011110)]
        assert sorted(negative_crt(small,Y)) == [
            b for b in range(-Y,0) if all((mask >> (b%q)) & 1 for q,mask in small)]


def main():
    T = table(401)
    check_samples(T)
    bands = [
        (216,17,512,1<<17,(5358,3964,81,196821,5400,98875)),
        (239,18,256,512,  (4250,4220,41,155793,7776,42006)),
        (264,20,125,256,  (24996,24974,155,2072673,77760,996836))]
    for N,C,lo,hi,expected in bands:
        counts,rows = experiment(T,N,C,lo,hi)
        stats = (*counts,len(rows),*audit_rows(rows))
        assert stats == expected
        print("D in",lo,hi,"exclusive upper",stats)
    print("PASS D>=125 under the stated height and Mod13 hypotheses")


if __name__ == "__main__":
    main()
