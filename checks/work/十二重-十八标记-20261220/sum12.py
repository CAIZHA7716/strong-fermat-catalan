"""The uniform twelve-full count in Section 6.3, by residues modulo 12."""
from bisect import bisect_right
from math import isqrt

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")

def iroot(n, e):
    a, b = 0, 1
    while b**e <= n:
        b *= 2
    while b > a + 1:
        m = (a + b) // 2
        if m**e <= n:
            a = m
        else:
            b = m
    assert a**e <= n < (a+1)**e
    return a

def prime_table(n):
    flags = bytearray([1]) * (n + 1)
    for p in range(2, isqrt(n) + 1):
        if flags[p]:
            flags[p*p:n+1:p] = bytes(n//p - p + 1)
    return [p for p in range(2, n + 1) if flags[p]]

def uniform(k):
    # Each exponent m>=12 is 12q or 12q+12+r, with q>=0, 1<=r<=11.
    # This uniquely writes each n as x^12 T. No gcd condition on x,T.
    U = 2**k - 1
    powers = [x**12 for x in range(1, iroot(U,12)+1)]
    primes = prime_table(iroot(U,13))
    first = [p**13 for p in primes]
    def add(j, bound):
        # Here bound = floor(U/T). First count the current T.
        total = bisect_right(powers, bound)
        terms = 1
        # Add each new prime to T in increasing order and try 13,...,23.
        for i in range(j, bisect_right(first, bound)):
            p = primes[i]
            reduced = bound // first[i]
            for _ in range(11):
                if reduced == 0:
                    break
                c, t = add(i+1, reduced)
                total += c
                terms += t
                reduced //= p
        return total, terms
    return add(0, U)

if __name__ == '__main__':
    for k, target in [(12,1), (13,2), (57,476), (222,94863023)]:
        count, terms = uniform(k)
        print("bits", k, "T", terms, "twelve-full", count, flush=True)
        assert count == target
    print("PASS Section 6.3 sum over T, including T = 1")

