"""Another direction for the final congruences. No input from finite.py.
Use the smaller set of sums of powers as column indices, without a periodicity
hypothesis on the columns and without imposing coprimality at the small primes.
"""
from math import gcd,isqrt
if not __debug__:raise RuntimeError("assertions required")
def root(v,n):
    assert n>0 and v>=0
    a,b=0,1
    while b**n<=v:b*=2
    while b-a>1:
        m=(a+b)//2
        if m**n>v:b=m
        else:a=m
    assert a**n<=v<(a+1)**n
    return a
def powers(j,t):
    return sorted({r**n for n in range(j,t+1) for r in range(1,root(2**t-1,n)+1)})
def sieve(label,A,B,k,d,forms):
    # forms=(sign of row, sign of column)
    primes=[16,81,125,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107] if k==2 else [27,49,13,19,31,37,43,61,67,73,79,97,103,109,127,139,151,157,163,181,193,199]
    hits=0;wins=set()
    for a,b in forms:
        mats=[]
        for p in primes:
            # Basis masks for each residue of a signed column.
            m=[0]*p
            for j,y in enumerate(B):m[(b*y)%p]|=1<<j
            assert sum(m)==(1<<len(B))-1
            v={d*k0**k%p for k0 in range(p)}
            xs=[sum(m[(t-i)%p] for t in v) for i in range(p)]
            mats.append((p,xs))
        for x in A:
            c=a*x;bits=(1<<len(B))-1
            for p,X in mats:
                bits&=X[c%p]
                if not bits:break
            while bits:
                j=bits.bit_length()-1
                bits^=1<<j;hits+=1
                y=B[j];u=c+b*y
                if x!=y and u>0 and u%d==0:
                    z=root(u//d,k)
                    if z**k*d==u and gcd(x,y)==1:wins.add((x,y))
    print(label,len(A),len(B),hits,sorted(wins)[:5],flush=True)
    assert not wins
def split4():
    for g in [1,2]:
        count=checks=0
        for n in range(6,59):
            A=[i**n//(g*g) for i in range(1,root(2**(55+2*g)-1,n)+1) if i%2==g%2]
            B=[i**n for i in range(1,root(2**57-1,n)+1,2)]
            for d in A:
                for e in B:
                    count+=1
                    if d==e:continue
                    for t in [d+e,abs(d-e)]:
                        z,r=divmod(t,3-g)
                        checks+=1
                        assert r or isqrt(z)**2!=z or gcd(d,e)!=1
        print('four split',g,count,checks)
def gaussian(n,h,k,last):
    # Use both coordinate orders, with a recurrence from z^2=2 Re(z) z-N(z).
    R=root(2**h-1,n);bases=rows=0
    for x in range(1,isqrt(R)+1):
        for y in range(1,isqrt(R-x*x)+1):
            norm=x*x+y*y
            if norm%2==0 or gcd(x,y)!=1:continue
            bases+=1
            a,b,c,d=1,x,0,y
            m=norm
            for i in range(2,last+1):
                m*=norm
                if m>>h:break
                a,b,c,d=b,2*x*b-norm*a,d,2*x*d-norm*c
                if i>=n:
                    assert b*b+d*d==m
                    rows+=1
                    if b*d:
                        for t in (abs(b),abs(d)):assert root(t,k)**k!=t
    print('gaussian',n,h,bases,rows)
def main():
    V=powers(6,44)
    assert all((v!=isqrt(v)**2) for x in V for y in V if gcd(x,y)==1 for v in (x+y,abs(x-y)) if v>0)
    print('direct 6',len(V))
    split4()
    gaussian(6,114,2,114)
    gaussian(5,77,3,5)
    forms=[(1,1),(-1,1),(1,-1)]
    for g in (1,2):
        A=[x**5//g**2 for x in range(g,32768,2)]
        B=[x**5 for x in range(1,32768,2)]
        sieve(('5,6',g),A,B,3,3-g,forms)
    for bit1,bit2,ops in [(77,77,forms[-1:]),(90,91,forms[:2])]:
        A=[x**5 for x in range(1,root(2**bit1-1,5)+1)]
        B=powers(7,bit2)
        sieve(('5,>=7',bit1,bit2),A,B,2,1,ops)
    print('PASS alternative column sieve and recurrence')
if __name__=='__main__':main()
