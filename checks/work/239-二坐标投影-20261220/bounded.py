"""Projection check at H < 279.5. Run python -B bounded.py here.
Shares the existing local tests. Uses an independent column sweep.
All coordinate intervals are closed. The zero projection is retained.
"""
from fractions import Fraction as Q
from itertools import product
from math import gcd
from project import primes, proj
from eisen import ij, classes

if not __debug__:
    raise RuntimeError("Assertions must be enabled")

def lowerlog(x):
    u=Q(x-1,x+1)
    return 2*sum(u**(2*j+1)/(2*j+1) for j in range(24))

def bounds():
    assert Q(559,2)<36*(11*lowerlog(2)+lowerlog(Q(2400,2048)))
    assert 12<Q(7,3)**3 and (2*Q(7,3)*2400)**2<3*6500**2
    assert Q(173,100)**2<3<Q(174,100)**2
    assert Q(5,2)**2<3+2*Q(173,100) and 3+2*Q(174,100)<9
    assert 2*Q(174,100)-3<Q(7,10)**2
    # 2*sqrt(2)<3, (1+|theta|)/|h| <4, including both imaginary embeddings.
    assert 8*3*4<Q(23,5)**3
    assert (2*Q(23,5)*2400)**2 < 2*Q(173,100)*min(12000**2,3*7000**2)

def column(C,D,k,p,table):
    # For X fixed modulo p, list the residues of 0 <= Y <= D.
    finite,inf=table(k,p)
    finite=set(finite)
    by_x=[set() for _ in range(p)]
    by_x[0].add(0)
    if inf:
        for x in range(1,p):by_x[x].add(0)
    for slope in finite:
        for y in range(1,p):by_x[(slope*y)%p].add(y)
    # The full integer range begins at Y=0. One period is p bits.
    cap=(1<<(D+1))-1
    rep=((1<<(p*(D//p+1)))-1)//((1<<p)-1)
    return [cap & (rep*sum(1<<y for y in a)) for a in by_x]

def sweep(C,D,k,P,table,record=False):
    assert C>0 and D>0
    bits=[(1<<(D+1))-1]*(2*C+1)
    counts=[]
    for p in P:
        rows=column(C,D,k,p,table)
        for x in range(-C,C+1):
            if bits[x+C]:
                bits[x+C]&=rows[x%p]
        if record:
            n=sum(x.bit_count() for x in bits)
            if p in (43,71,97,113,139,157,179) or n==1 or p>179:
                counts.append((p,n))
            if n==1:break
    result=[]
    for x,b in enumerate(bits,-C):
        while b:
            s=b&-b
            result.append((x,s.bit_length()-1))
            b-=s
    if record: print("B",k+1,counts, result[:2], flush=True)
    return result

def cube(n):
    n=abs(n)
    a,b=0,n+1
    while a+1<b:
        t=(a+b)//2
        if t**3>n:b=t
        else:a=t
    return a**3==n

def branchA():
    answers=set()
    for l,d in ((0,0),(1,0),(0,1)):
        counts=[]
        for i,h in product(range(3),range(2)):
            row=(l,d,i,h)
            P=[p for p in primes(157) if p%3==1]
            S=[(x,y) for x,y in sweep(6500,6500,row,P,classes) if gcd(x,y)==1]
            counts.append(len(S))
            for x,y in S:
                U,J=ij(x,y,i,h)
                if not U or not U+J or gcd(U,J)!=1:continue
                f=2**d*9**h
                if U%2**l or (U+J)%f or h!=int((U+J)%3==0):continue
                if not (cube(U//(2**l)) and cube((U+J)//f)):continue
                lam=1 if not l+d else 4
                answers.add((lam,abs(U),J if U>0 else -J))
        print("A",l,d,counts,flush=True)
    assert answers=={(1,1,0),(4,1,1)}
    print("A exact",sorted(answers),flush=True)

def branchB():
    for k in range(4):
        assert sweep(12000,7000,k,primes(223),proj,True)==[(0,0)]

if __name__=="__main__":
    bounds()
    branchA()
    branchB()
    print("PASS projected coordinates under H < 279.5")

