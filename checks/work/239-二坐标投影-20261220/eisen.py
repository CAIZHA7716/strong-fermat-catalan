"""Two-coordinate test for the A branch, using the Eisenstein integer cube."""
from math import gcd
from functools import lru_cache
from itertools import product
from project import primes,masks
import project
def mul(X,Y):
    a,b=X
    c,d=Y
    return a*c-b*d,a*d+b*c-b*d
def ij(a,b,i,h):
    L=(a,b)
    U,J=mul(mul(L,L),L)
    for _ in range(i):U,J=mul((U,J),(0,1))
    if h:U,J=mul((U,J),(1,-1))
    return U,J

@lru_cache(None)
def classes(row,p):
    l,d,i,h=row
    cubes={j**3%p for j in range(p)}
    Cu={z*2**l%p for z in cubes}
    Cs={z*2**d*9**h%p for z in cubes}
    def ok(a,b):
        U,J=ij(a,b,i,h)
        return U%p in Cu and (U+J)%p in Cs
    return tuple(a for a in range(p) if ok(a,1)),ok(1,0)
def cube(x):
    x=abs(x)
    a,b=0,x+1
    while b>a+1:
        t=(a+b)//2
        if t**3<=x:a=t
        else:b=t
    return a**3==x
def verify_A():
    P=[p for p in primes(157) if p%3==1]
    print('A primes',P)
    W=set()
    for powers in [(0,0),(1,0),(0,1)]:
        for i,h in product(range(3),range(2)):
            row=powers+(i,h)
            n=0
            valid=set()
            for a,b in project.scan(row,30000,30000,P,classes):
                if gcd(a,b)!=1:continue
                n+=1
                U,J=ij(a,b,i,h)
                if not U or U+J==0 or gcd(U,J)!=1:continue
                l,d=powers
                k=2**d*9**h
                if U%2**l or (U+J)%k or int((U+J)%3==0)!=h:continue
                if not (cube(U//2**l) and cube((U+J)//k)):continue
                lam=1 if not l+d else 4
                assert cube(lam*U*(U**3+J**3))
                valid.add((lam,abs(U),J if U>0 else -J))
            W.update(valid)
            print(row,'coprime',n,'exact',sorted(valid),flush=True)
    print(W)
    assert W=={(1,1,0),(4,1,1)}
if __name__=='__main__':verify_A()
