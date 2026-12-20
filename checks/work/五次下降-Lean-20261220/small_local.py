"""Short local checks for the two normalized projections. Standard library."""
from itertools import product
if not __debug__:raise RuntimeError("enable assertions")
def vals(j,x):
    a,b,d,e,g=x
    A=a*a+4*b*g+4*d*e
    B=2*a*b+4*d*g+2*e*e
    C=2*a*d+b*b+4*e*g
    D=2*a*e+2*b*d+2*g*g
    E=2*a*g+2*b*e+d*d
    if not j:return A,B,C,D,E
    return -A+2*D+2*C,-B+2*E+2*D,-C+A+2*E,-D+B+A,-E+C+B
def ok(j,n,x):
    s,B,C,t,E=vals(j,x)
    return not (B%n or C%n or E%n)
def two(j):
    S=[(1,0,0,0,0)]
    for n in (2,4,8,16,32,64):
        S=[y for x in S for c in product(range(2),repeat=4)
           if ok(j,n,y:=(1,)+tuple(z+b*(n//2) for z,b in zip(x[1:],c)))]
        print(2,j,n,len(S))
    for x in S:
        a,b,d,e,g=x
        u=2*a+3*b+d
        v=e+g
        s,_,_,t,_=vals(j,x)
        assert s%2==1
        assert t%2==j
        if j:
            assert not v%4 and not (u+2*v)%32
        else:
            assert not d%8 and not (d+5*g)%16
def three():
    for n in (3,9):
        U=[]
        for x in product(range(n),repeat=5):
            if not ok(1,n,x):continue
            s,_,_,t,_=vals(1,x)
            if s%3==t%3==0:continue
            assert s%3 and t%3
            U.append(x)
            if n==9:
                a,b,d,e,g=x
                assert not (e+g)%9 and not (2*a+3*b+d)%9
        print(3,n,len(U),U if n==3 else '')
def five():
    def mul(x,y):
        return [sum(x[i]*y[(k-i)%5]*(2 if i>k else 1) for i in range(5)) for k in range(5)]
    U=(-1,0,1,1,0)
    V=mul(U,mul(U,U))
    assert V==[-13,-4,9,9,-1]
    for x in product(range(5),repeat=5):
        a,b,d,e,g=x
        k=mul(x,V)[2]
        assert k==9*a-4*b-13*d-2*e+18*g and (k+2*(-2*a-3*b-d+6*e+6*g))%5==0
    for j in (0,1):
        n=0
        for x in product(range(5),repeat=5):
            if not ok(j,5,x):continue
            s,_,_,t,_=vals(j,x)
            if s%5==t%5==0:continue
            a,b,d,e,g=x
            assert not ((-2*a-3*b-d+6*e+6*g) if j else d)%5
            n+=1
        print(5,j,n)
def quad():
    for x in product(range(13),repeat=2):
        b,g=x
        if any(x):assert (4*b**4+5*b**3*g-80*b*g**3-160*g**4)%13
if __name__=='__main__':
    two(0);two(1);three();five();quad()
    print('PASS normalized local tests and quartic')

