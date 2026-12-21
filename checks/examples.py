"""Short worked examples in Sections 4--6. Python standard library only.

The calculations take the local orders, active affine pieces and the lower
bound for Gamma from the text. The heights group checks the other rows
and the gamma estimate. These examples do not run a lattice search.
"""
from fractions import Fraction as Q
from functools import lru_cache

if not __debug__:
    raise RuntimeError("enable Python assertions")

SCALE = 10**21

def down(x):
    return Q(x * SCALE // 1, SCALE)

def up(x):
    return -down(-x)

def radical(x,n):
    """Outward interval of width <= 1/SCALE by integer comparison."""
    x=Q(x)
    assert x>=0 and n>0
    a,b=0,1
    bound=x.numerator * SCALE**n
    while b**n * x.denominator<=bound:
        b*=2
    while b-a>1:
        mid=(a+b)//2
        if mid**n * x.denominator<=bound:
            a=mid
        else:
            b=mid
    return Q(a,SCALE), Q(b,SCALE)

@lru_cache(maxsize=None)
def unitlog(x):
    assert 1<=x<=2
    u=(x-1)/(x+1)
    partial=2*sum(u**k/k for k in range(1,64,2))
    rem=2*u**65/(65*(1-u*u))
    return down(partial), up(partial+rem)

@lru_cache(maxsize=None)
def logpair(x):
    x=Q(x)
    assert x>0
    k=x.numerator.bit_length()-x.denominator.bit_length()
    if x< Q(2)**k:
        k-=1
    lo,hi=unitlog(x/Q(2)**k)
    a,b=unitlog(Q(2))
    return lo+min(k*a,k*b),hi+max(k*a,k*b)

def lower(x):
    return logpair(x)[0]

def upper(x):
    return logpair(x)[1]

def E(J):
    # E_6(J)=12 log((s+1/s)/2) - log J, s=(3/2+sqrt(27J/4))^(1/6).
    z=Q(3,2)+radical(Q(27*J,4),2)[1]
    s=radical(z,6)[1]
    assert s>=1
    return 12*upper((s+1/s)/2)-lower(J)

def phi_bound(l,h,r):
    """Finite constant from the three disjoint intervals in reciprocal frequency."""
    l,h,r=map(Q,(l,h,r))
    segments=[(1/r,1/h,Q(1)),(1/h,1/l,Q(2)),(1/l,Q(1),Q(1))]
    R=sum(k*(b-a) for a,b,k in segments)
    def f(x,sign):
        if x==0:return Q(0)
        return x*sign*(upper(x) if sign>0 else lower(x))
    t=Q(0)
    for a,b,k in segments:
        t+=k*k*(f(b,1)+f(a,-1)+f(b-a,-1)-(b-a)*Q('2.41509'))/2
        for c,d,j in segments:
            if b<=c:
                t+=k*j*(f(d-a,-1)+f(c-a,1)+f(d-b,1)+f(c-b,-1))/2
            t+=k*j*(f(b+d,1)+f(b+c,-1)+f(a+d,-1)+f(a+c,1))/4
            for p,n in [(2,2),(2,4),(3,3)]:
                t+=k*j*upper(p)*max(Q(0),min(b,d/n)-max(a,c/n))
    return t/(2*R)

def first_costs():
    # Values at the controlling rows. The comparisons with the other
    # rows, including positive orders, are checked by the heights group.
    def mass(a,b):
        return 1/Q(a)-1/Q(b)
    R=Q(275,228)
    w=Q('.210')
    charge=upper(2)/2-lower(3)/4
    short=(Q(3,8)*mass(1,'19/16')+w/2*lower(Q(24,19))-mass('3/2',2)/2-w*charge)/R
    def weighted(cuts,charges):
        return sum(Q(x)*mass(l,r) for l,r,x in zip(cuts[:-1],cuts[1:],charges,strict=True))
    w2=[1,'19/16','3/2',2]
    g2=weighted(w2,['-1/6','-5/12','-7/4'])/R
    h2=weighted(w2,['-1/12','-1/3','-3/2'])/R
    w3=[1,'4/3','3/2','19/12',3]
    g3=weighted(w3,[0,'1/6','-2/3',-1])/R
    assert (g2,h2,g3)==(Q(-107,330),Q(-4,15),Q(-421,1650))
    assert min(24*g2+12*short,2+36*h2)>Q('-7.92804')
    assert 36*g3>Q('-9.18546')
    R=Q(269,230)
    g2=18*(mass(1,'5/4')/4-Q(5,6)*mass('23/20',2))/R
    w3=[1,'23/20','5/3',2,3]
    z=weighted(w3,['1/18','-5/6','-7/6',0])/R
    z1=weighted(w3,['5/18','-1/6','-1/2',0])/R
    assert (z,z1)==(-Q(461,1614),-Q(27,538))
    g3=3+9*(z+z1)
    assert (g2,g3)==(-Q(1068,269),-Q(6,269))
    assert phi_bound('1.5',4,'4.75')<Q('-.30302110')
    assert phi_bound('1.15',2,5)<Q('-.26516925')
    D=36*(upper(2)/2+upper(3)/4-Q('.30302110'))+upper(4)+Q('7.92804')*upper(2)+Q('9.18546')*upper(3)
    K=Q(15,2)*upper(3)-18*Q('.26516925')-g2*upper(2)-g3*upper(3)
    assert D<Q('28.42826') and K<Q('6.24304')
    print('PASS first costs, D < 28.42826 and K_A < 6.24304')

def twelve():
    tau=Q('1.31304')
    D=Q('28.429')
    def raise_to(h,J,goal):
        assert h*(tau-1)-D-E(J)>tau*upper(1+goal)
    raise_to(179,1,2**29)
    raise_to(179,2**29,2**37)
    J=2**37
    sigma=Q('1.03564')
    v=Q(1,25*J)
    err=3*upper(1+radical(v,3)[1])+6*upper(1+radical(Q(125,27*J),6)[1])-3*lower(1-4*v)
    H=(Q('6.244')+err-sigma*lower(1-1/Q(J)))/(sigma-1)
    assert H<Q('178.201')<179
    X=222*lower(2)
    raise_to(X,1,2**21)
    assert tau*X-179-D-E(2**21)>Q('.279')
    assert 138250**13 < 2**222 < 138251**13
    print('PASS twelve-full, both starts, H < 179 and |N| < 2^222')

def integrate(a,b,lines):
    cuts={a,b}
    for x,m in lines:
        for y,n in lines:
            if m!=n and a<(y-x)/(m-n)<b:
                cuts.add((y-x)/(m-n))
    seq=sorted(cuts)
    total=Q(0)
    for l,r in zip(seq,seq[1:]):
        x,m=min(lines,key=lambda z:z[0]+z[1]*(l+r)/2)
        total+=x*(1/l-1/r)+m*(lower(r/l) if m>=0 else upper(r/l))
    return total

def eleven():
    l,h,r=map(Q,['1.372','3.886','4.26'])
    R=1-1/r+1/l-1/h
    delta=(1/l-1/h)/R
    c,e=Q(11,2),Q(9,2)
    vals=[]
    for w,S in [(Q('2.390'),upper(2)/2-lower(3)/4),
                (Q('1.816'),upper(2)/2+upper(3)/4)]:
        single=[(0,w/2),(c,-w/2)]
        double=[(0,w),(e,Q(0)),(2*c,-w)]
        vals.append((integrate(Q(1),l,single)+integrate(l,h,double)
                     +integrate(h,r,single)-w*S)/R)
    slope=(6*sum(vals)-2*delta)/11
    assert slope>Q('1.253234')>Q('1.25322')
    print('PASS order eleven, Legendre slope > 1.253234')
    return vals,delta

def lattice():
    # Section 6.4. One form, not a complete catalogue for this right side.
    # d=-3, m=3^6. The zero-leading form is 3Y(X-Y)(X+Y).
    from math import gcd
    d,m=-3,3**6
    M=m//gcd(m,3)
    assert d*m*m==-3**13 and M==243
    def F(x,y):return 3*y*(x-y)*(x+y)
    def H(x,y):return x*x+3*y*y
    def member(x,y,s):
        if not (x or y):return True
        t=gcd(x,y)
        q=M//gcd(t,M)
        a,b=x//t,y//t
        return F(a,b)%(q*gcd(q,3))==0 and (q==1 or (b-s*a)%3==0)
    # The Hessian condition forces the first coordinate to be a unit.
    directions=[(1,y) for y in (-1,0,1)]+[(0,1)]
    roots=[y for x,y in directions if F(x,y)%9==0 and H(x,y)%3]
    assert roots==[-1,0,1]
    assert all(F(1,s)==0 for s in roots)
    for s in roots:
        # A nonprimitive second column must be tested at the reduced modulus.
        u,v=(1,s),(0,M)
        assert member(*u,s) and member(*v,s) and u[0]*v[1]-u[1]*v[0]==M
        count=0
        for x in range(M):
            for y in range(M):
                inside=member(x,y,s)
                assert inside==((y-s*x)%M==0)
                if inside:
                    assert F(x,y)%m==0
                    count+=1
        assert count==M
    # If |F|=m and (x,y)=1, the three factors have odd product
    # and are pairwise coprime. Thus their absolute values are 1,1,M.
    for i in range(3):
        for signs in range(8):
            a,b,c=[(-1 if (signs>>j)&1 else 1)*(M if i==j else 1) for j in range(3)]
            assert c-b!=2*a
    print('PASS one form for -3^13, three index-243 lattices, 59049 residue pairs each')


def cubic():
    for sign in [1,-1]:
        # F=X^3 + 2*sign*Y^3. H= -2*sign*XY. E=2*sign*X^3-4*Y^3.
        x,y=-1,sign
        F=x**3+2*sign*y**3
        H=-2*sign*x*y
        E=2*sign*x**3-4*y**3
        assert (F,H,abs(E))==(1,2,6)
        assert (E//2)**2+(-H)**3==1
    print('PASS two cubic witnesses giving (3,-2,1)')

def reduction_counts():
    # Identical six families in both counts. Include the product constraint.
    def root11(n):
        lo,hi=0,1
        while hi**11<=n:hi*=2
        while hi>lo+1:
            t=(lo+hi)//2
            if t**11<=n:lo=t
            else:hi=t
        return lo
    old,new=0,0
    for k,eta in [(4,1),(1,8)]:
        for h,D,E in [(1,1,1),(3,81,1),(3,1,6561)]:
            a,b=k*h*eta*D//4,k*h*E
            assert 4*a==k*h*eta*D and a*a*b==4*h**11
            for limit,pa,pb in [(137,a,b),(44,eta*D,E)]:
                X=root11((2**limit-1)//pa)
                Y=root11((2**limit-1)//pb)
                total=sum(min(Y,3174999999//(h*x*x)) for x in range(1,X+1))
                if limit==137:old+=total
                else:new+=total
    assert (old,new)==(29125864,886)
    print('PASS uniform bounds 29125864 magnitude pairs, second comparison 886')
    return old,new

if __name__=='__main__':
    reduction_counts()
    eleven()
    first_costs()
    twelve()
    cubic()
    lattice()
