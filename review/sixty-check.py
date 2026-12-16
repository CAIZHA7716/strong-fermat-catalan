"""Exact checks for Section 12 of the paper. Standard library only.
These checks do not assert the global comparison or any local differential law.
Run with Python 3.10 or later, without -O.
"""
from fractions import Fraction as F
from functools import lru_cache
from itertools import zip_longest
if not __debug__:
    raise RuntimeError("Assertions must be enabled")

# Polynomial arithmetic with pairs (a,b) representing a+b*sqrt(-2).
def q(x):
    return x if isinstance(x,tuple) else (x,0)
class P:
    def __init__(self,*a):
        self.c=list(map(q,a))
        while self.c and self.c[-1]==(0,0):
            self.c.pop()
    def __add__(self,v):
        v=co(v)
        return P(*[(a+b,c+d) for (a,c),(b,d) in zip_longest(self.c,v.c,fillvalue=(0,0))])
    __radd__=__add__
    def __neg__(self):
        return P(*[(-a,-b) for a,b in self.c])
    def __sub__(self,v):
        return self+(-co(v))
    def __rsub__(self,v):
        return co(v)-self
    def __mul__(self,v):
        v=co(v)
        z=[(0,0)]*max(0,len(self.c)+len(v.c)-1)
        for i,(a,b) in enumerate(self.c):
            for j,(c,d) in enumerate(v.c):
                r,s=z[i+j]
                z[i+j]=(r+a*c-2*b*d,s+a*d+b*c)
        return P(*z)
    __rmul__=__mul__
    def __pow__(self,n):
        assert isinstance(n,int) and n>=0
        t=P(1)
        for _ in range(n):
            t=t*self
        return t
    def __eq__(self,v):
        return self.c==co(v).c
    def d(self):
        return P(*[(k*a,k*b) for k,(a,b) in enumerate(self.c) if k>0])
def co(x):
    return x if isinstance(x,P) else P(x)
x=P(0,1)
p=x**3+6*x**2+15*x+12
q2=3*x**2+14*x+27
r=2*x**5+18*x**4+72*x**3+144*x**2+135*x+27
a=x*p**3
assert 4*a+27*q2==r**2
assert a.d()*q2-a*q2.d()==12*p**2*r
assert (x+1)**3+3*(x+1)**2+6*(x+1)+2==p
assert 3*(x+1)**2+8*(x+1)+16==q2
assert ((x+1)+1)*((x+1)**2+2*(x+1)+2)+2*(x+1)==p
def resultant(u,v):
    m,n=len(u.c)-1,len(v.c)-1
    assert all(b==0 for a,b in u.c+v.c)
    mat=[]
    for f,k in [(u,n),(v,m)]:
        for i in range(k):
            mat.append([0]*i+[a for a,b in reversed(f.c)]+[0]*(k-1-i))
    s=1
    last=1
    for i in range(m+n-1):
        j=next(j for j in range(i,m+n) if mat[j][i])
        if j!=i:
            mat[i],mat[j]=mat[j],mat[i]
            s=-s
        d=mat[i][i]
        for j in range(i+1,m+n):
            for k in range(i+1,m+n):
                nd=mat[j][k]*d-mat[i][k]*mat[j][i]
                assert nd%last==0
                mat[j][k]=nd//last
        last=d
    return s*mat[-1][-1]
assert abs(resultant(p,p.d()))==2**3*3**3
assert abs(resultant(r,r.d()))==2*2**11*3**12
assert abs(resultant(x*p,q2))==2**2*3**4
assert abs(resultant(r,q2))==2**5*3**3
assert abs(resultant(q2,q2.d()))==3*2**7
w=x
a0=P((-7,4))
b0=P((-7,-4))
assert a0*b0==81
D=b0-a0*w
L=27*(1-w)
H=P((-17,-56),(-3213,1080),(3213,1080),(17,-56))
assert 6*H==L**3+6*L**2*D+15*L*D**2+12*D**3
assert 3*L**2+14*L*D+27*D**2==-3456*w
assert [a*a+2*b*b for a,b in H.c]==[81**2,12656169,12656169,81**2]
assert H.c[1][0]**2+2*H.c[1][1]**2<3560**2
assert (1-w)*H**3*(27*3456)==4*27*6**3*(1-w)*H**3*4
print("Polynomial identities and resultants passed.")

# Exact lower/upper bounds for logarithms by the atanh series.
@lru_cache(None)
def ln(t):
    t=F(t)
    assert t>0
    if t<1:
        lo,hi=ln(1/t)
        return -hi,-lo
    if t>2:
        k=max(1,t.numerator.bit_length()-t.denominator.bit_length())
        lo,hi=ln(t/(1<<k))
        b,c=ln(F(2))
        return lo+k*b,hi+k*c
    q=(t-1)/(t+1)
    n=18
    lo=sum(2*q**(2*j+1)/(2*j+1) for j in range(n))
    return lo,lo+2*q**(2*n+1)/((2*n+1)*(1-q*q))

def gain(depth,jet,weight,long):
    # Isolated columns for m_N. Using the upper bound on the metric cost.
    b2=ln(2)[1]/2
    price=b2+ln(3)[1]/4 if long else b2-ln(3)[0]/4
    g=-weight*price
    for l,r,k in ((F(1),F(11,10),1),(F(11,10),F(11,4),2),(F(11,4),F(4),1)):
        def clip(t):
            return max(l,min(r,t/weight))
        if k==2:
            t,u=clip(jet),clip(2*depth-jet)
            g+=weight*ln(t*u/l/r)[0]+jet*(1/t-1/u)+2*depth*(1/u-1/r)
        else:
            t=clip(depth)
            g+=weight*ln(t*t/l/r)[0]/2+depth*(1/t-1/r)
    return g/F(57,44)

s=gain(F(3),F(2),F(1463,1000),False)
l=gain(F(3),F(2),F(963,1000),True)
assert s>F("0.8375") and l>F("0.3458") and s+l>F("1.183")
sc=gain(F(5),F(4),F("2.534"),False)
lc=gain(F(5,3),F(2,3),F("0.412"),True)
assert sc>F("1.543") and lc>F("0.130") and (sc+3*lc)/40>F("0.048")
print("Isolated values, displayed rounded:",*[round(float(t),8) for t in (s,l,sc,lc)])

h2=60*F(8,19)/2+3*F("1.183")
h3=60*F(8,19)*F(7,5)+3*F("1.183")
assert h2<F("16.2") and h3<F("39") and 9*F("1.183")<h2
M=2*(2*81+2*3560)**3+4*18**8
assert M==816372701840
arch=15*ln(3)[1]+30*ln(2)[1]+ln(M)[1]
assert arch<F("64.71")
# Fee from the local Lean theorem in Dual24Cost.
K=arch-60*F("0.382526")+F("16.2")*ln(2)[1]+39*ln(3)[1]
assert K<96<F("0.183")*768*ln(2)[0]
assert F("1.023") < (F("0.048")-F(1,24))*288*ln(2)[0]
print("Upper bounds:", "arch",float(arch), "constant",float(K),
      "bits",float(K/F("0.183")/ln(2)[0]))

# Normalized logarithmic derivative inequalities, with all entries rational.
def val(c,p):
    t=0
    while c%p==0:
        c//=p
        t+=1
    return t
def low(poly,p,e):
    return min(val(a,p)+i*e for i,(a,b) in enumerate(poly.c) if a)
# At 2 use m=3 for the odd-x cases. In the even cases e=1/4,1,7/4.
for e in (F(1,4),F(1),F(7,4)):
    m=2+4*e
    assert low(p,2,e)==e and low(q2,2,e)==0
    assert m-1-(4+3*e)==e-3
    assert F(5,2)+e+min(-2,e-3)>=0
for t in (F(1,4),F(1)):
    k=min(2*t,1)
    assert 2+3*k==3+2*t
    assert F(5,2)-t+min(-2,2+3*k-1-(4+2*k))>=F(-1,2)
# At 3, v_3(A/C)=2. The two summands of R^2-27 Q(A/C)
# have no monomial with valuation less than the indicated bound.
for e in (F(5,9),F(1)):
    s0=min(2*low(r,3,e),5+low(q2,3,e))
    assert s0==5+e
    jet=s0-1-(3+(5+e)/2)
    assert jet>=F(-11,9)
    assert F(1,2)+(3-e)/6+jet-1>=F(-7,5)
for e,jet in ((F(3,5),F(-1)),(F(1,3),F(-4,3))):
    assert F(1,2)+(3-e)/6+jet-1>=F(-7,5)
print("Valuation arithmetic passed.")
