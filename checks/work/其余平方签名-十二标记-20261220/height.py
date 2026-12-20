"""One profile and one covering for the remaining square signatures.
The local geometry is a paper proof. This checks all the numerical inputs.
Run with Python 3 and assertions enabled. No third-party module required.
"""
import sys
from pathlib import Path
from fractions import Fraction as F
if not __debug__:raise RuntimeError("assertions needed")
root=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(root/'主证明核查-20261220'))
sys.path.insert(0,str(root/'相邻频率-行列式-20261220'))
import spectral as spec
import joint as j
Q=j.prof('4/3',4,5)
P=spec.Step('4/3',4,5)
def lo(z):return min(spec.lo(z),j.lo(z))
def hi(z):return max(spec.hi(z),j.hi(z))
def S(p,c,e,w=0,t=0):
    u=Q.isolated(c,e,w,t) if not p else j.joint(Q,p,c,e,w,t)
    v=P.at(p,c,e,w,t)
    assert abs(u-v)<F(1,10**16)
    return min(u,v)
def show(*t):
    print(*(round(float(x),10) if type(x)==F else x for x in t))
assert Q.R==P.R==F(13,10) and Q.delta==P.delta==F(5,13)
assert abs(P.phi-Q.phi)<F(1,10**16)
N=12*(max(j.metric(1),spec.metric(1))+max(P.phi,Q.phi))
show('R delta Phi N',Q.R,Q.delta,max(P.phi,Q.phi),N)
assert N<F('3.713')
sigma={5:F('1.1027'),6:F('1.1798'),7:F('1.2284')}
for n,pair in [(5,('.973','.625')),(6,('1.201','.832')),(7,('1.424','1.04'))]:
    c=F(n,2)
    L,B=[S(0,c,c-1,w,i)/c for i,w in enumerate(pair)]
    show('slope',n,3*(L+B))
    assert 3*(L+B)>sigma[n]
# The slope is a lower bound. Use upper enclosures for individual losses
# when at 3 the two depths are unequal.
# The truncated constants below are simultaneous LOWER bounds with 3(a+b)=sigma[7].
a,b=F('0.2797'),F('1.2284')/3-F('0.2797')
assert a<L and b<B and 9*a+3*b-3<0
show('high at 3, upper cost',9*a+3*b-3)
w2={4:('.36','0'),5:('.36','.1'),6:('.72','.4'),7:('1','.3'),9:('1.6','.6'),11:('2','1'),13:('2.3','1.4')}
w3={5:('.25','.4'),6:('.45','.6'),7:('.6','.8'),8:('.8','.95'),9:('1.1','1.1')}
for p,rows in [(2,w2),(3,w3)]:
    for m,pair in rows.items():
        c=F(m,2)
        C=[c,c] if p==2 else [c-F(3,2),c-F(1,2)]
        J=6*sum(S(p,d,d-1-(m%2 if p==2 else 0),w,t) for t,(d,w) in enumerate(zip(C,pair)))
        D=m*sigma[7]-J-(3 if p==3 else 0)
        show('active',p,m,*pair,'loss',D)
        assert D<(0 if p==2 else F(73,100))
for p,c,e,num in [(2,'.5',-1,6),(2,'.5','-1.5',36),(3,'.5','-.5',14),
                  (3,'.5','-2/3',24),(2,0,'-7/6',19),(2,0,'-1.5',39)]:
    D=-12*j.joint(Q,p,c,e)
    assert D==F(num,13) and 0<=-12*P.at(p,c,e)-D<F(1,10**20)
    print('inactive',p,c,e,'cost',D)
K=F('5.216');L=F('6.815')
assert N+F(6,13)*hi(2)+F(14,13)*hi(3)<K
assert N+F(36,13)*hi(2)+F(14,13)*hi(3)<L
def extra(z,w,h):
    # z>=0; 4cosh(t)^3-3cosh(t)=sqrt(1+z), t=asinh(sqrt(z))/3.
    w,h=F(w),F(h)
    assert w>=1 and (4*w**3-3*w)**2>=1+z
    assert 6*hi(w)<h
    return h
f=extra(1,'1.04347','.256')
s=sigma[5];A=F(2,13)
for cost,n,h in [(K,5,77),(K,6,44),(L,6,57)]:
    assert cost+f<(sigma[n]-1)*h*lo(2)
    show('bits',n,cost,(cost+f)/((sigma[n]-1)*lo(2)),h)
assert K+f+2*P.delta*hi(3)<(sigma[6]-1)*51*lo(2)
for t,h,z,w,Fmax in [(6,145,F(80),'1.5','2.433'),(7,91,F(12,5),'1.08408','.485')]:
    r=sigma[t]
    y=h*lo(2)
    m1=(s-1)*y-K-f-s*hi(z)
    m2=(r-1-A)*y-K-extra(z,w,Fmax)+(1+A)*lo(z)
    assert r>1+A and m1>0 and m2>0
    show("two directions",t,h,z,"positive margins",m1,m2)
assert 91*hi(2)+K+f<s*90*lo(2)
# Both Y>X and X>=Y are now covered. For factored differences:
# p4: g^2 d or e < 2^59; (5,6): c^3+a < (1+sqrt(2))*2^(145/2).
assert (1+spec.rootup(2,2))**2 *4*2**145 < 2**150
print("PASS 44 bits direct, 57 after fourth powers, 77/145/91 bits with a fifth power")
