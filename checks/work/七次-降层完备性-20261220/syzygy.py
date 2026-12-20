"""Degree 42 identities and exact recovery, in the coordinates of the search."""
import sys
from pathlib import Path
from fractions import Fraction
from ast import literal_eval
from math import gcd
import planes as p
sys.path.insert(0, str(Path(__file__).resolve().parents[1]/'七次-从参考曲线生成-20261220'))
import covariants as c
if not __debug__: raise RuntimeError("Keep assertions enabled")
def inspect(tag,f):
    h,k,J=c.cov(f)
    g=c.check_identity(f,h,k,J)
    assert g==1728*p.invariant(f)
    for v,q in [(f,4),(h,6),(k,14),(J,21)]:
        assert v and all(sum(a)==q and type(t) is int for a,t in v.items())
    print(tag,len(f),len(h),len(k),len(J),g//1728)
    return h,k,J,g
f=c.poly({310:1,31:1,103:1})
h,k,J,g=inspect('standard',f)
assert g==1728 and h==c.poly({501:1,150:1,15:1,222:-5})
for i,(a,b) in enumerate(p.refs[1:],2):
    f=p.dic(lambda x,y,z:(p.forward if i==2 else p.reverse)(a,b,x,y,z))
    inspect('exclude'+str(i),f)
points={}
for row in p.points.read_text('utf8').splitlines():
    if not row.startswith('point '):continue
    v,z=row.split(' gives ')
    _,i,v=v.split(' ',2)
    P=literal_eval(v)
    assert gcd(*P)==1 and (int(i),P) not in points
    points[int(i),P]=literal_eval(z)
hits,sols=0,set()
for row in p.source.read_text('ascii').splitlines():
    if not row.startswith('F '):continue
    i,*r=map(int,row.split()[1:])
    f={tuple(r[j:j+3]):r[j+3] for j in range(0,len(r),4)}
    h,k,J,g=inspect(i,f)
    d,n=[(1,6),(72,864),(-12,144),(4,48),(8,96),(8,96),(Fraction(1,2),3)][i-4]
    assert -g*d**7==n**6
    for j,P in list(points):
        if i!=j: continue
        assert c.val(f,P)==0
        A=Fraction(abs(c.val(J,P)),n**3)
        B=Fraction(-c.val(k,P),n**2)
        C=Fraction(c.val(h,P),d)
        assert A**2+B**3==C**7
        ans=None
        if A*B*C and (A.denominator,B.denominator,C.denominator)==(1,1,1) and gcd(int(B),int(C))==1:
            ans=tuple(map(int,(A,B,C)))
            hits+=1
            sols.add(ans)
        assert points.pop((j,P))==ans
assert not points and hits==6 and len(sols)==5
print("PASS integral covariants, 14 polynomial identities and recovery via J:",sorted(sols))
