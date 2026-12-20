"""Check the outward rounding used by FifthLog against the original exact profile.
No floating point is used to establish any bound.
"""
from fractions import Fraction as F
from pathlib import Path
import sys
if not __debug__:raise RuntimeError('assertions required')
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'245-255-三十六次覆盖-20261220'))
from bound import Profile,mu,arch,lo,hi,check
check()
a,b,c=map(F,('1.375','3.792','4.125'))
m=Profile([(1,a,1),(a,b,2),(b,c,1)])
s=F(3,5)*(m.isolated(5,4,'2.195',0)+m.isolated(5,4,'1.667',1))
def at2(h,d):
    return h*m.delta-(mu(1,a)*min(h+d,1)/2+mu(a,b/2)*(min(h,F(1,2))+min(1,h)*F(1,2))
                       +mu(b/2,2)*min(h,F(1,2)))/m.R
def at3():
    return m.delta/2-(mu(1,b/3)/3+mu(b/3,a)/6)/m.R
costs=(36*at2(F(3,2),0),36*at2(F(1),F(1,2))+3*s,36*at2(F(1,3),F(1,2))+5*s,6*s)
c3=(36*at3(),30*at3()+2*s-F(3,2))
assert all(type(x) is F for x in costs+c3)
actual=[s,arch(48),m.phi,max(costs),max(c3),15*m.delta]
goal=list(map(F,['1.30826','25.434027','-0.35409597','10.18313178','4.83884926','5.69420450']))
for i,(label,x,y) in enumerate(zip(['sigma','K','phi','loss2','loss3','loss5'],actual,goal)):
    assert type(x) is F
    margin=(x-y)*(1 if not i else -1)
    assert margin>0
    print(label,('>' if not i else '<'),y,'strict margin >', (10**12*margin-1)//1,'/ 10^12')
assert 114 < 165*lo(2) and hi(2)<F('0.6931471808')
print('PASS one-sided bounds in FifthLog.lean')
# If 8 t^5 is targeted its positive 2-order is 3 (t odd), or >= 8.
# When 3 is a unit on both terms the n=0 cost applies in both directions.
for label,x,y in [('all t, right at 2',max(costs[1],costs[3]),goal[3]-F('2.333')),
                  ('odd t, right at 2',costs[1],goal[3]-F('2.908')),
                  ('st unit, either at 3',c3[0],goal[4]-F('0.372'))]:
    assert x<y
    print(label,'<',y,'strict margin >',(10**12*(y-x)-1)//1,'/ 10^12')
print('PASS oriented bounds in FifthDirected.lean')

