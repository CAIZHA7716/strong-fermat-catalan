"""Link the rational eigenforms used by the T_5 check to the short models."""
from pathlib import Path
from fractions import Fraction as Q
from contextlib import redirect_stdout
from io import StringIO
import sys
if not __debug__:raise RuntimeError('do not optimize')
from planes import refs
here=Path(__file__).resolve().parent
sys.path.insert(0,str(here.parent/'2311-共同迹筛-20261220'))
import levels as L
s=StringIO()
with redirect_stdout(s):L.check()
assert s.getvalue().splitlines()==(here.parent/'2311-共同迹筛-20261220'/'levels.txt').read_text('utf8').splitlines()
gp=(here/'curves.txt').read_text('utf8').splitlines()
assert gp[-1].startswith('PASS 22') and len(gp)==23
seen=set()
for row,(i,d) in zip(gp[:-1],((i,d) for i,U in enumerate(L.twists) for d in U),strict=True):
    a,b=(refs+ [(-9,0)])[i]
    k,h,z,N,r,t,p,q=map(Q,row.split())
    C=L.tw(i,d)
    c4,c6,disc=L.inv(C)[:3]
    assert k==i+1 and z==d and c4==-48*a*(h*z)**2 and c6==-864*b*(h*z)**3
    assert r==L.cond(i,d,2)[0] and t==L.cond(i,d,3)[0]
    assert N==2**int(r)*3**int(t)
    assert (p,q)==(L.trace(C,5),L.trace(C,7))
    seen.add((N,p,q))
assert len(seen)==22
print('PASS 22 distinct newforms, short equations, conductor exponents, a5 and a7')
for N in (3,6,9,18,27,54,96,288,864):print('level',N,'dimension',L.new(N))

