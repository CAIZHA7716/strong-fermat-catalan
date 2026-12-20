"""Small rational interval checker for v5 single-mark comparisons. No CAS."""
from fractions import Fraction as F
from functools import lru_cache
from pathlib import Path
from runpy import run_path
import contextlib, io

if not __debug__:
    raise ValueError('run without -O')
with contextlib.redirect_stdout(io.StringIO()):
    base = run_path(str(Path(__file__).resolve().parents[2]/'sixty-check.py'))
ln=base['ln']

def lo(x):
    return ln(F(x))[0]
def hi(x):
    return ln(F(x))[1]
def lm(q,x):
    return q*(lo(x) if q>=0 else hi(x))
def metric(t):
    return hi(2)/2-lm(1-2*t,3)/4
def mu(a,b):
    return 1/F(a)-1/F(b)
def L(x):
    return x*lo(x) if x else 0
def U(x):
    return x*hi(x) if x else 0

# pi/4=4 arctan(1/5)-arctan(1/239). Euler's constant by trapezoids.
def atan(x,n):
    return sum(F(-1 if j%2 else 1,(2*j+1)*x**(2*j+1)) for j in range(n))
pi_low=16*atan(5,8)-4*atan(239,3)
gamma_low=sum(F(1,k) for k in range(1,513))-hi(512)-F(1,1024)
Gamma=F('2.41509')
assert gamma_low+lo(2*pi_low)>Gamma

class Profile:
    def __init__(self, intervals):
        seg=self.seg=[(F(a),F(b),k) for a,b,k in intervals]
        rev=[(1/b,1/a,k) for a,b,k in seg]
        assert all(1<=a<b<=5 and k in (1,2) for a,b,k in seg)
        assert all(l[1]<=r[0] for l,r in zip(seg,seg[1:]))
        R=self.R=sum(k*(b-a) for a,b,k in rev)
        self.delta=sum(b-a for a,b,k in rev if k==2)/R
        C=D=Q=F(0)
        for a,b,k in rev:
            C+=k*k*(U(b)-L(a)-L(b-a)-(b-a)*Gamma)/2
            for c,d,h in rev:
                if b<=c:
                    C-=k*h*(L(d-a)-U(c-a)-U(d-b)+L(c-b))/2
                D+=k*h*(U(b+d)-L(b+c)-L(a+d)+U(a+c))/4
                for r in (2,3,4):
                    Q+=hi(2 if r==4 else r)*k*h*max(0,min(b,d/r)-max(a,c/r))
        self.phi=(C+D+Q)/(2*R)

    def isolated(self,c,e,w,t):
        c,e,w=map(F,(c,e,w))
        assert 0<=c and e<=c and w>=0
        if w==0:
            return min(0,e)*self.delta
        g=-w*metric(t)
        for l,r,k in self.seg:
            def cut(u):
                return max(l,min(r,u/w))
            if k==2:
                a,b=cut(e),cut(2*c-e)
                g+=w*lo(a*b/l/r)+e*mu(a,b)+2*c*mu(b,r)
            else:
                a=cut(c)
                g+=w*lo(a*a/l/r)/2+c*mu(a,r)
        return g/self.R

if __name__=='__main__':
    for a,b,d,K in [(F(11,10),F(11,4),4,'-.382526'),(F(7,6),F(19,6),4,'-.38864')]:
        p=Profile([(1,a,1),(a,b,2),(b,d,1)])
        print(p.R,p.delta,float(p.phi))
        assert p.phi<F(K)
