from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'2311-ATG-辅助覆盖-20261220'))
from costs import F,Profile,hi,lo,metric,mu,lm
from functools import lru_cache
from math import log
from itertools import combinations
# X denotes a displacement w*z. Each line is (intercept, slope).
class L(tuple):
    def __new__(cls,a,b=0):
        if isinstance(a,tuple):return super().__new__(cls,a)
        return super().__new__(cls,(a,b))
    def __call__(self,x):return self[0]+self[1]*x
    def __add__(self,o):return L(self[0]+L(o)[0],self[1]+L(o)[1])
    __radd__=__add__
    def __neg__(self):return L(-self[0],-self[1])
    def __sub__(self,o):return self+(-o)
    def __rsub__(self,o):return -self+o
    def __mul__(self,o):return L(self[0]*o,self[1]*o)
    __rmul__=__mul__
def lines(p,k,j,c,e,x,h=0):
    """The lower two slots, linearized near x. h=1 or 2 at p^2*z optional."""
    one=c*0+1 # Fraction or float
    X=L(0,one)
    C=L(c)
    a=X*p
    r=X if x<=c else C
    m=a if p*x<=c else C
    low=L(c*0)
    if k==1:low=r-X*(one/2)
    if k==2:low=(2*r-X) if e>=(2*r-X)(x) else L(e)
    if h:
        b=a*p
        b0=b if p*p*x<=c else C
        if h==1:
            third=b0
            if p==2 and k>=1 and j>=1:
                third=max([L(one),min([C,2+b],key=lambda z:z(x))],key=lambda z:z(x))
                if k==1 and j==2 and 2*x<=c and e<=0 and c>=3*one/2+e:
                    third=min([2+b,C+1,C+b-2*e],key=lambda z:z(x))
            low+=(third-b*(one/2))*(one/(p*p))
        if h==2:
            z=(2*b0-b) if e>=(2*b0-b)(x) else L(e)
            low+=z*(one/(p*p))
    if not j:return [low]
    if not k:
        first=[m]
        det=[L(e)+a]
    else:
        M=C+p*(X-r)
        N=a if x<=c else C
        if k==1:
            first=[M,N+1]
            det=[M+N,L(e+1)+a]
        else:
            eta=L(e)+X-2*r
            if eta(x)>=0:
                first=[M,1+N+p*eta,2+N]
                det=[M+N+1+int(p==2),2*N+p*eta+2,L(e+2)+a]
            else:
                first=[M-p*eta,1+N,1+M]
                det=[2*M-p*eta,L(e+2)+a]
    top=[v-a*(one/2) for v in first] if j==1 else [2*v-a for v in first]+[v-a for v in det]
    return [low+v*(one/p) for v in top]

def breaks(p,c,e):
    return (c,c/p,c/(p*p),e,2*c-e,e/(p*p),(2*c-e)/(p*p),
            (c-2)/4,(c-1)/4,(1+2*e)/4)

@lru_cache(None)
def slots(p,segments):
    ends={F(1),F(p)}
    for a,b,k in segments:
        for s in [1,p,p*p]:
            for z in (a/s,b/s):
                if 1<z<p:ends.add(z)
    def occ(z):return next((k for a,b,k in segments if a<=z<b),0)
    ends=sorted(ends)
    out=[]
    for l,r in zip(ends,ends[1:]):
        z=(l+r)/2
        out.append((l,r,occ(z),occ(z*p),occ(z*p*p)))
    return out

@lru_cache(None,typed=True)
def parts(p,k,j,h,c,e):
    # Split at every kink of the formula, and every crossing of its affine terms.
    R=3*c+abs(e)+10
    S=sorted({0*c,R}|{v for v in breaks(p,c,e) if 0<v<R})
    out=[]
    for a,b in zip(S,S[1:]):
        qs=lines(p,k,j,c,e,(a+b)/2,h)
        points={a,b}
        for u,v in combinations(qs,2):
            D=u-v
            if D[1]:
                z=-D[0]/D[1]
                if a<z<b:points.add(z)
        points=sorted(points)
        for l,r in zip(points,points[1:]):
            lin=min(qs,key=lambda f:f((l+r)/2))
            if out and out[-1][2]==lin:out[-1]=(out[-1][0],r,lin)
            else:out.append((l,r,lin))
    return out

def joint(q,p,c,e,w=0,t=0,exact=True):
    cast=F if exact else float
    c,e,w=map(cast,(c,e,w))
    assert c>=0 and w>=0 and p in (2,3) and t in (0,1)
    assert w*(p if p==3 else 2)<3*c+abs(e)+10
    s=-w*(metric(t) if exact else float(metric(t)))
    for l,r,k,j,h in slots(p,tuple(q.seg)):
        l,r=cast(l),cast(r)
        for a,b,(A,B) in parts(p,k,j,h,c,e):
            if w==0:
                if a==0:s+=A*(1/l-1/r)
                break
            v=max(l,a/w);u=min(r,b/w)
            if v<u:s+=A*(1/v-1/u)+(lm(w*B,u/v) if exact else w*B*log(u/v))
    if exact:assert isinstance(s,F)
    return s/cast(q.R)
def tune(q,p,c,e,t,den=1000):
    # Exploration only; passed weights are replayed by joint with exact=True.
    n=int(float(c)*den)+1
    f=lambda k:joint(q,p,float(c),float(e),k/den,t,False)
    i=0;j=n
    while j-i>8:
        m=(2*i+j)//3;r=(i+2*j)//3
        if f(m)>f(r):j=r
        else:i=m
    a=max([0,*range(i,j+1)],key=f)
    return f(a),F(a,den)
def prof(a,b,c=4):
    return Profile([(1,F(a),1),(F(a),F(b),2),(F(b),F(c),1)])
if __name__=='__main__':
    q=prof(F(7,6),F(19,6))
    for p,s in [(2,[(F(5,2),-F(1,4)),(F(5,2),0),(F(11,4),0),(F(9,4),-F(1,4)),(F(3,2),-F(1,2)),(2,0),(F(7,2),F(3,2)),(F(1,2),-1),(0,-F(3,2)),(0,-F(9,4))]),(3,[(F(1,2),-F(25,18)),(F(1,2),-F(7,5)),(F(1,2),-F(1,2)),(F(1,6),-F(3,2)),(F(5,6),-F(5,6))])]:
        for c,e in s:
            wt=[tune(q,p,c,e,t)[1] for t in range(2)]
            v=[joint(q,p,c,e,w,t) for t,w in enumerate(wt)]
            print(p,c,e,'wt',*(str(w) for w in wt),'gain',*(round(float(g),8) for g in v),'avg', round(float(sum(v)/2),8))
