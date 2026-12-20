"""Cross-check the piecewise affine integrator. No interval output is sourced from this test."""
from joint import *
def scalar(p,k,j,h,c,e,x):
    x,c,e=map(F,(x,c,e))
    u=min(c,x)
    low=[0,u-x/2,min(2*u-x,e)][k]
    X=p*x
    if not k:
        raw=min(c,X)
        val=[0,raw-X/2,min(2*raw-X,e)][j]
    else:
        m,N=(c,X) if x<=c else (c+p*(x-c),c)
        t=e+x-2*u
        if k==1:
            raw=min(m,1+N)
            det=min(c+p*(x-u)+N,1+X+e)
        elif t<0:
            raw=min(1+min(m,N),m+p*(-t))
            det=min(2*m-p*t,2+X+e)
        else:
            raw=min(m,1+N+min(1,p*t))
            det=min(1+(p==2)+m+N,2+2*N+p*t,2+X+e)
        val=[0,raw-X/2,min(2*raw,det)-X][j]
    X=p**2*x
    b=min(c,X)
    more=[0,b-X/2,min(2*b-X,e)][h]
    if h==1 and p==2 and k and j:
        more=max(1,min(c,2+X))-X/2
        if (k,j)==(1,2) and X<=2*c and e<=0 and c-e>=F(3,2):
            more=min(c+min(1,X-2*e),X+2)-X/2
    return low+F(val,p)+F(more,p*p)

def table():
    N=0
    for p in [2,3]:
        for k in range(3):
            for j in range(3):
                for h in (range(3) if p==2 else (0,)):
                    for c,e in [(0,-1),(F(1,2),-F(1,2)),('2.5','-.25'),('2.5',0),
                                ('2.75',0),('2.25','-.25'),('1.5','-.5'),(2,0),('3.5','1.5'),
                                ('.5',-1),(0,'-1.5'),('.5',-F(25,18)),('.5','-1.5'),
                                ('.5','-1.4'),(3,2),('3.5',3),(1,'-.25'),('.5',0),('1.5',1)]:
                        c,e=F(c),F(e)
                        T=parts(p,k,j,h,c,e)
                        for a,b,f in T:
                            assert a<b and all(isinstance(u,(int,F)) for u in (a,b,*f))
                            # Include the breakpoints only on a side where the formula is continuous.
                            for x in ((3*a+b)/4,(a+b)/2,(a+3*b)/4,(99*a+b)/100,(a+99*b)/100):
                                assert f(x)==scalar(p,k,j,h,c,e,x),(p,k,j,h,c,e,x,f(x),scalar(p,k,j,h,c,e,x))
                                N+=1
    print('affine point checks',N)
    return N
if __name__=='__main__':
    table()
    from bound11 import m,at2,at3,s
    for args in [(2,'.5',-1,'.128',0),(2,0,'-1.5',0,0),(2,'2.5',0,'.641',0),(2,'3.5','1.5','.347',1),
                 (3,'.5','-1.5',0,1)]:
        p,c,e,w,t=args
        c,e,w=map(F,(c,e,w));whole=-w*metric(t)
        for a,b,k,j,h in slots(p,tuple(m.seg)):
            points={a,b}
            if w:
                for z in range(0,250):
                    r=F(z,16*w)
                    if a<r<b:points.add(r)
            grid=sorted(points)
            for l,r in zip(grid,grid[1:]):
                x=(3*l+r)/4;y=(l+3*r)/4
                f=lambda z:scalar(p,k,j,h,c,e,w*z)
                slope=(f(y)-f(x))/(y-x)
                intercept=f(x)-slope*x
                assert all(f(z)==intercept+slope*z for z in ((9*l+r)/10,(l+9*r)/10,(l+r)/2))
                whole+=mu(l,r)*intercept+lm(slope,r/l)
        assert abs(whole/m.R-joint(m,*args))<F(1,10**15)
    print("five integral checks PASS")
