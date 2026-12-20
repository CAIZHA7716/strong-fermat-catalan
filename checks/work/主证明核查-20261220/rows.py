"""Numerical audit of the local and global inequalities used for 11 and 12.
A local entry (depth, derivative bound, flag, weight) is a premise.
The original search limits and logs are inputs checked at the end.
"""
from spectral import Q,Step,metric,down,up,hi,lo,lm,rootup,show,cache
from pathlib import Path
from itertools import product
import json
if not __debug__:raise RuntimeError("assertions needed")
HERE=Path(__file__).resolve().parent
F12=HERE.parent/'十二重-十八标记-20261220'
F11=HERE.parent/'2311-双覆盖缩界-20261220'
def L36(n):
    assert n in (11,12)
    if n==12:
        q=Step('1.5','4','4.75')
        tau=Q('1.31304')
        weights=('2.470','1.877')
        add=('.209','.159')
        short='.210'
    else:
        q=Step('1.372','3.886','4.26')
        tau=Q('1.25322')
        weights=('2.390','1.816')
        add=('.221','.168')
        short='.234'
    slope=(6*q.shortlong(Q(n,2),Q(n,2)-1,*weights)-2*(12-n)*q.delta)/n
    inc=6*q.shortlong('.5','.5',*add)
    assert min(slope,inc)>tau>1
    # Disjoint alternatives: units at 2, b even, N even.
    d2=[24*q.at(2,0,'-11/6')+12*q.at(2,'1/2',-1,short),
        2+36*q.at(2,0,'-5/3')]
    d3=[36*q.at(3,'1/2',-1)]
    table={11:[(11,'2.39','1.095')],12:[(12,'2.440','1.208'),
        (13,'2.65','1.35'),(14,'2.88','1.55'),(15,'3.05','1.72'),(16,'3.28','1.91')]}
    for v,a,b in table[n]:
        X=Q(v,2)
        d2.append(6*q.shortlong(X,X-2,a,b,2)+24*q.at(2,0,Q(v+2,12)-3)-tau*v)
    if n==12:
        d2.append(24*q.at(2,0,'-17/12')+6*q.shortlong(6,4,'2.362','1.610')+5*inc-17*tau)
        d3.append(6+24*q.at(3,'1/2','-3/4')+6*(q.at(0,3,2,'1.181')+q.at(0,4,3,'1.208',1))-12*tau)
    else:
        d2.append(24*q.at(2,0,-1)+6*q.shortlong(6,4,'2.5','1.752')+10*inc-22*tau)
        d3.append(6+24*q.at(3,'1/2','-5/6')+6*(q.at(3,'5/2','3/2','.879')+q.at(3,'7/2','5/2','.993',1))-11*tau)
        d3.append(6+24*q.at(3,'1/2','-1/2')+6*(q.at(0,'5/2','3/2','1.013')+q.at(0,'7/2','5/2','1.095',1))+11*inc-22*tau)
    show('L36',n,'Phi, slope, increment, tau',q.phi,slope,inc,tau)
    show('D2',*d2);show('D3',*d3)
    return q,tau,d2,d3
def A18():
    q=Step('1.15',2,5)
    sig=Q('1.03564')
    inc=3*q.shortlong(2,2,'1.048','.634')
    slope=Q(3,2)*q.shortlong(2,1,'.741','.563')
    assert sig<slope and 2*sig<inc
    a=12*q.at(2,0,'-3/2')
    l2=[a+6*q.at(2,1,0,'.274')-2*sig,
        a+3*q.shortlong(3,2,'1.372','.317',2)-4*sig,
        a+3*q.shortlong(5,4,'2.343','1.584')-6*sig,
        18*q.at(2,0,'-4/3'),18*q.at(2,0,'-2/3')]
    # For n>0, the six small roots have integral derivative.
    # index 12 covers ALL positive even valuations at 2.
    l2p={v:6*q.at(2,0,0)+12*q.at(2,0,min(0,Q(v+6,12)-(2 if v%2==0 else 3)))
         for v in [12,13,15,17,19,21]}
    z=lambda d,e:q.at(3,d,e)
    l3=[3+9*(z('1/6','-7/6')+z('5/6','-1/2')),
        Q(9,2)+9*(z('1/6','-7/6')+z('7/6','-1/6'))-2*sig,
        Q(9,2)+6*(z('1/2','-1/2')+z('3/2','1/2'))+3*(
             q.at(0,'3/2','1/2','.473')+q.at(0,'5/2','3/2','.771',1))-4*sig]
    l3p={v:3+6*z('1/2','-1/2')+12*z('1/2',Q(-1,2) if v==12 else min(Q(-1,2),Q(v-3,12)-Q(3,2))) for v in [12,13,14,15]}
    show('A18 Phi, slope, increment, sigma',q.phi,slope,inc,sig)
    show('A2',*l2);show('A2 positive',*l2p.values())
    show('A3',*l3);show('A3 positive',*l3p.values())
    return q,sig,{0:min(l2),**l2p},{0:min(l3),**l3p}
def B60():
    q=Step('1.303','3.556','4.897')
    sig=Q('1.18119')
    slope=q.shortlong(3,2,'1.250','.823')
    assert slope>sig
    A,B,C,D,E,F,G=(q.shortlong(*row,2)/2 for row in [
        ('5/2','-1/4','.636',0),('5/2',0,'.636',0),('11/4',0,'.700',0),
        ('9/4','-1/4','.573',0),('3/2','-1/2','.382',0),(2,0,'.509',0),
        ('7/2','3/2','1.083','.338')])
    l2=[48*A+12*q.at(2,'1/2',-1,'.127'),24*C+24*D+12*E-3*sig,
        min(24*G,18*G)+36*F-9*sig,
        2+48*B+12*q.at(2,0,'-3/2')]
    z=lambda e:q.at(3,'1/2',e)
    l3=[54*z('-25/18')+6*z('-1/2'),
        54*z('-25/18')+Q(3,2)+3*(q.at(0,'3/2','1/2','.383')+q.at(0,'5/2','3/2','.650',1))-3*sig,
        54*z('-71/54')+6*z('-7/6'),60*z('-11/10'),60*z('-26/27')]
    show('B60 Phi, slope, sigma',q.phi,slope,sig)
    show('B2',*l2);show('B3',*l3)
    return q,sig,l2,l3
def charge(a,b):return lm(a,2)+lm(b,3)
def fees(n):
    d,tau,l2,l3=L36(n)
    x,sig,g2,g3=A18() if n==12 else B60()
    print('slot patterns (p,k,j,h)',sorted(d.seen|x.seen))
    D=36*(metric(1)+d.phi)+hi(4)
    out={}
    if n==12:
        A=Q(15,2)*hi(3)+18*x.phi
        for i,j in product(g2,g3):
            d2=min(l2[2:]) if i else min(l2[:2])
            out[i,j]=(D-charge(d2,l3[int(j!=0)]),A-charge(g2[i],g3[j]))
    else:
        B=60*(metric(1)+x.phi)+hi(4*9**8)-6*lo(2)
        for i,j in product(range(5),range(6)):
            d2=l2[[0,1,1,2,3][i]]
            d3=l3[[0,0,0,0,1,2][j]]
            out[i,j]=(D-charge(d2,d3),B-charge(g2[min(3,i)],g3[min(4,j)]))
    return tau,sig,out
@cache
def E(J):
    # 12 log cosh((log z)/6) - log J, increasing with z.
    a=rootup(Q(3,2)+rootup(Q(27*J,4),2),6)
    return 12*hi((a+1/a)/2)-lo(J)
@cache
def EA(J):
    # One small root and two large roots for the A18 cover.
    s=Q(1,25*J)
    assert 27*J*s>(1+4*s)**3 and J>=100
    return 3*hi(1+rootup(s,3))+6*hi(1+rootup(Q(125,27*J),6))-3*lo(1-4*s)
def ratio(u):
    u=Q(u)
    return (1+u)*(81*(1+u**3)+3560*u*(1+u))**3/(4*u*(9*(1-u))**8)
@cache
def EB(J,style):
    u=Q(1,100*J)
    assert 0<u<1 and max(ratio(u),ratio(1/u))<J
    v=1-Q(3560,81)*u*(1+u)-u**3
    assert v>0
    outer=6*hi(1+rootup(u,3))+8*hi(1+u)-3*lo(v)-lo(1-u)
    if style=='circle':
        # Inner and outer circles r and 1/r. Bound 24 log cosh(log(r)/6)
        # by (log r)^2/3. No complex series or phase estimates.
        r=Q(2)
        for i in range(24):
            s=(r+1)/2
            if ratio(s)<J:r=s
            else:break
        a=Q(1);b=r
        for i in range(12):
            s=(a+b)/2
            if ratio(s)<J:b=s
            else:a=s
        assert 1<b<1/u and max(ratio(b),ratio(1/b))<J
        return outer+hi(b)**2/3
    assert style=='first'
    # Keep c_1 only. Use the real-part Fourier bound on all other coefficients.
    rho=Q(67,100)
    assert Q(4,81)>rho**8*max(1,ratio(100),ratio(Q(1,100)))
    t=rootup(Q(4,81*J),8)
    a=t/rho
    assert a<1
    sums=[2*hi(100)*a**k/(1-a**8) for k in [8,9,2,3,4,5,6,7]]
    sums[1]+=Q(8,3)*rootup(2,2)*t
    mid=(2*sums[0]**2+2*sums[4]**2+sum((sums[k]+sums[-k])**2 for k in (1,2,3)))/6
    return outer+mid

def high_ratio(h,D,tau):
    # H >= h -> Q=max(1,|j|) >= J. Find a useful *rational* J,
    # not necessarily a power of two. Every step proves its own premise.
    J=1
    for _ in range(8):
        gap=h-(h+D+E(J))/tau
        if gap<=hi(J+1):break
        # A few bits of precision suffice for the comparison.
        a,b=J,2*J
        while hi(b+1)<gap:a,b=b,2*b
        for _ in range(9):
            s=(a+b)//2
            if hi(s+1)<gap:a=s
            else:b=s
        assert hi(a+1)<gap
        if a<=J:break
        J=a
    return J

def read_caps(n):
    if n==12:
        caps=json.loads((F12/'height.json').read_text('utf-8-sig'))
        data={}
        for s in (F12/'height.txt').read_text('utf-8-sig').splitlines():
            f=s.split()
            if f and f[0].isdigit():
                i,j,h,k,_,_=f
                t,e=caps[i][j]
                assert e==int(k) and int(h)<t*lo(2)
                assert (int(i),int(j)) not in data
                data[int(i),int(j)]=(Q(h),e,t)
        assert len(data)==35
        return data
    data={}
    for s in (F11/'limits.txt').read_text('utf-8-sig').splitlines():
        f=s.split()
        if f and f[0].isdigit():
            i,j,h,u,k,_,_=f
            cap=int(u)*10**6
            assert Q(h)<3*int(k)*lo(2) and 8*cap**11<2**(3*int(k))
            assert (int(i),int(j)) not in data
            data[int(i),int(j)]=(Q(h),cap,int(k))
    # C# indexes by i*6+j, Python reads the next 30 lines positionally.
    assert len(data)==30 and list(data)==list(product(range(5),range(6)))
    raw=(F11/'limits.txt').read_text('utf-8-sig').splitlines()[7:37]
    for r,x in enumerate(raw):
        f=x.split(' ')
        assert tuple(map(int,f[:2]))==divmod(r,6)
        assert (Q(f[2]),int(f[3])*10**6,int(f[4]))==data[divmod(r,6)]
    # Comparisons must preserve BOTH caps when merging residue classes.
    def dominates(v,w):
        assert all(x>=y for x,y in zip(data[v][1:],data[w][1:])),(v,w)
    for j in range(6):
        for i in range(2):dominates((i,j),(i+1,j))
    for i in range(5):
        for j,k in [(0,2),(2,0),(0,1),(1,3)]:dominates((i,j),(i,k))
    return data

def test(n,style='circle',brief=False):
    t,s,f=fees(n)
    data=read_caps(n)
    assert data.keys()==f.keys()
    checks=[]
    for ij,(D,A) in f.items():
        h,k,b=data[ij]
        J=high_ratio(h,D,t)
        if n==12:
            assert J>=100
            right=(A+EA(J)-s*lo(1-Q(1,J)))/(s-1)
            X=k*lo(2)
        else:
            assert J>=1000
            right=(A+EB(J,style))/(s-1)+hi(1+Q(1,J))
            X=11*lo(k)
        L=high_ratio(X,D,t)
        slack=t*X-h-D-E(L)
        checks.append((h-right,slack,ij))
        if not brief:show('row',*ij,h,k,b,J,L,'margins',h-right,slack)
    for i in range(2):
        v=min(checks,key=lambda r:r[i]);show('minimum margin',i,v[i],v[2])
    failures=[(ij,float(x),float(y)) for x,y,ij in checks if x<=0 or y<=0]
    if failures:print('FAIL',failures)
    assert not failures
    print('PASS',n,len(checks),style if n==11 else 'A18','all strict height and integer caps')
if __name__=='__main__':
    test(12)
    test(11)
    test(11,'first',True)

