from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'勒让德-六次根-20261220'))
from orbit import rootup,bootstrap
from quartic import joint,profile,price
from family import F,lo,hi,metric,lm,show

# L36 and A18 on the same rational j. Decimal weight strings are rationals.
den=profile('1.5','4','4.75')
sq=profile('1.15','2','5')
tau=F('1.31304')
sig=F('1.03564')
from functools import lru_cache
@lru_cache(None)
def l36(display=False):
    f=den
    def z2(e):return joint(f,2,0,e)
    def z3(e):return joint(f,3,'.5',e,0,1)
    def iso(c,e,u,v):
        return f.isolated(c,e,u,0)+f.isolated(c,e,v,1)
    s=iso(6,5,'2.470','1.877')/2
    inc=6*iso('.5','.5','.209','.159')
    assert s>tau and inc>tau
    two=[24*z2('-11/6')+12*joint(f,2,'.5',-1,'.210'),
         36*z2('-5/3')+2]
    for n in range(12,18):
        d=F(n,2)
        h=F(n+2,12)-3
        # n=17 starts an isolated tail via (6,4) plus 5 increments.
        if n==17:u=6*iso(6,4,'2.362','1.610')+5*inc
        else:
            w,v=[('2.440','1.208'),('2.65','1.35'),('2.88','1.55'),('3.05','1.72'),('3.28','1.91')][n-12]
            u=6*(joint(f,2,d,d-2,w,0)+joint(f,2,d,d-2,v,1))
        two.append(24*z2(h)+u-n*tau)
    three=[36*z3(-1),3+24*z3('-.75')+6*(f.isolated(3,2,'1.181',0)+F(1,2)+f.isolated(4,3,'1.208',1))-12*tau]
    K=36*(metric(1)+den.phi)+hi(4)-lm(min(two),2)-lm(min(three),3)
    if display:
        show('L36 phi, slope, increment, K',f.phi,s,inc,K)
        show('L36 2',*two)
        show('L36 3',*three)
    return K,two,three
@lru_cache(None)
def a18(display=False):
    f=sq
    def z2(e):return joint(f,2,0,e)
    def z3(c,e):return joint(f,3,c,e,0,1)
    def iso(c,e,u,v):
        return f.isolated(c,e,u,0)+f.isolated(c,e,v,1)
    s=F(3,2)*iso(2,1,'.741','.563')
    inc=3*iso(2,2,'1.048','.634')
    assert s>sig and inc>2*sig
    ax=12*z2('-1.5')
    two=[ax+6*joint(f,2,1,0,'.274',0)-2*sig,
         ax+3*(joint(f,2,3,2,'1.372',0)+joint(f,2,3,2,'.317',1))-4*sig,
         ax+3*iso(5,4,'2.343','1.584')-6*sig,
         18*z2('-4/3'),18*z2('-2/3'),
         ax+6*z2(0)]
    three=[3+9*(z3('1/6','-7/6')+z3('5/6','-.5')),
           F('4.5')+9*(z3('1/6','-7/6')+z3('7/6','-1/6'))-2*sig,
           F('4.5')+6*(z3('.5','-.5')+z3('1.5','.5'))+
                 3*(f.isolated('1.5','.5','.473',0)+f.isolated('2.5','1.5','.771',1))-4*sig,
           3+6*z3('.5','-.5')+12*z3('.5','-.75')]
    K=F(15,2)*hi(3)+18*sq.phi-lm(min(two),2)-lm(min(three),3)
    if display:
        show('A18 phi, slope, increment, K',f.phi,s,inc,K)
        show('A18 2',*two)
        show('A18 3',*three)
    return K,two,three
@lru_cache(None)
def eg(J):
    # z <= 3/2 + sqrt(27 J /4)
    t=rootup(F(3,2)+rootup(F(27*J,4),2),6)
    return 12*hi((t+1/t)/2)-lo(J)
@lru_cache(None)
def ag(J):
    # 1 small W, two large W. Bound the product of large moduli with the reciprocal of the small one.
    assert J>=100
    v=F(1,25*J)
    assert (1+4*v)**3<27*J*v
    # |W|>=1 implies 27 J <= 125 |W|^2
    assert 125<27*J
    return 3*hi(1+rootup(v,3))+6*hi(1+rootup(F(125,27*J),6))-3*lo(1-4*v)
@lru_cache(None)
def bestJ(H,K):
    J=1
    for i in range(4):
        gap=H-(H+K+eg(J))/tau
        if gap<=hi(2):return 1
        u=1
        while hi(2*u+1)<gap:u*=2
        if J>=u:return J
        J=u
    return J
def check(h,Ks,Kd,display=False):
    H=F(h)
    J=bestJ(H,Kd)
    if J<100:return False
    b=(Ks+ag(J)-sig*lo(1-F(1,J)))/(sig-1)
    if display:show(f'at {h}, J {J}, E, upper',ag(J),b)
    return b<H


from functools import lru_cache
import json
if not __debug__:raise RuntimeError("enable assertions")
def two_class(e):
    assert e==0 or e>=12
    if e==0:return 0
    if e%2==0:return 12
    return min(e,21)
def three_class(e):
    assert e==0 or e>=12
    return 0 if not e else min(e,15)
@lru_cache(None)
def bounds(v,w):
    D,d2,d3=l36()
    A,s2,s3=a18()
    # 2: n even has better logarithmic derivative. 3: use the lower bound from the small/large roots.
    if v:
        if v==12:h=F(-1,2)
        else:h=F(v+6,12)-3
        g2=12*joint(sq,2,0,h)+6*joint(sq,2,0,0)
        l2=min(d2[2:])
    else:g2=min(s2[:5]);l2=min(d2[:2])
    if w:
        h=F(-1,2) if w==12 else min(F(-1,2),F(w-3,12)-F(3,2))
        g3=3+6*joint(sq,3,'.5','-.5',0,1)+12*joint(sq,3,'.5',h,0,1)
        l3=d3[1]
    else:g3=min(s3[:3]);l3=d3[0]
    assert g2>=min(s2) and g3>=min(s3)
    Kd=36*(metric(1)+den.phi)+hi(4)-lm(l2,2)-lm(l3,3)
    Ks=F(15,2)*hi(3)+18*sq.phi-lm(g2,2)-lm(g3,3)
    assert Kd<=D and Ks<=A
    return Kd,Ks
def shell(v,w):
    Kd,Ks=bounds(v,w)
    h=179
    assert check(h,Ks,Kd)
    while h>80 and check(h-1,Ks,Kd):h-=1
    X=bestJ(h,Kd)
    b=(Ks+ag(X)-sig*lo(1-F(1,X)))/(sig-1)
    assert b<h
    k=next(i for i in range(75,226) if tau*lo(2)*i>h+Kd+eg(bestJ(i*lo(2),Kd)))
    return h,k,X,b
def table():
    assert tau>1 and sig>1
    l36(True)
    a18(True)
    print('v2 v3 H bitsC J upper_at_H')
    out={}
    for v in (0,12,13,15,17,19,21):
        out[v]={}
        for w in (0,12,13,14,15):
            h,k,J,b=shell(v,w)
            hb=next(i for i in range(1,300) if i*lo(2)>h)
            assert h<=179 and k<=222 and hb<=259
            out[v][w]=[hb,k]
            print(v,w,h,k,J,round(float(b),7))
    Path(__file__).with_name('height.json').write_text(json.dumps(out,separators=(',',':'))+'\n')
    print('PASS H<179, C<2^222 for all twelve-full under G and local estimates.')
if __name__=='__main__':table()
