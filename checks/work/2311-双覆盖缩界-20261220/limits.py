from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'十二重-十八标记-20261220'))
from height import F,lo,hi,lm,metric,eg,joint,profile,show
from family import ratio,err60
from functools import lru_cache
if not __debug__: raise RuntimeError('enable assertions')
den=profile('1.372','3.886','4.26')
cube=profile('1.303','3.556','4.897')

tau=F('1.25322')
sigma=F('1.18119')
def iso(q,c,e,u,v):
    return q.isolated(c,e,u,0)+q.isolated(c,e,v,1)
@lru_cache(None)
def l36():
    q=den
    def z2(e):return joint(q,2,0,e)
    def z3(e):return joint(q,3,'.5',e,0,1)
    f=6*iso(q,'5.5','4.5','2.390','1.816')
    s=(f-2*q.delta)/11
    inc=6*iso(q,'.5','.5','.221','.168')
    assert s>tau>1 and inc>tau and f/11>tau
    two=[24*z2('-11/6')+12*joint(q,2,'.5',-1,'.234'),
         36*z2('-5/3')+2,
         24*z2('-23/12')+6*(joint(q,2,'5.5','3.5','2.39',0)+joint(q,2,'5.5','3.5','1.095',1))-11*tau,
         24*z2(-1)+6*iso(q,6,4,'2.5','1.752')+10*inc-22*tau]
    three=[36*z3(-1),
           6+24*z3('-5/6')+6*(joint(q,3,'2.5','1.5','.879',0)+joint(q,3,'3.5','2.5','.993',1))-11*tau,
           6+24*z3('-.5')+6*(q.isolated('2.5','1.5','1.013',0)+q.isolated('3.5','2.5','1.095',1))+11*inc-22*tau]
    return s,inc,two,three
@lru_cache(None)
def b60():
    q=cube
    def z3(v):return joint(q,3,'.5',v,0,1)
    def av(c,e,u,v=0):return (joint(q,2,c,e,u)+joint(q,2,c,e,v,1))/2
    s=iso(q,3,2,'1.250','.823')
    assert s>sigma>1
    A=av('2.5','-.25','.636')
    B=av('2.5',0,'.636')
    C=av('2.75',0,'.700')
    D=av('2.25','-.25','.573')
    E=av('1.5','-.5','.382')
    L=av(2,0,'.509')
    G=av('3.5','1.5','1.083','.338')
    two=[48*A+12*joint(q,2,'.5',-1,'.127'),
         24*(C+D)+12*E-3*sigma,
         min(24*G+36*L-9*sigma,18*G+36*L-9*sigma),
         48*B+12*joint(q,2,0,'-1.5')+2]
    three=[54*z3('-25/18')+6*z3('-.5'),
           54*z3('-25/18')+F('1.5')+3*(q.isolated('1.5','.5','.383',0)+q.isolated('2.5','1.5','.650',1))-3*sigma,
           54*z3('-71/54')+6*z3('-7/6'),
           60*z3('-1.1'),60*z3('-26/27')]
    return s,two,three
def fees(i,j):
    # i = 0 odd, 1 v2(b)=1, 2 v2(b)>=2, 3 v2(c)=1, 4 v2(c)>=2
    # j = 0 all units, 1 v3(b)>=1, 2 v3(a)=1, 3 v3(a)>=2, 4 v3(c)=1, 5 v3(c)>=2
    _,_,d2,d3=l36()
    _,b2,b3=b60()
    D=36*(metric(1)+den.phi)+hi(4)-lm(d2[[0,1,1,2,3][i]],2)-lm(d3[max(0,j-3)],3)
    B=60*(metric(1)+cube.phi)-6*lo(2)+hi(4*9**8)-lm(b2[min(i,3)],2)-lm(b3[min(j,4)],3)
    return D,B
@lru_cache(None)
def bootstrap(H,D):
    J=1
    for i in range(4):
        gap=H-(H+D+eg(J))/tau
        if gap<=hi(2):return J
        w=1
        while hi(2*w+1)<gap:w*=2
        if w<=J:return J
        J=w
    return J
@lru_cache(None)
def eb(J):
    from orbit import eight,rootup
    assert J>=1000
    A=J*100
    assert ratio(A)<J and ratio(F(1,A))<J
    t=F(1,A)
    f=(1+t)**8/(1-F(3560,81)*(t+t*t)-t**3)**3/(1-t)
    return 6*hi(1+rootup(t,3))+hi(f)+eight(J)
def bound(D,B):
    # rational contradiction inequalities, no floating threshold is trusted
    H0=B/(sigma-1)
    h=int(H0*10)
    for i in range(800):
        H=F(h+i,10)
        J=bootstrap(H,D)
        if J<1000:continue
        upper=(B+eb(J))/(sigma-1)+hi(1+F(1,J))
        if upper<H:break
    else:raise ArithmeticError()
    # if |c| >= N, then H>=11log N, giving a weaker but still usable bootstrap
    from math import exp
    N=max(1,int(exp(float((H+D+eg(10**9))/(11*tau)))/10**6))
    def test(a):
        L=11*lo(a*10**6)
        return tau*L>H+D+eg(bootstrap(L,D))
    while N>1 and test(N-1):N-=1
    while not test(N):N+=1
    k=1+int(float(H/3/lo(2)))
    while H>=3*k*lo(2):k+=1
    assert H<3*k*lo(2) and 8*(10**6*N)**11<2**(3*k)
    return H,N,k,J,upper
def main():
    s,inc,d2,d3=l36()
    t,b2,b3=b60()
    show('L36 slope,increment,Delta,Phi',s,inc,den.delta,den.phi)
    show('D2',*d2)
    show('D3',*d3)
    show('B60 slope,Delta,Phi',t,cube.delta,cube.phi)
    show('B2',*b2)
    show('B3',*b3)
    data=[]
    print('i j H N(millions) bbits J Hupper')
    for i in range(5):
        for j in range(6):
            D,B=fees(i,j)
            H,N,k,J,upper=bound(D,B)
            data.append((H,N,k))
            print(i,j,float(H),N,k,J,round(float(upper),6))
    print('max',list(map(float,map(max,zip(*data)))))
if __name__=='__main__':main()

