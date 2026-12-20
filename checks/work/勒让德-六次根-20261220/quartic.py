from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'相邻频率-行列式-20261220'))
from joint import *

# Separate the flag costs. Every evaluation at a specified rational weight uses exact arithmetic.
from math import log
import joint as base
from functools import lru_cache
def cost(t):return hi(2)/2 if t else F(0)
def price(q,k,c,e,w,t):
    v=q.isolated(c,e,w,t) if k==0 else joint(q,k,c,e,w,t)
    return v+F(w)*(metric(t)-cost(t))/q.R
def optimize(q,k,c,e,t):
    c,e=F(c),F(e)
    # Numerical exploration only
    if k:
        fn=lambda x:joint(q,k,float(c),float(e),x,t,False)+x*float(metric(t)-cost(t))/float(q.R)
    else:
        def fn(x):
            if not x:return float(q.delta)*min(0,float(e))
            val=-float(cost(t))*x
            for l,r,n in q.seg:
                l,r=map(float,(l,r))
                cut=lambda y:max(l,min(r,float(y)/x))
                if n==1:
                    a=cut(c);val+=x*log(a*a/l/r)/2+float(c)*(1/a-1/r)
                else:
                    a,b=cut(e),cut(2*c-e)
                    val+=x*log(a*b/l/r)+float(e)*(1/a-1/b)+2*float(c)*(1/b-1/r)
            return val/float(q.R)
    a=0;b=int(c*1000)+1
    while b-a>8:
        u=(2*a+b)//3;v=(2*b+a)//3
        if fn(u/1000)<fn(v/1000):a=u
        else:b=v
    w=max([0,*range(a,b+1)],key=lambda z:fn(z/1000))
    return F(w,1000)
def profile(a,b,c):
    a,b,c=map(F,(a,b,c))
    if a==1 and b==c:return Profile([(1,b,2)])
    if a==1:return Profile([(1,b,2),(b,c,1)])
    if b==c:return Profile([(1,a,1),(a,b,2)])
    return prof(a,b,c)
def check(row,n=8,detail=False):
    q=profile(*row)
    weights=[]
    def g(k,c,e,t=0):
        w=optimize(q,k,c,e,t)
        weights.append(str(w))
        return price(q,k,c,e,w,t)
    def z(p,c,e):return joint(q,p,c,e,0,1)
    c=F(n,2)
    sig=F(4,n)*(g(0,c,c-1)+g(0,c,c-1,1))-2*max(8-n,0)*q.delta/n  # 16 poles lose (8-n)/8 each for n < 8
    a2=[16*z(2,'.5','-7/4')+8*z(2,'.5','-3/2')+2,24*z(2,'.5','-5/3')+2,
        24*z(2,'.5',-1)+2]
    a3=[24*z(3,0,'-.5')]
    for j in sorted(set([n,max(n,8),max(n,9),max(n,10),max(n,11),max(n,14)])):
        c=F(j,2)-2
        pole=F(j+2,8)-3
        loss=2 if j%2 else 1
        t=16*z(2,'.5',min(-1,pole+2-loss))+6+4*(g(0,c,c-loss)+g(0,c+1,c+1-loss,1))-j*sig
        a2.append(t)
        c=F(j-3,2)
        t=16*z(3,0,min(0,F(j-3,8)-1))+3+4*(g(0,c,c-1)+g(0,c,c-1,1))-j*sig
        a3.append(t)
    keys=[min(a2),min(a3)]
    F0=24*(q.phi+hi(2))+hi(216)-sum(lm(k,p) for k,p in zip(keys,[2,3]))
    F1=24*q.phi+16*hi(2)+hi(27)-sum(lm(k,p) for k,p in zip(keys,[2,3]))
    if detail:print('two',list(map(float,a2)),'three',list(map(float,a3)),'weights',weights)
    print(row,n,*[round(float(v),6) for v in [sig,q.phi,*keys,F0,F1,292*(sig-1)-F0,292*(sig-1)-F1]])
    return q,sig,F0,F1
if __name__=='__main__':
    for t in [(1,3,3),(1,'8/3','8/3'),(1,'2.8',4),('1.2',3,4),('1.4','3.4','4.8'),('1.2','3.8','4.98')]:
        check(t,8,t==(1,3,3))
        check(t,7)
