"""Every 13-full modulus allowed by the refined U,V comparisons, grouped by signed square class."""
from math import gcd,isqrt
from functools import lru_cache
from bisect import bisect_right
from collections import Counter
from pathlib import Path
import time,json
if not __debug__:raise RuntimeError('enable assertions')
limits=json.loads(Path(__file__).with_name('weight.json').read_text())
H0=max(j for h,j in limits)
R=2**H0-1
def root(n,t):
    l=0;r=2**((n.bit_length()+t-1)//t)
    while l+1<r:
        m=(l+r)//2
        if m**t<=n:l=m
        else:r=m
    return l
Dmax=root(R,13)
Emax=root(R,14)
L=[0]*(Dmax+1)
for i in range(2,Dmax+1):
    if not L[i]:
        for j in range(i,Dmax+1,i):L[j]=i
# Mark multiples of prime squares last.
for i in range(2,isqrt(Dmax)+1):
    if L[i]==i:
        for j in range(i*i,Dmax+1,i*i):L[j]=-1
Es=[n for n in range(1,Emax+1) if L[n]!=-1]
E14=[e**14 for e in Es]
def factors(z):
    while z>1:
        p=L[z]
        assert p>1
        yield p
        z//=p
def base():
    for d in range(1,Dmax+1):
        if L[d]<0:continue
        d13=d**13;d5=d**5
        top=bisect_right(E14,R//d13)
        for i in range(top):
            e=Es[i]
            if gcd(d,e)!=1:continue
            N=d13*E14[i];s=d5*e**4
            h,k=limits[s.bit_length()]
            if N.bit_length()<=k:yield d,e,N,s,h
def extend(N,s,h,pr,start,ord):
    yield N,h
    for i in range(start,len(pr)):
        p=pr[i]
        a=min(ord[i],2)
        t=N*p*p
        v=s//p**a
        g,k=limits[v.bit_length()]
        if t.bit_length()>k:continue
        ord[i]-=a
        yield from extend(t,v,g,pr,i,ord)
        ord[i]+=a
def moduli(d,e,N,s,h):
    if N.bit_length()>=H0-1:
        yield N,h
        return
    pd=list(factors(d));pe=list(factors(e))
    yield from extend(N,s,h,pd+pe,0,[5]*len(pd)+[4]*len(pe))
def run():
    t=time.perf_counter()
    C=Counter()
    mx=[0,0,0]
    for d,e,N,s,h in base():
        C['base']+=1
        m=0
        for u,g in moduli(d,e,N,s,h):
            C['N']+=1
            C[u.bit_length()//20]+=1
            if e==1:C['no-even']+=1
            m+=1
        mx=list(map(max,mx,[d,e,m]))
    print(H0,Dmax,Emax,len(Es),mx)
    print(dict(C),'sec',round(time.perf_counter()-t,1))
if __name__=='__main__':run()
