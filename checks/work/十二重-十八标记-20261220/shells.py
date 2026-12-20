"""Enumerate all |N| by exact 2- and 3-orders, squarefree odd/even supports outside 6."""
from pathlib import Path
from math import isqrt,gcd
from bisect import bisect_right
from collections import Counter
import json,sys,time
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'十三重-三次式统一下降-20261220'))
from power import root,L,Dmax,factors
from height import two_class,three_class
if not __debug__:raise RuntimeError("assertions required")
table=json.loads(Path(__file__).with_name('height.json').read_text())
assert set(map(int,table))=={0,12,13,15,17,19,21}
assert all(set(map(int,r))=={0,12,13,14,15} for r in table.values())
def limits(a,b):
    return table[str(two_class(a))][str(three_class(b))]
kmax=max(k for r in table.values() for _,k in r.values())
assert kmax==222
M=2**kmax-1
Nmax=root(M,12)
assert Nmax<=Dmax
D=[n for n in range(1,Nmax+1,2) if n%3 and L[n]>=0]
D13=[n**13 for n in D[:bisect_right(D,root(M,13))]]
E12=[n**12 for n in D]
def ranges():
    exps=[0,*range(12,kmax)]
    for a in exps:
        for b in exps:
            Q=2**a*3**b
            if Q>M:break
            h,k=limits(a,b)
            R=(2**k-1)//Q
            if R:yield a,b,Q,R,h
def seeds():
    for a,b,Q,R,h in ranges():
        for i in range(bisect_right(D13,R)):
            d=D[i]
            j=bisect_right(E12,R//D13[i])
            for u in range(j):
                e=D[u]
                if gcd(d,e)!=1:continue
                C=D13[i]*E12[u]
                assert C<=R
                yield d,e,a,b,Q*C,R//C,h
def extend(ps,r,i=0):
    yield 1
    for u in range(i,len(ps)):
        p=ps[u]
        if p>r:break
        for x in extend(ps,r//p,u):
            yield x*p
def values(seed):
    d,e,a,b,N,S,h=seed
    ps=sorted([*factors(d),*factors(e)])
    for w in extend(ps,isqrt(S)):yield N*w*w
def check():
    t=time.perf_counter()
    n0=n=dmax=emax=0
    stat=Counter()
    for s in seeds():
        d,e,a,b,_,_,_=s
        dmax=max(dmax,d*2**(a%2)*3**(b%2))
        emax=max(emax,e)
        n0+=1
        k=sum(1 for _ in values(s))
        n+=k
        stat[two_class(a),three_class(b)]+=k
    print('K Dmax Emax',kmax,dmax,emax)
    print('seeds',n0,'moduli',n)
    print('counts',dict(sorted(stat.items())))
    print('time',round(time.perf_counter()-t,2))
if __name__=='__main__':check()
