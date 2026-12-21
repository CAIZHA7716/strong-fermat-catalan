"""Shell sizes only; no use in the actual descent."""
from math import isqrt
from bisect import bisect_right
from time import perf_counter
def primes(Y):
    f=bytearray([1])*(Y+1)
    for i in range(2,isqrt(Y)+1):
        if f[i]:
            f[i*i::i]=bytes(Y//i-i+1)
    return [q for q in range(2,Y+1) if f[q]]
def count(K):
    X=2**K-1
    ps=primes(2**((K+11)//12))
    p12=[p**12 for p in ps]
    table=[(p12,12)]
    for k in range(13,K):
        table.append(([p**k for p in ps[:bisect_right(table[-1][0],X)]],k))
    def sub(j,r,mode):
        n=0
        for t,e in (table[:2] if mode==1 else table):
            if len(t)<=j or t[j]>r:break
            if mode==2 and e%2==0:continue
            n+=bisect_right(t,r,j)-j
            for h in range(j,min(len(t),len(p12)-1)):
                if t[h]*p12[h+1]>r:break
                n+=sub(h+1,r//t[h],mode)
        return n
    return [1+sub(0,X,s) for s in [1,0,2]]
if __name__=='__main__':
    for k in (200,210,220,222):
        t=perf_counter()
        print(k,count(k),'time',round(perf_counter()-t,2),flush=True)
