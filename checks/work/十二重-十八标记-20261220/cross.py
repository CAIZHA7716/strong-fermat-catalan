"""Re-create each shell from the 12-full prime tree and compare actual integers."""
from shells import *
from sizes import primes
from itertools import groupby
from hashlib import sha256
import re
def tree(p,P,idx,cap,w=1):
    yield w
    for j in range(idx,len(P)):
        t=P[j]
        if t>cap:break
        while t<=cap:
            yield from tree(p,P,j+1,cap//t,w*t)
            t*=p[j]
def check():
    t=time.perf_counter()
    r=1
    while r**12<2**222:r*=2
    p=primes(r)[2:]
    assert p[0]==5
    P=[u**12 for u in p]
    rows={}
    for line in Path(__file__).with_name('height.txt').read_text().splitlines():
        if re.match(r'^[0-9]+ ',line):
            u,v,h,k,J,y=line.split()
            rows[int(u),int(v)]=int(h),int(k)
    assert len(rows)==35
    assert sum(1 for _ in range(12,223))==211
    exp=[0]+list(range(12,223))
    blocks={}
    for a in exp:
        for b in exp:
            e=0 if a==0 else 12 if a%2==0 else min(a,21)
            f=0 if b==0 else min(b,15)
            h,k=rows[e,f]
            j=limits(a,b)
            assert j[1]==k and (j[0]-1)*693148<h*1000000<j[0]*693147
            Q=2**a*3**b
            if Q<2**k:blocks[a,b]=Q,(2**k-1)//Q
    t0=0
    digest=sha256()
    groups=0
    for key,g in groupby(seeds(),key=lambda s:s[2:4]):
        groups+=1
        Q,X=blocks.pop(key)
        pool=set()
        for s in g:
            for N in values(s):
                assert N not in pool and N%Q==0 and N<=X*Q
                pool.add(N)
        t0+=len(pool)
        for v in tree(p,P,0,X):
            N=Q*v
            pool.remove(N)
            digest.update(N.to_bytes(28,'big'))
        assert not pool
    assert not blocks and t0==4043640
    print('PASS all integers',t0,'exact (v2,v3) pairs',groups,'sha256',digest.hexdigest())
    print('elapsed',round(time.perf_counter()-t,2))
if __name__=='__main__':check()
