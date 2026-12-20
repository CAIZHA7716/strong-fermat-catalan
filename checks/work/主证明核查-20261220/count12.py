"""Third count through the complete 12-full grid stage.
Group by radical away from 6, and count the square part by residue classes.
No enumeration of the actual grids or of individual N. Shares the nonzero
catalogue and the ATG caps. Uses the splitting criterion of checkroots.py.
"""
from pathlib import Path
from functools import lru_cache
from itertools import product
from bisect import bisect_right
from math import isqrt,prod
from collections import Counter
from struct import iter_unpack
from ast import literal_eval
import sys
if not __debug__:raise RuntimeError("keep assertions")
here=Path(__file__).resolve().parents[1]
data=here/'十二重-十八标记-20261220'
stock=here/'十三重-三次式统一下降-20261220'
cap={}
for line in (data/'height.txt').read_text('utf-8-sig').splitlines():
    x=line.split()
    if x and x[0].isdigit():
        a,b,h,k=map(int,x[:4])
        assert (a,b) not in cap
        cap[a,b]=k
assert len(cap)==35 and max(cap.values())==222
if sys.byteorder!='little':raise RuntimeError('little endian required')
starts=memoryview((stock/'starts.bin').read_bytes()).cast('i')
catalog=(stock/'classes.bin').read_bytes()
assert len(catalog)==16*starts[-1]
def cases():
    for i,j in product([0,*range(12,222)],repeat=2):
        z=(min(21,i) if i%2 else 12 if i else 0,min(15,j))
        budget=((1<<cap[z])-1)//(2**i*3**j)
        if not budget:continue
        phase=-1 if j else (i//2)%3
        yield budget,(1<<(i%2))*3**(j%2),i>0,phase,z
orders=sorted(cases(),reverse=True)
assert len(orders)==3321 and orders[0][0]==(1<<222)-1
def radical_sieve():
    limit=isqrt(2**37-1)
    assert limit**12<2**222<=(limit+1)**12
    factors=[[] for _ in range(limit+1)]
    # enumerate squarefree supports by deleting all multiples of p^2
    for p in range(2,limit+1):
        if factors[p]:continue
        for k in range(p,limit+1,p):factors[k].append(p)
        for k in range(p*p,limit+1,p*p):factors[k].append(0)
    for x in range(1,limit+1):
        if x%2 and x%3 and 0 not in factors[x]:
            yield x,tuple(factors[x])
def divisors(ps):
    part=[(1,())]
    for p in ps:part=[(d*p,Q) for d,Q in part]+[(d,Q+(p,)) for d,Q in part]
    return part
# Map units mod 9 up to sign to the exponents of 2 modulo 3.
cls={a:idx for idx in range(3) for a in [2**idx,9-2**idx]}
@lru_cache(16384)
def powers(p):
    a=[1]
    while a[-1]<(1<<111):a.append(a[-1]*p)
    return a
@lru_cache(65536)
def smooth(ps,R):
    if not ps or R<ps[0]:return (1,0,0)
    if len(ps)==1:
        k=bisect_right(powers(ps[0]),R)
        r=cls[ps[0]%9]
        if not r:return k,0,0
        z=[k//3]*3
        for j in range(k%3):z[(j*r)%3]+=1
        return tuple(z)
    p=ps[-1];r=cls[p%9]
    z=[0,0,0];e=0
    while R:
        for i,w in enumerate(smooth(ps[:-1],R)):z[(i+r*e)%3]+=w
        R//=p;e+=1
    return tuple(z)
def forms(d):
    a,b=starts[d:d+2]
    for A,B,C,D,s in iter_unpack('<hhiii',catalog[16*a:16*b]):
        assert abs(s)==d and A>0
        yield A,B,C,D,s
    for s in (d,-d):
        yield 0,1,0,s,s
        if s%8==5:yield 0,2,1,(s+3)//8,s
@lru_cache(65536)
def local(f):
    A,B,C,D,d=f
    U=B*B-A*C;V=A*D-B*C;W=C*C-B*D
    assert V*V-4*U*W==4*d
    # Positive-order flags at 2 (Hessian), unit values at 2, unit
    # residue classes at 3, and admissible projective directions at 3.
    e2=int((U|W)&1)
    odd=bool((A|D|(B+C))&1)
    mask=0;roots3=0
    for x,y in [(0,1),(1,0),(1,1),(1,-1)]:
        r=(A*x+3*B*x*y+3*C*x*y*y+D*y)%9
        if r%3:mask|=1<<cls[r]
        if r==0 and (U*x*x-V*x*y+W*y*y)%3:roots3+=1
    return e2,odd,mask,roots3
@lru_cache(65536)
def unram(f,p):
    # Here p>3 and the discriminant is nonzero modulo p.
    A,B,C,D,d=f
    assert p>3 and d%p
    if pow(-3*d,(p-1)//2,p)!=1:return 1
    if A%p==0 or D%p==0:return 3
    # In F_p[X]/(X^3+u X + v), split iff X^p=X.
    u=-(3*(B*B-A*C))%p;v=(2*B**3-3*A*B*C+A*A*D)%p
    a,b,c=0,1,0
    for bit in bin(p)[3:]:
        h=2*b*c;k=c*c
        a,b,c=(a*a-v*h)%p,(2*a*b-u*h-v*k)%p,(b*b+2*a*c-u*k)%p
        if bit=='1':a,b,c=-c*v%p,(a-c*u)%p,b
    return 3 if (a,b,c)==(0,1,0) else 0
@lru_cache(65536)
def totals(d,extra,two,phase):
    pairs=viable=grids=0
    for f in forms(d):
        pairs+=1
        mult,odd,classes,three=local(f)
        if not two and not odd or phase>=0 and not (classes>>phase&1):continue
        viable+=1
        t=(mult if two else 1)*(three if phase<0 else 1)
        for p in extra:
            if not t:break
            t*=unram(f,p)
        grids+=t
    return pairs,viable,grids
def count():
    rows=Counter()
    A=Counter()
    top=0
    for r,P in radical_sieve():
        counts=r**12
        A['radicals']+=1
        for odd,extra in divisors(P):
            base=counts*odd
            if base>orders[0][0]:continue
            A['radicals with parity']+=1
            for budget,front,two,offset,label in orders:
                if budget<base:break
                d=front*odd
                A['families']+=1
                top=max(top,d)
                x=smooth(P,isqrt(budget//base))
                if offset<0:blocks=[(-1,sum(x))]
                else:blocks=[((offset+i)%3,w) for i,w in enumerate(x) if w]
                for phase,w in blocks:
                    a,b,c=totals(d,extra,two,phase)
                    rows[label,'C']+=w
                    rows[label,'pairs']+=a*w
                    rows[label,'local']+=b*w
                    rows[label,'lattices']+=c*w
    print(dict(A),'max_kernel',top)
    print('v2 v3 C pairs local lattices')
    original=literal_eval(next(l[7:] for l in (data/'shells.txt').read_text().splitlines() if l.startswith('counts ')))
    assert original=={t:rows[t,'C'] for t in cap}
    labels=['C','pairs','local','lattices']
    for t in sorted(cap):print(*t,*(rows[t,k] for k in labels))
    agg={k:sum(rows[t,k] for t in cap) for k in labels}
    print('independent totals',agg)
    for name,key in [('alternative.txt','counts'),('search.txt','totals')]:
        old=literal_eval(next(l.split(' ',1)[1] for l in (data/name).read_text().splitlines() if l.startswith(key+' ')))
        assert agg=={k:old[k if k!='C' or 'C' in old else 'N'] for k in labels}
    print('PASS every height row on absolute counts, and aggregate agreement with both archived lattice counts')
if __name__=='__main__':count()
