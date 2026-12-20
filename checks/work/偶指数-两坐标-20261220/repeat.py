"""Second search by transposed projections. No data from the C# scan. No congruences at 2 or 3.
Uses ordinary Python integer bitsets and repeated multiplication, not the trinomial formula."""
from powers import *
from time import perf_counter
import numpy as np
def image(t,L,p=None):
    if t.D=='E':a=(1,-1) if t.h else (1,0)
    elif t.D=='R':a=(0,1) if t.h else (1,0)
    else:a=(1,0,0)
    s=1 if t.i>=0 else -1
    u=(2,s) if t.D=='R' else ((1,1,1) if s>0 else (-1,1,0))
    for b in [u]*abs(t.i)+[L]*t.k:
        c=[0]*(2*len(a)-1)
        for i,x in enumerate(a):
            for j,y in enumerate(b):c[i+j]=c[i+j]+x*y
        while len(c)>len(a):
            x=c.pop()
            if t.D=='R':c[-2]=c[-2]+3*x
            elif t.D=='E':c[-1]=c[-1]-x;c[-2]=c[-2]-x
            else:c[-3]=c[-3]+2*x
        if p:c=[z%p for z in c]
        a=c
    return a
def arrangement(t):
    if t.D!='C':return [1,0]
    # Last rather than first nonzero leading coefficient.
    c=max(i for i in range(3) if image(t,[int(j==i) for j in range(3)])[2])
    return sorted(set(range(3))-{c},reverse=True)+[c]
def put(order,u,v,x=0):
    r=[0]*len(order)
    for i,z in zip(order,(u,v,x)):r[i]=z
    return r
def projection(t,order,p):
    # u scans a residue field, v=1 with an extra row u=1,v=0.
    assert p<600
    a=np.arange(p,dtype=np.int64)
    u=np.append(a,np.int64(1))
    v=np.ones_like(u);v[-1]=0
    if t.D=='C':
        l=put(order,u[:,None],v[:,None],a[None,:])
        assert np.iinfo(np.int64).max>6*p*p
        m=image(t,l,p)[2]
        b=np.any(m==0,axis=1)
    else:
        a,b=image(t,put(order,u,v),p)
        f=a if t.D=='R' else (a+b)%p
        fact=(3**((t.k-1)*t.h))*(1 if t.D=='R' else 2)
        good={w*fact*pow(j,t.k,p)%p for j in range(p) for w in (-1,1)}
        b=np.array([int(z) in good for z in f])
    return list(map(int,np.flatnonzero(b[:-1]))),bool(b[-1])
def masks(U,p,L,inf):
    width=2*U+1
    full=(1<<width)-1
    times=((1<<(p*((width+p-1)//p)))-1)//((1<<p)-1)
    def row(j):
        if not j:return (2**p-1-(1<<(U%p))) if inf else 0
        return sum(1<<((w*j+U)%p) for w in L)
    for v in range(p):
        x=(times*row(v))&full
        assert x>>p==x&((1<<(width-p))-1)
        assert x%2**p==row(v)
        yield x
def admissible(row,u,v):
    p,L,inf=row
    if v%p==0:return u%p and inf
    return (u*pow(v,-1,p))%p in L
def actual(t,order,u,v,X):
    if t.D!='C':yield tuple(put(order,u,v));return
    c=abs(image(t,put(order,0,0,1))[2])
    assert c
    for d in range(1,c+1):
        if c%d or any(abs(x)>k for x,k in zip(put(order,u*d,v*d),t.box())):continue
        xs=np.arange(-X,X+1,dtype=np.int64)
        good=np.ones(xs.shape,dtype=bool)
        for p in (7,11,13,17,19):
            rr=np.arange(p,dtype=np.int64)
            z=image(t,put(order,(u*d)%p,(v*d)%p,rr),p)[2]
            good &= (z==0)[xs%p]
        for w in xs[good]:
            x=int(w)
            T=tuple(put(order,u*d,v*d,x))
            if gcd(*T)!=1:continue
            if image(t,T)[2]==0:yield T
def run(t):
    start=perf_counter()
    order=arrangement(t)
    U,V,*B=(t.box()[i] for i in order)
    ps=[]
    for p in primes(337 if t.D=='C' else 421):
        if t.D!='C' and (p-1)%t.k:continue
        if t.D=='C' and image(t,put(order,0,0,1))[2]%p==0:continue
        L,inf=projection(t,order,p)
        ps.append((p,L,inf))
    ps.sort(key=lambda r:(len(r[1])+r[2])/(r[0]+1))
    left=(2*U+1)*V
    pts=set()
    if not ps[0][1] and not ps[0][2]:
        print(t.name(),'empty mod',ps[0][0],flush=True)
        return pts
    rows=[]
    for p,L,inf in ps:
        rows.append((p,list(masks(U,p,L,inf))))
        left=left*(len(L)+inf)*(p-1)//(p*p)
        if left<3000:break
    extra=ps[len(rows):]
    count=direct=0
    for v in range(V+1):
        s=rows[0][1][v%rows[0][0]]
        for p,T in rows[1:]:
            if not s:break
            s&=T[v%p]
        while s:
            u=s.bit_length()-1-U
            s^=1<<(u+U)
            if not v and u<=0 or gcd(u,v)!=1:continue
            count+=1
            if not all(admissible(r,u,v) for r in extra):continue
            direct+=1
            for z in actual(t,order,u,v,B[0] if B else 0):
                assert tuple(image(t,z))==t.image(z)
                val=t.reconstruct(z)
                if val:pts.add(val)
    print(t.name(),order,len(rows),len(extra),count,direct,sorted(pts),round(perf_counter()-start,3),flush=True)
    return pts
if __name__=='__main__':
    t0=perf_counter()
    res=set()
    for t in models():res.update(run(t))
    print('FINAL',sorted(res),'time',round(perf_counter()-t0,2),flush=True)
