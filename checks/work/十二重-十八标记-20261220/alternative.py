"""Second recovery of 12-full values. Share the list of reduced forms and large-prime polynomial arithmetic.
Project onto x=1; lift digits; combine one row by CRT; weighted lattice basis; integer root comparisons."""
from pathlib import Path
from math import gcd,isqrt,prod
from collections import Counter
from functools import lru_cache
from itertools import product
from struct import Struct
import sys,time,json,re
from farey import large,poly,discriminant
from roots import affine
from sizes import primes
if not __debug__:raise RuntimeError('enable assertions')
here=Path(__file__).resolve().parent
old=here.parent/'十三重-三次式统一下降-20261220'
record=Struct('<hhiii')
offmemory=(old/'starts.bin').read_bytes()
rows=memoryview(offmemory).cast('i')
assert sys.byteorder=='little' and rows.itemsize==4
blob=(old/'classes.bin').open("rb")
def Hess(f,x,y):
    a,b,c,d=f
    return (b*x+c*y)**2-(a*x+b*y)*(c*x+d*y)
def F(f,x,y):
    a,b,c,d=f
    return x*x*(a*x+3*b*y)+y*y*(3*c*x+d*y)
def covar(f,x,y):
    a,b,c,d=f
    r=a*x+b*y;s=b*x+c*y;t=c*x+d*y
    return (x*r+y*s)*((a*d-b*c)*x-2*(c*c-b*d)*y)+(x*s+y*t)*(2*(b*b-a*c)*x-(a*d-b*c)*y)
@lru_cache(4096)
def forms(d):
    assert 0<d<len(rows)-1
    blob.seek(rows[d]*16)
    result=[]
    for a,b,c,t,z in record.iter_unpack(blob.read(16*(rows[d+1]-rows[d]))):
        assert a>0 and abs(z)==d and discriminant((a,3*b,3*c,t))==-108*z
        result.append(((a,b,c,t),z))
    assert len(result)==rows[d+1]-rows[d]
    for z in (-d,d):
        result.append(((0,1,0,z),z))
        if z%8==5:result.append(((0,2,1,(z+3)//8),z))
    return tuple(result)

@lru_cache(65536)
def first(f,p):
    a,b,c,d=f
    g=3 if p==3 else 1
    N=g*p
    if p<200:
        # x=1 all y, then x=0. At 3 all lifts of each point agree mod 9.
        ts=[w for w in range(p) if (((d*w+3*c)*w+3*b)*w+a)%N==0]
    else:
        v=a*d-b*c;u=b*b-a*c;w=c*c-b*d
        if (v*v-4*u*w)%p:ts=affine(f[::-1],p)
        elif d%p:
            # Nonzero leading coefficient. The double root is v/(2w),
            # hence the simple root follows from Vieta; if w=0 it is a cube.
            ts=[(-3*c*pow(d,-1,p)-v*pow(w,-1,p))%p] if w%p else []
        elif c%p:ts=[]   # infinity simple, finite quadratic double
        elif b%p:ts=[(-a*pow(3*b,-1,p))%p]
        else:ts=[]
    points=[(1,t) for t in ts]
    if d%N==0:points.append((0,1))
    answer=[]
    for x,y in points:
        assert F(f,x,y)%N==0
        if Hess(f,x,y)%p:answer.append((x,y))
    return tuple(answer)
@lru_cache(131072)
def local(f,p,e):
    g=3 if p==3 else 1
    mod=p**e//g
    assert mod>=p
    out=[]
    for x,y in first(f,p):
        # Fix one unit coordinate for the whole p-adic lift.
        a,b,c,d=f if x==1 else f[::-1]
        t=y if x==1 else x
        inv=pow((3//g)*(d*t*t+2*c*t+b),-1,p)
        M=p
        while M<mod:
            h=((d*t+3*c)*t+3*b)*t+a
            t+=M*((-(h//(g*M))*inv)%p)
            M*=p
        x,y=(1,t) if x==1 else (t,1)
        assert M==mod and F(f,x,y)%(g*mod)==0
        out.append((y,-x,mod))
    return tuple(out)
@lru_cache(65536)
def divisors(mods):
    M=prod(mods)
    return tuple((M//p)*pow(M//p,-1,p) for p in mods)
def combine(rseq,M):
    if not rseq:return (1,0),(0,1)
    if len(rseq)==1:r,s,m=rseq[0]
    else:
        r=s=0
        for (a,b,m),w in zip(rseq,divisors(tuple(r[2] for r in rseq))):
            r+=a*w;s+=b*w
        r%=M;s%=M
    y=gcd(r,M)
    t=M//y
    x=-s*pow(r//y,-1,t)%t
    # (x,y), (t,0) span the kernel. Reduce using x^2+2y^2 with integral shears.
    z=0
    while True:
        q=x*x+2*y*y
        if t*t+2*z*z<q:
            x,y,t,z=t,z,x,y
            q=x*x+2*y*y
        dot=x*t+2*y*z
        if 2*abs(dot)<=q:break
        k=(2*dot+q)//(2*q)
        t-=k*x;z-=k*y
    assert abs(x*z-y*t)==M and (r*x+s*y)%M==0 and (r*t+s*z)%M==0
    return (x,y),(t,z)
def cubeupper(n):
    if not n:return 0
    # A fast estimate verified in integers, with a dyadic fallback.
    u=int(n**(1/3))+1
    if u**3>=n:return u
    h=1<<((n.bit_length()+2)//3)
    while True:
        v=(h*2+n//(h*h))//3
        if v>=h:return h+int(h**3<n)
        h=v
def Q(f,z,x,y,value):
    h=Hess(f,x,y)
    if z<0:
        assert h>0
        return h
    return abs(h)+2*cubeupper(z*value*value)
def trial(f,z,m,u,v,x,y,B,ans,stat,ev):
    h=u[0]*x+v[0]*y;k=u[1]*x+v[1]*y
    if gcd(h,k)>1:return
    b=-Hess(f,h,k)
    if not b or abs(b)>=B or gcd(b,z*m)!=1:return
    n=z*m*m
    a2=covar(f,h,k)
    assert a2%2==0
    a=abs(a2)//2
    assert F(f,h,k)**2==m*m and a*a+b**3==n
    if a:
        ans.add((a,b,n))
        stat['matches']+=1
        ev.append((f,z,(h,k),a,b))
def onelattice(f,z,M,m,g,u,v,B,R,L,ans,stat,ev):
    p=F(f,*u)
    assert p%m==0
    if abs(p)==m:trial(f,z,m,u,v,1,0,B,ans,stat,ev)
    A=Q(f,z,*u,p)
    assert A>0
    if A*R<L:return
    Y=isqrt(A*R//L)
    if not Y:return
    stat['nonzero']+=1
    # Q(z) <= 64g^2 or Q(z) <= 2g sqrt(Q(u)) => small rectangle
    Z=min(R,max(64*g*g,2*g*(1+isqrt(A))))
    T=isqrt(A*Z//L)
    a,b,c,d=f
    x,y=u;t,w=v
    r=F(f,t,w)
    s=F(f,x+t,y+w)-p-r
    h=F(f,x-t,y-w)-p+r
    j=(p,(s-h)//2,(s+h)//2,r)
    assert all(w0%m==0 for w0 in j)
    J=tuple(i//m for i in j)
    assert discriminant(J)*g**6==-108*z*m*m
    if T:
        X=isqrt(Q(f,z,t,w,r)*Z//L)
        stat['small']+=T
        stat['maxX']=max(X,stat['maxX'])
        for y in range(1,T+1):
            for x in range(-X,X+1):
                if abs(poly(J,x,y))==1:trial(f,z,m,u,v,x,y,B,ans,stat,ev)
    if Z<R:
        stat['farey']+=1
        for x,y in set(large(J,Y)):
            if y<=T and abs(x)<=X:continue
            assert gcd(x,y)==1 and y<=Y
            stat['fractions']+=1
            if abs(poly(J,x,y))==1:trial(f,z,m,u,v,x,y,B,ans,stat,ev)
@lru_cache(32768)
def smallcheck(f):
    odd=any(F(f,x,y)%2 for x,y in [(1,0),(0,1),(1,1)])
    R={F(f,x,y)%9 for x in range(3) for y in range(3)}
    return odd,R
def recover(d,ps,h,stat,ans,ev):
    m=prod(p**k for p,k in ps)
    g=gcd(m,3)
    M=m//g
    B=1<<((h+2)//3)
    R=B+2*cubeupper(d*m*m)
    L=M*M*d
    stat['N']+=1
    for f,z in forms(d):
        stat['pairs']+=1
        odd,res=smallcheck(f)
        if m%2 and not odd or m%3 and m%9 not in res:continue
        stat['local']+=1
        choices=[]
        for p,k in ps:
            V=local(f,p,k)
            if not V:break
            choices.append(V)
        else:
            for rseq in product(*choices):
                stat['lattices']+=1
                u,v=combine(rseq,M)
                onelattice(f,z,M,m,g,u,v,B,B if z<0 else R,L,ans,stat,ev)

def tree(p,P,j,room,d,fac,h):
    yield d,fac,h
    for i in range(j,len(p)):
        q=p[i];X=P[i]
        if X>room:break
        k=12
        while X<=room:
            yield from tree(p,P,i+1,room//X,d*(q if k%2 else 1),fac+((q,k//2),),h)
            k+=1
            X*=q
def stream():
    p=primes(1<<19)[2:]
    P=[v**12 for v in p]
    table={}
    for line in (here/'height.txt').read_text().splitlines():
        if re.match(r'^[0-9]+ ',line):
            a,b,h,k,*_=map(int,line.split()[:4])
            bits=(10**6*h+693147-1)//693147
            assert (bits-1)*693148<10**6*h<bits*693147
            table[a,b]=(bits,k)
    assert len(table)==35
    powers=[0,*range(12,223)]
    for a,b in product(powers,repeat=2):
        h,k=table[(0 if not a else min(a,21) if a%2 else 12),min(b,15)]
        q=2**a*3**b
        if q>=1<<k:continue
        d=2**(a%2)*3**(b%2)
        f=tuple((v,u//2) for v,u in ((2,a),(3,b)) if u)
        yield from tree(p,P,0,((1<<k)-1)//q,d,f,h)
def block(ix):
    stat=Counter()
    ev=[]
    ans=set()
    for d,fac,h in ix:recover(d,fac,h,stat,ans,ev)
    return stat,ans,ev
def main(n,jobs):
    from itertools import islice
    from concurrent.futures import ProcessPoolExecutor,wait,FIRST_COMPLETED
    from hashlib import sha256
    t=time.perf_counter()
    work=islice(stream(),n or None)
    data=Counter()
    out=set()
    logs=[]
    digest=sha256()
    def update(r):
        part,sol,ev=r
        data['maxX']=max(data['maxX'],part.pop('maxX',0))
        data.update(part);out.update(sol);logs.extend(ev)
        if (data['N']//512)%250==0:print('progress',data['N'],data['pairs'],data['lattices'],data['farey'],round(time.perf_counter()-t,2),flush=True)
    def chunks():
        while True:
            ix=list(islice(work,512))
            if not ix:return
            for d,fac,h in ix:
                digest.update((d*prod(p**(2*v) for p,v in fac)).to_bytes(28,'big'))
            yield ix
    if jobs>1:
        with ProcessPoolExecutor(max_workers=jobs) as pool:
            pending=set()
            for batch in chunks():
                pending.add(pool.submit(block,batch))
                if len(pending)>=jobs*9:
                    done,pending=wait(pending,return_when=FIRST_COMPLETED)
                    for v in done:update(v.result())
            for v in pending:update(v.result())
    else:
        for batch in chunks():update(block(batch))
    print('counts',dict(sorted(data.items())))
    print('answers',sorted(out),sorted(logs))
    print('sha256',digest.hexdigest(),'seconds',round(time.perf_counter()-t,2))
    if n==0:
        assert digest.hexdigest() in (here/'cross.txt').read_text()
        assert tuple(data[k] for k in ['N','pairs','local','lattices'])==(4043640,25670829,18350492,37794395)
        print('PASS independent prime generation, agreement through lattice counts')
if __name__=='__main__':
    from argparse import ArgumentParser
    parser=ArgumentParser()
    parser.add_argument('--limit',type=int,default=0)
    parser.add_argument('--jobs',type=int,default=1)
    arg=parser.parse_args()
    main(arg.limit,arg.jobs)
