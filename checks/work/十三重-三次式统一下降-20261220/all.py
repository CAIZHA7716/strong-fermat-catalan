from pathlib import Path
import sys
home=Path(__file__).resolve().parents[1]/'素指数-二元三次式-20261220'
sys.path.insert(0,str(home))
from lattice import *
if not __debug__:raise RuntimeError('enable assertions')
from finish import test,candidates,on_y,value
from power import limits,R,Dmax,L,factors,moduli,base,E14,Es
from functools import lru_cache
from itertools import groupby
from concurrent.futures import ProcessPoolExecutor,as_completed
from bisect import bisect_right
from argparse import ArgumentParser
from hashlib import sha256
import array
step=Struct('<hhiii')
assert step.size==16 and sys.byteorder=='little'
starts=array.array('i')
starts.frombytes(Path(__file__).with_name('starts.bin').read_bytes())
assert len(starts)==Dmax+2 and starts.itemsize==4
source=Path(__file__).with_name('classes.bin').open("rb")
def forms(d):
    source.seek(step.size*starts[d])
    raw=source.read(step.size*(starts[d+1]-starts[d]))
    assert len(raw)==step.size*(starts[d+1]-starts[d])
    for a,b,c,r,z in step.iter_unpack(raw):
        f=(a,b,c,r)
        assert d==abs(z) and disc(f)==4*z and reduced(f,z) and a>0 and 0<=2*b<=a
        yield f,z
    # A rational projective zero. B=1 or B=2 since d is squarefree.
    for z in [d,-d]:
        yield (0,1,0,z),z
        if (z+3)%8==0:yield (0,2,1,(z+3)//8),z

@lru_cache(maxsize=8192)
def roots(f,p):
    # All simple directions V with H(V) a unit. At 3, check F=0 mod 9.
    U,V,W=invs(f)
    a,b,c,r=f
    choices=[]
    if p>=5 and (V*V-4*U*W)%p==0:
        # F mod p = a unit times L^2*T with independent L,T for any possible target.
        if U%p:
            x,y=(3*b*U+a*V)%p,-a*U%p
        elif W%p:
            x,y=-r*W%p,(3*c*W+r*V)%p
        else:return ()
        if not (x or y):return ()
        if x:choices.append((1,y*pow(x,-1,p)%p))
        else:choices.append((0,1))
    else:
        j=9 if p==3 else p
        # y=1 first, then the missing point at infinity.
        choices=[(x,1) for x in range(p) if ((a*x+3*b)*x*x+3*c*x+r)%j==0]
        if a%j==0:choices.append((1,0))
    return tuple((x,y) for x,y in choices if hess(f,x,y)%p and form(f,x,y)%(9 if p==3 else p)==0)
@lru_cache(maxsize=16384)
def directions(f,p,k):
    g=3 if p==3 else 1
    Q=p**k//g
    assert Q>=p
    out=[]
    for x,y in roots(f,p):
        if x==1:e,w,r=(1,0),(0,1),y
        else:
            assert y==1
            e,w,r=(0,1),(1,0),x
        h=lift(f,e,w,r,p,Q,g)
        out.append(h)
    return tuple(out)
def latt(f,z,m,fac):
    data=[]
    for p,k in fac:
        rows=directions(f,p,k)
        if not rows:return
        data.append(rows)
    g=gcd(m,3)
    for sample in product(*data):
        u,v=build(sample)
        assert abs(det(u,v))*g==m
        left=form(f,*u)
        assert left%m==0
        yield u,v,left,g

@lru_cache(maxsize=4096)
def tscale(d):
    b=max(1,crt_ceiling(d)-1)
    return b,isqrt(b)
@lru_cache(maxsize=4096)
def mu9(f):
    return frozenset(form(f,x,y)%9 for x in (-1,0,1) for y in (-1,0,1) if x or y)
def checkone(f,z,N,m,fac,h,stat,ans,logs):
    stat['pairs']+=1
    if m%3 and m%9 not in mu9(f):return
    if m%2 and not ((f[0]|f[3]|(f[1]+f[2])) & 1):return
    stat['local']+=1
    for u,v,left,g in latt(f,z,m,fac):
        stat['lattices']+=1
        M=m//g
        T,t=tscale(abs(z))
        l2=2*crt_ceiling(left*left)+abs(hess(f,*u))//T+1
        B=1<<((h+2)//3)
        r2=2*crt_ceiling(m*m)+B//T+1
        den=T*M*M
        top=isqrt(l2*r2//den)
        if top==0 and abs(left)!=m:
            stat['projection']+=1
            continue
        small=min(top,isqrt(l2*max(64*g*g,2*g*(isqrt(l2)+1)*t)//(t**4*M*M)))
        stat['small']+=small
        stat['cf']+=int(top>small)
        tr=(left,3*pol(f,u,v),3*pol(f,v,u),form(f,*v))
        assert all(j%m==0 for j in tr)
        G=tuple(j//m for j in tr)
        for x,y in set(candidates(G,top,small,z)):
            stat['vectors']+=1
            assert gcd(x,y)==1 and 0<=y<=top
            a0=value(on_y(G,y),x)
            if abs(a0)!=1:continue
            stat['unit']+=1
            w=plus(scale(x,u),v,y)
            assert form(f,*w)==a0*m
            if gcd(*w)!=1:continue
            b=-hess(f,*w)
            if not b or abs(b)>=B or gcd(b,N)!=1:continue
            sq=z*m*m-b**3
            if sq<=0:continue
            a=isqrt(sq)
            if a*a!=sq:continue
            stat['match']+=1
            ans.add((a,b,z*m*m))
            logs.append((f,z,m,w,a,b))
def run_group(d,e,N,s,h,FF,stat,ans,logs):
    ps=sorted(list(factors(d))+list(factors(e)))
    stat['base']+=1
    for n,k in moduli(d,e,N,s,h):
        m=isqrt(n//d)
        assert d*m*m==n
        w=m
        fac=[]
        cost=1
        for p in ps:
            i=0
            while w%p==0:
                i+=1
                w//=p
            j=i*2+int(d%p==0)
            assert j>=13
            fac.append((p,i))
            cost*=p**max(18-j,0)
        assert w==1 and limits[cost.bit_length()][0]==k and n.bit_length()<=limits[cost.bit_length()][1]
        stat['moduli']+=1
        for f,z in FF:checkone(f,z,n,m,fac,k,stat,ans,logs)
def block(task):
    stat=Counter()
    ans=set()
    logs=[]
    for d,bs in groupby(task,key=lambda r:r[0]):
        F=list(forms(d))
        for _,e,N,s,h in bs:run_group(d,e,N,s,h,F,stat,ans,logs)
    return stat,ans,logs
def tasks(maxd):
    pack=[]
    for r in base():
        d=r[0]
        if d>maxd:break
        pack.append(r)
        if len(pack)>=(20 if d<=100 else 400):
            yield pack
            pack=[]
    if pack:yield pack
def main(maxd,jobs):
    test()
    t=time.perf_counter()
    print('maxd',maxd,'workers',jobs,flush=True)
    stat=Counter()
    ans=set()
    logs=[]
    count=0
    def consume(res):
        nonlocal count
        count+=1
        s,a,r=res
        stat.update(s)
        ans.update(a)
        logs.extend(r)
        if count%100==0:print('blocks',count,stat['moduli'],stat['pairs'],stat['cf'],'time',round(time.perf_counter()-t,2),flush=True)
    if jobs==1:
        for task in tasks(maxd):consume(block(task))
    else:
        from concurrent.futures import wait,FIRST_COMPLETED
        with ProcessPoolExecutor(max_workers=jobs) as executor:
            pending=set()
            for task in tasks(maxd):
                pending.add(executor.submit(block,task))
                if len(pending)>=jobs*12:
                    done,pending=wait(pending,return_when=FIRST_COMPLETED)
                    for z in done:consume(z.result())
            for z in as_completed(pending):consume(z.result())
    print('totals',dict(sorted(stat.items())))
    print('solutions',sorted(ans),'witnesses',sorted(logs),flush=True)
    print('elapsed',round(time.perf_counter()-t,2),flush=True)
    if maxd>=Dmax:
        assert stat['base']==792495 and stat['moduli']==2845572
        print('PASS full 13-full descent')
if __name__=='__main__':
    cfg=ArgumentParser()
    cfg.add_argument('--maxd',type=int,default=Dmax)
    cfg.add_argument('--jobs',type=int,default=3)
    opt=cfg.parse_args()
    main(opt.maxd,opt.jobs)

