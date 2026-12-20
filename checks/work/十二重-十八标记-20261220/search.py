from kernel import *
from concurrent.futures import ProcessPoolExecutor,wait,FIRST_COMPLETED,as_completed
from argparse import ArgumentParser
from math import prod
from itertools import groupby
import inspect
def setup():
    test()
    assert inspect.getsource(prior_check)==inspect.getsource(checkone)
    assert Dmax>=138247 and Nmax>=370727
def run(s,cats,stat,ans,log):
    d,e,a,b,C,R,h=s
    z=d*2**(a%2)*3**(b%2)
    assert L[z]>=0 and gcd(d,e)==1 and gcd(d*e,6)==1
    assert C==2**a*3**b*d**13*e**12
    P=sorted([*factors(d),*factors(e)])
    assert prod(P)==d*e
    assert h==limits(a,b)[0]
    stat['seeds']+=1
    for u in extend(P,isqrt(R)):
        stat['C']+=1
        n=C*u*u
        m=2**(a//2)*3**(b//2)*(d*e)**6*u
        assert z*m*m==n and n.bit_length()<=limits(a,b)[1]
        fac=[]
        if a:fac.append((2,a//2))
        if b:fac.append((3,b//2))
        for p in P:
            k=6
            while u%p==0:
                u//=p
                k+=1
            fac.append((p,k))
        assert u==1 and m==prod(p**k for p,k in fac)
        for f,zz in cats:checkone(f,zz,n,m,fac,h,stat,ans,log)
def task(block):
    stat=Counter()
    ans=set()
    log=[]
    for z,gg in groupby(block,key=lambda s:s[0]*2**(s[2]%2)*3**(s[3]%2)):
        cats=list(forms(z))
        assert len(cats)>=2
        for s in gg:run(s,cats,stat,ans,log)
    return stat,ans,log
def packages(limit):
    pack=[]
    for i,v in enumerate(seeds()):
        if limit and i>=limit:break
        pack.append(v)
        if len(pack)>=(20 if v[0]<60 else 160):
            yield pack
            pack=[]
    if pack:yield pack
def main(limit,workers):
    setup()
    stat=Counter()
    ans=set()
    log=[]
    t=time.perf_counter()
    print('seed limit',limit or 'all','workers',workers,flush=True)
    count=0
    def put(value):
        nonlocal count
        count+=1
        s,a,r=value
        stat.update(s)
        ans.update(a)
        log.extend(r)
        if count%500==0:print(count,stat['seeds'],stat['C'],stat['pairs'],stat['cf'],round(time.perf_counter()-t,2),flush=True)
    if workers==1:
        for pack in packages(limit):put(task(pack))
    else:
        with ProcessPoolExecutor(max_workers=workers) as executor:
            pending=set()
            for pack in packages(limit):
                pending.add(executor.submit(task,pack))
                if len(pending)>=workers*16:
                    done,pending=wait(pending,return_when=FIRST_COMPLETED)
                    for f in done:put(f.result())
            for f in as_completed(pending):put(f.result())
    print('totals',dict(sorted(stat.items())))
    print('answers',sorted(ans),'witnesses',sorted(log))
    print('elapsed',round(time.perf_counter()-t,2),flush=True)
    if not limit:
        assert stat['seeds']==540266 and stat['C']==4043640
        print('PASS full coverage, both signs and all orders >=12')
if __name__=='__main__':
    parser=ArgumentParser()
    parser.add_argument('--jobs',type=int,default=3)
    parser.add_argument('--limit',type=int,default=0)
    args=parser.parse_args()
    main(args.limit,args.jobs)
