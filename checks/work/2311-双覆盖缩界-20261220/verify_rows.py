"""Second 11 recovery. Source forms from the K-scan, all operations integral."""
from pathlib import Path
import sys
here=Path(__file__).resolve().parent
sys.path.insert(0,str(here.parent/'十二重-十八标记-20261220'))
import alternative as alt
from math import gcd,isqrt,prod
from collections import Counter
from itertools import product
from struct import Struct
from hashlib import sha256
from functools import lru_cache
from concurrent.futures import ProcessPoolExecutor,as_completed
import json,time
if not __debug__:raise RuntimeError("keep assertions")

def split(n,a):
    q=gcd(n,a)
    while True:
        b=gcd(n//q,q)
        if b==1:return q,n//q
        q*=b
def slope(a,b,c,d,n):
    # a is a unit mod n, H(1,0) a unit as well, double+simple over every component.
    u=b*b-a*c;v=a*d-b*c
    if gcd(a*u,n)!=1:return None
    t=-(3*b*u+a*v)*pow(a*u,-1,n)%n
    j=3*(a*t*t+2*b*t+c)
    if gcd(j,n)!=1:return None
    inv=pow(j,-1,n)
    M=n
    for i in range(4):
        y=((a*t+3*b)*t+3*c)*t+d
        k,r=divmod(y,M)
        if r:return None
        t+=M*((-k*inv)%n)
        M*=n
    assert M==n**5 and ((a*t+3*b)*t*t+3*c*t+d)%M==0
    return t
def project(f,n):
    a,b,c,d=f
    e=0
    while n%3==0:e+=1;n//=3
    # Retain the full 3-part as an independent special test.
    opts=alt.local(f,3,5*e) if e else (None,)
    if not opts:return
    r,s=split(n,a)
    t,w=split(r,d)
    out=[]
    if s>1:
        x=slope(a,b,c,d,s)
        if x is None:return
        out.append((1,-x,s**5))
    if w>1:
        x=slope(d,c,b,a,w)
        if x is None:return
        out.append((-x,1,w**5))
    if t>1:
        x=slope(a+3*b+3*c+d,b+2*c+d,c+d,d,t)
        if x is None:return
        out.append((x+1,-x,t**5))
    assert s*t*w==n
    for r in opts:
        yield tuple(out+[r] if r else out)
rows=Struct('<hhiiqB')
bounds=[(int(p[3])*1000000,int(p[4])) for p in (w.split() for w in (here/'limits.txt').read_text().splitlines()[7:37])]
assert len(bounds)==30 and max(bounds)==(3175000000,134)
def check(f,z,index,stat,ans,ev):
    N=abs(z)
    A,B,C,D=f
    U=B*B-A*C;W=C*C-B*D;V=A*D-B*C
    cap,bit=bounds[index]
    assert 0<N<cap and V*V-4*U*W==4*z and 3*U*U<=4*N and 27*A**4<=256*N and 0<=2*B<=A
    if z<0:assert U>0
    stat['forms']+=1
    m=N**5
    g=gcd(3,N)
    M=m//g
    b=1<<bit
    for rseq in project(f,N):
        stat['lattices']+=1
        u,v=alt.combine(rseq,M)
        R=b if z<0 else b+2*alt.cubeupper(N*m*m)
        alt.onelattice(f,z,M,m,g,u,v,b,R,N*M*M,ans,stat,ev)
def work(task):
    path,a,lo,hi=task
    stat=Counter();ans=set();ev=[]
    with (path/(str(a)+'.bin')).open('rb') as f:
        f.seek(lo*rows.size)
        data=f.read((hi-lo)*rows.size)
    assert len(data)==(hi-lo)*rows.size
    for i,j,k,t,z,id in rows.iter_unpack(data):
        assert i==a
        check((i,j,k,t),z,id,stat,ans,ev)
    assert stat['forms']==hi-lo
    return dict(stat),sorted(ans),ev,sha256(data).hexdigest()
def header(path):
    with (path/'counts.txt').open() as source:
        top=next(source).split()
        assert top[::2]==['cap','maxA','jobs']
        bound,length,jobs=map(int,top[1::2])
        next(source)
        leads={}
        total=None
        for line in source:
            row=line.split()
            if len(row)!=39:continue
            v=list(map(int,row[1:-1]))
            if row[0]=='total':
                total=v
                continue
            a=int(row[0])
            assert a not in leads and 1<=a<=length and v[0]==sum(v[7:]) and v[1]==v[2]+v[3]+v[6]
            assert (path/(str(a)+'.bin')).stat().st_size==v[6]*rows.size
            leads[a]=v
    if total:
        assert len(leads)==length and total==[sum(col) for col in zip(*leads.values())]
        if bound==3175000000:
            assert total[7:]==[int(s.split()[-1]) for s in (here/'counts.txt').read_text().splitlines()[1:-1]]
    return bound,length,leads,total
def recover(path,jobs,verify):
    cap,k,leads,total=header(path)
    hist=path/'saved.jsonl'
    keys=set()
    n=3000
    for a,v in leads.items():
        for i in range(0,v[6],n):keys.add((a,i,min(i+n,v[6])))
    stat=Counter();ans=set();log=[];seen={}
    def add(key,c,solutions,ev,h):
        assert key not in seen and key in keys and c['forms']==key[2]-key[1]
        seen[key]=h
        stat['maxX']=max(c.pop('maxX',0),stat['maxX'])
        stat.update(c)
        ans.update(tuple(t) for t in solutions)
        log.extend(ev)
    if hist.exists():
        for line in hist.read_text().splitlines():
            key,*v=json.loads(line)
            add(tuple(key),*v)
    todo=sorted(keys-seen.keys())
    print('leads',len(leads),k,'finished blocks',len(seen),'blocks now',len(todo),'verify',verify,flush=True)
    t0=time.perf_counter()
    if verify:
        assert total is not None and not todo
        for (a,l,u),h in seen.items():
            with (path/(str(a)+'.bin')).open('rb') as f:
                f.seek(l*rows.size)
                assert sha256(f.read((u-l)*rows.size)).hexdigest()==h
    else:
        with hist.open('a',buffering=1) as fd,ProcessPoolExecutor(max_workers=jobs) as pool:
            pending={pool.submit(work,(path,*k)):k for k in todo}
            for i,r in enumerate(as_completed(pending),1):
                key=pending[r];data=r.result()
                fd.write(json.dumps([key,*data],separators=(',',':'))+'\n')
                add(key,*data)
                if i%250==0:print(i,stat['forms'],stat['farey'],round(time.perf_counter()-t0,2),flush=True)
    assert seen.keys()==keys and stat['forms']==sum(v[6] for v in leads.values())
    print('digest',sha256(''.join(str(k)+seen[k] for k in sorted(seen)).encode()).hexdigest())
    print('stats',dict(sorted(stat.items())))
    print('answers a,b,c^11',sorted(ans),log)
    print('elapsed',round(time.perf_counter()-t0,2))
    if verify:
        assert ans=={(3,-2,1)}
        print('PASS',cap,'all lead tables and block intervals checked')
if __name__=='__main__':
    from argparse import ArgumentParser
    P=ArgumentParser()
    P.add_argument('folder')
    P.add_argument('--jobs',type=int,default=2)
    P.add_argument('--verify',action='store_true')
    args=P.parse_args()
    recover(here/args.folder,args.jobs,args.verify)

