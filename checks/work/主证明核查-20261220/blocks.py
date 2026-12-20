"""Read the 11 sweep once. Recompute per-block grid counts from the Hessian
and four 3-adic directions, with no Hensel iteration, CRT or real-root search.
Also check the input archives, order, metadata and the logged hits.
"""
import json
from collections import Counter
from hashlib import sha256
from pathlib import Path
from math import isqrt
import numpy as np
if not __debug__:raise RuntimeError("enable assertions")
D=Path(__file__).resolve().parents[1]/'2311-双覆盖缩界-20261220'
root=D/'s11'
fmt=np.dtype([('A','<i2'),('B','<i2'),('C','<i4'),('T','<i4'),('z','<i8'),('r','u1')])
assert fmt.itemsize==21
limits=[list(map(int,s.split()[:2]+s.split()[3:5])) for s in
        (D/'limits.txt').read_text('utf-8-sig').splitlines()[7:37]]
assert len(limits)==30 and all(tuple(l[:2])==divmod(i,6) for i,l in enumerate(limits))
caps=np.array([q[2]*10**6 for q in limits],dtype='i8')
assert max(caps)==3175000000
tab=np.asarray(list(map(int,(D/'residue.txt').read_text('utf-8-sig').split())),dtype='i8')
assert tab.size==8**4+9**4
def from_rows():
    t=(root/'counts.txt').read_text('utf-8-sig').splitlines()
    assert t[0].split()[:4]==['cap','3175000000','maxA','416']
    leading={}
    for s in t[2:-1]:
        a,*v=map(int,s.split()[:-1])
        assert 1<=a<=416 and a not in leading and len(v)==37 and min(v)>=0
        assert v[0]==sum(v[7:])>=v[1]==v[2]+v[3]+v[6] and v[4]+v[5]==v[6]
        leading[a]=v
    assert set(leading)==set(range(1,417))
    assert t[-1].split()[0]=='total'
    total=list(map(int,t[-1].split()[1:-1]))
    assert total==list(map(sum,zip(*leading.values())))
    tc=[list(map(int,x.split())) for x in (D/'counts.txt').read_text('utf-8-sig').splitlines()[1:-1]]
    assert [r[-1] for r in tc]==total[7:]
    assert [r[:3] for r in tc]==[r[:3] for r in limits]
    print('lead counts',len(leading),'admitted, reduced, failed, tapered, large, other, saved',*total[:7])
    return leading
def logs():
    old={}
    for s in (root/'saved.jsonl').read_text('utf-8-sig').splitlines():
        key,c,sol,ev,h=json.loads(s)
        k=tuple(key)
        assert k not in old and len(k)==3 and len(h)==64
        assert c['forms']==k[2]-k[1] and c.get('matches',0)==len(ev)
        assert all(type(v) is int and v>=0 for v in c.values())
        assert 0<=c.get('farey',0)<=c.get('nonzero',0)<=c.get('lattices',0)
        out=set()
        for f,z,vec,aa,bb in ev:
            a,b,w,d=f;x,y=vec
            assert a==k[0] and aa>0 and bb
            assert abs(a*x**3+3*b*x*x*y+3*w*x*y*y+d*y**3)==abs(z)**5
            assert bb==(a*x+b*y)*(w*x+d*y)-(b*x+w*y)**2
            assert aa**2+bb**3==z**11
            out.add((aa,bb,z**11))
        assert set(map(tuple,sol))==out
        old[k]=c,ev,h
    return old
def ordered(cols,prior):
    # The exact order used by Lead, FromK and Classes.
    if prior is not None:assert prior<tuple(col[0] for col in cols)
    eq=np.ones(len(cols[0])-1,dtype='?')
    for col in cols:
        assert not np.any(eq & (col[:-1]>col[1:]))
        eq &= (col[1:]==col[:-1])
    assert not np.any(eq)
    return tuple(col[-1] for col in cols)
def inspect(a,buf,prior,stats):
    fields=np.frombuffer(buf,fmt)
    A,B,C,T,z,r=[fields[n].astype('i8') for n in fmt.names]
    assert (A==a).all() and (0<=B).all() and (2*B<=a).all()
    assert (np.abs(C)<=110000).all() and (np.abs(T)<=100000000).all()
    assert (r<30).all() and (z>-3175000000).all() and (z<3175000000).all()
    N=np.abs(z)
    assert (N>0).all() and (N<caps[r]).all()
    U=B*B-a*C;V=a*T-B*C;W=C*C-B*T
    assert (np.abs(U)<=65065).all() and (np.abs(V)<85000000).all() and ((V&1)==0).all()
    assert ((V//2)**2-U*W==z).all()
    low=np.maximum((27*a**4+255)//256,(3*U**2+3)//4)
    assert (N>=low).all()
    K=B*U+a*(V//2)
    assert (np.abs(K)<32000000).all()
    assert (K*K==U**3+a*a*z).all()
    assert ((z>0)|(U>0)).all()
    # Both separate necessary residue tables, checked by validate.py.
    i=tab[a%8+8*(B%8)+64*(C%8)+512*(T%8)]
    j=tab[4096+a%9+9*(B%9)+81*(C%9)+729*(T%9)]
    assert ((i>=0)&(j>=0)&(r==6*i+j)).all()
    start=U**3+a*a*np.where(z>0,low,1-caps[r])
    prior=ordered([-B,-C,r,(z<0),((start>0)&(K>0)),T%72,T],prior)
    # For every p|N except 3, there is a single projective row iff
    # the Hessian is nonzero modulo p. At 3 use all four directions.
    # 3|N with an admitted residue guarantees (U,W) not both zero mod 3.
    ok=(np.gcd(np.gcd(U,W),N)==1)
    sel=N%3==0
    stats['div3']+=int(sel.sum())
    cnt=ok.astype('i8')
    if sel.any():
        b,c,t=B[sel],C[sel],T[sel]
        u,v,w=U[sel],V[sel],W[sel]
        assert ((u%3!=0)|(w%3!=0)).all()
        count=np.zeros(len(u),dtype='i8')
        for x,y in [(0,1),(1,0),(1,1),(1,-1)]:
            f=a*x+3*b*x*x*y+3*c*x*y*y+t*y
            h=u*x*x-v*x*y+w*y*y
            count+=((f%9==0)&(h%3!=0))
        # A second prediction without checking even the four slopes.
        # Use the x-axis if B is a unit at 3, the y-axis otherwise.
        axis=np.where(b%3!=0,a,t)
        direct=np.where(z[sel]%9!=6,1,np.where(axis%9==0,3,0))
        assert (direct==count).all()
        stats['exceptional3']+=int((z[sel]%9==6).sum())
        cnt[sel]*=count
        stats['none3']+=int((count==0).sum())
        stats['miss_both']+=int(((count==0)&~ok[sel]).sum())
    stats['none_elsewhere']+=len(ok)-int(ok.sum())
    bins=np.bincount(cnt,minlength=5)
    assert len(bins)==5
    for i,v in enumerate(bins):stats['rows'+str(i)]+=int(v)
    return cnt,prior
def audit():
    leading=from_rows()
    old=logs();seen={};stats=Counter();totals=Counter()
    for a in range(1,417):
        n=leading[a][6];prior=None
        with (root/f'{a}.bin').open('rb') as f:
            for i in range(0,n,30000):
                hi=min(n,i+30000)
                buf=f.read(fmt.itemsize*(hi-i))
                assert len(buf)==fmt.itemsize*(hi-i)
                count,prior=inspect(a,buf,prior,stats)
                for lo in range(i,hi,3000):
                    u=min(lo+3000,hi)
                    key=(a,lo,u)
                    val,ev,h=old.pop(key)
                    data=buf[(lo-i)*21:(u-i)*21]
                    assert sha256(data).hexdigest()==h
                    assert int(count[lo-i:u-i].sum())==val.get('lattices',0),(key,val,count[lo-i:u-i].sum())
                    for ff,z,*_ in ev:
                        assert any(tuple(r.tolist()[:5])==tuple(ff+[z]) for r in np.frombuffer(data,fmt))
                    seen[key]=h
                    for j,x in val.items():
                        if j=='maxX':totals[j]=max(totals[j],x)
                        else:totals[j]+=x
            assert not f.read(1)
    assert not old and len(seen)==10326
    digest=sha256(''.join(str(k)+seen[k] for k in sorted(seen)).encode()).hexdigest()
    log=(D/'verified.txt').read_text('utf-8-sig')
    assert 'digest '+digest in log
    assert 'stats '+str(dict(sorted(totals.items()))) in log
    print('stored per-block logs',dict(sorted(totals.items())))
    print('independent row multiplicities',dict(sorted(stats.items())))
    assert sum(stats['rows'+str(i)] for i in range(5))==totals['forms']
    assert sum(i*stats['rows'+str(i)] for i in range(5))==totals['lattices']
    print('3-adic count: coefficient rule and four directions agree on all multiples of 3')
    print('archive SHA-256',digest)
    print('PASS',len(seen),'blocks: order, caps, algebra, residue IDs, file hashes, predicted lattice counts and logged hits')
    print('No fresh enumeration of discarded forms, lifted rows, bases or Farey paths.')
if __name__=='__main__':audit()
