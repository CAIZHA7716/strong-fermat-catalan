"""Test the new global row against the two archived row generators.
Decode nonzero, negative, zero-leading and mixed last coefficients exactly.
"""
from pathlib import Path
import sys,json
from math import gcd,prod
from collections import Counter
from itertools import product
from random import Random
from struct import Struct
from cubic18 import transform,F,H,rows11,rows12,invariants,at3
D=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(D/'2311-双覆盖缩界-20261220'))
import verify_rows as old
alt=old.alt
if not __debug__:raise RuntimeError('assertions needed')
def match(archive,current,M):
    # Compare kernels in both directions by index and determinant.
    seq=list(archive)
    assert len(seq)==len(current)
    bases=[]
    for rows in seq:
        assert prod(t[2] for t in rows)==M
        u,v=alt.combine(rows,M)
        assert abs(u[0]*v[1]-u[1]*v[0])==M
        assert all((r*x+s*y)%k==0 and gcd(r,s,k)==1 for r,s,k in rows for x,y in (u,v))
        bases.append((u,v))
    seen=set()
    for a,b,k in current:
        assert k==M and gcd(a,b,k)==1
        indices=[i for i,pair in enumerate(bases) if all((a*x+b*y)%M==0 for x,y in pair)]
        assert len(indices)==1 and indices[0] not in seen
        seen.add(indices[0])
    return len(seq)
def one11(f,z,t):
    n=abs(z);m=n**5
    assert invariants(f)[3]==4*z
    cur=rows11(f,z)
    count=match(old.project(f,n),cur,m//gcd(m,3))
    t['inputs']+=1;t['rows']+=count;t['choices'+str(count)]+=1
    t['neg']+=int(z<0);t['even']+=int(n%2==0);t['at3']+=int(n%3==0)
    t['lead0']+=int(f[0]==0)
    return count
def archive():
    path=D/'2311-双覆盖缩界-20261220'/'s11'
    stats=Counter();r=Struct('<hhiiqB')
    # One record in every block, chosen by an index independent of its data.
    rows=sorted(json.loads(s)[0] for s in (path/'saved.jsonl').read_text('utf-8-sig').splitlines())
    i=0
    for a in range(1,417):
        with (path/f'{a}.bin').open('rb') as f:
            while i<len(rows) and rows[i][0]==a:
                _,lo,hi=rows[i]
                index=lo+(397*i+41)%(hi-lo)
                f.seek(r.size*index)
                b,c,d,e,z,idx=r.unpack(f.read(r.size))
                assert b==a
                one11((b,c,d,e),z,stats)
                i+=1
    assert i==len(rows)==10326
    print('11, one per saved block',dict(sorted(stats.items())))
def planted():
    rng=Random(20261220)
    stats=Counter()
    # Include high 2,3 orders, both signs, the unit and mixed moduli.
    bases=[1,2,3,6,9,27,2**31,3**19,2**7*3**6*5*7,3175000000-1,
           2**63*3**23*37**3,3**70,5**49,7**24]
    for n in bases+list(range(1,501)):
        for d in [n,-n]:
            f=(0,1,0,d)
            assert one11(f,d,stats)>0
            for _ in range(3):
                h=rng.randint(-10**5,10**5)
                f=transform(f,(h,1),(1,0))
                assert one11(f,d,stats)>0
    print('11, shear and zero-leading tests',dict(sorted(stats.items())))
def compare12(f,d,ps,stat):
    assert invariants(f)[3]==4*d
    m=prod(p**k for p,k in ps)
    a=tuple(rows12(f,d,ps,alt.first))
    b=product(*(alt.local(f,p,k) for p,k in ps))
    N=match(b,a,m//gcd(m,3))
    stat['inputs']+=1;stat['rows']+=N
    stat['maxrows']=max(stat['maxrows'],N)
    if N:
        stat['at2']+=any(p==2 for p,k in ps)
        stat['at3']+=any(p==3 for p,k in ps)
        stat['ramified5+']+=any(p>3 and d%p==0 for p,k in ps)
        stat['unramified5+']+=any(p>3 and d%p for p,k in ps)>0
        stat['lead0']+=f[0]==0
    return N
def mixed():
    stats=Counter()
    # Four local configurations per signed d and form. Testing the grid lemma
    # does not require the inputs to satisfy the spectral height bounds.
    for r in [1,2,3,5,6,7,10,11,13,15,17,19,23,29,30,31,35,37,41,42,43,47,53,67,70,79,89,105,211]:
        for f,d in alt.forms(r):
            for ps in [((2,6),),((3,6),(5,7)),((2,7),(3,6),(7,6)),
                        ((2,8),(5,6),(11,6),(211,6))]:
                compare12(f,d,ps,stats)
    for d in [-1,1,-3,3,5,-35,7,-210]:
        for ps in [((2,110),),((3,69),),((5,47),),((2,15),(3,8),(5,6),(7,9))]:
            assert compare12((0,1,0,d),d,ps,stats)>0
    print('mixed, local tests',dict(sorted(stats.items())))
if __name__=='__main__':
    archive()
    planted()
    mixed()
    print('PASS every tested kernel in both directions. No solution search.')
