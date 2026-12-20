"""Exact count of distinct nonunit positive pure powers using only integer roots.
No values, cubic forms, or lattices are scanned. Reads the stored ATG caps as inputs.
"""
from pathlib import Path
from math import isqrt
import json
if not __debug__:raise RuntimeError("assertions needed")
D=Path(__file__).resolve().parents[1]/'十二重-十八标记-20261220'
caps={(int(i),int(j)):b for i,row in json.loads((D/'height.json').read_text('utf-8-sig')).items()
      for j,(_,b) in row.items()}
assert len(caps)==35 and max(caps.values())==222
def root(e,k):
    # greatest a with a**e < 2**k
    lo,hi=1,1<<(-(-k//e))
    while hi-lo>1:
        m=(lo+hi)//2
        if m**e<1<<k:lo=m
        else:hi=m
    assert lo**e<1<<k<=hi**e
    return lo
def c2(v):return 0 if not v else (min(21,v) if v%2 else 12)
def c3(v):return min(15,v)
def six(n):return n-n//2-n//3+n//6
def exact(e,uniform):
    if uniform:return root(e,222)-1
    n=-1
    u=1;i=0
    while u<=root(e,222):
        v=u;j=0
        while v<=root(e,222):
            n+=six(root(e,caps[c2(i*e),c3(j*e)])//v)
            j+=1;v*=3
        i+=1;u*=2
    return n
def is_target(e):
    return e in (12,13,15,25) or (e>=17 and all(e%p for p in range(2,isqrt(e)+1)))
def run(uniform):
    E=range(12,222)
    targets=[e for e in E if is_target(e)]
    raw={e:exact(e,uniform) for e in E}
    primitive={}
    for e in reversed(E):
        primitive[e]=raw[e]-sum(primitive[k] for k in range(2*e,222,e))
        assert primitive[e]>=0
    needed={e for e in E if any(e%r==0 for r in targets)}
    assert all(any(e%r==0 for r in (7,8,9,10,11)) for e in E if e not in needed)
    # Independent union by the lcm recurrence.
    from math import lcm
    coef={}
    for r in targets:
        changes={r:1}
        for k,c in coef.items():
            t=lcm(k,r)
            if t<222:changes[t]=changes.get(t,0)-c
        for k,c in changes.items():coef[k]=coef.get(k,0)+c
    n=sum(primitive[e] for e in needed)
    assert n==sum(c*raw[e] for e,c in coef.items())
    print('uniform' if uniform else '35 caps','nonunit raw counts',[(e,raw[e]) for e in targets if raw[e]])
    print('all n>=12 union including unit',sum(primitive.values())+1)
    print('target sum excluding unit',sum(raw[r] for r in targets),'union including unit',n+1)
    print('by first target (nonunit)',[(r,sum(primitive[e] for e in needed if min(j for j in targets if e%j==0)==r)) for r in targets if raw[r]])
    return n+1
if __name__=='__main__':
    a,b=run(True),run(False)
    assert 1<b<a<4043640
    print('PASS positive absolute values only. No statement about lattice counts or speed.')

