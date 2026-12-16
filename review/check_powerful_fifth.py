"""Independent check of the bounded (2,3,5) result. Python >= 3.10.

Uses classical parameter tables instead of the Lean frame descent.
Run from this directory with assertions enabled. No network or third-party
packages. Completeness of the Edwards parametrization is an external
assumption of this alternative check, not of the Lean theorem.
"""
from pathlib import Path
from math import gcd, isqrt
from hashlib import sha256
import json, sys
from edwards25 import forms, value, certify

if not __debug__:
    raise RuntimeError("Disable optimization and rerun.")

LIMIT = 2**288
R = 32
U = 3200
assert U**5 > 2**58 and (2**58)**5 > LIMIT
TABLE = [(m*m, m*m*m) for m in range(1,U+1)]

def cube(n):
    lo,hi=0,1 << ((n.bit_length()+2)//3)
    while hi>lo+1:
        mid=(lo+hi)//2
        if mid**3<=n:lo=mid
        else:hi=mid
    assert lo**3<=n<hi**3
    return n==lo**3

def powerful(n):
    # All prime orders >=2 iff n=r² s³, and then min(r,s)<=3200.
    assert 1<=n<2**58
    for m2,m3 in TABLE:
        if m2>n: break
        if n%m2==0 and cube(n//m2): return True
        if n%m3==0 and isqrt(n//m3)**2==n//m3: return True
    return False

def test():
    # All powerful integers through 10000, a mixed example, and endpoint checks.
    ref={r*r*s**3 for r in range(1,101) for s in range(1,22) if r*r*s**3<=10000}
    assert {m for m in range(1,10001) if powerful(m)} == ref
    for m in (1,2,3,3200,3201,100003):
        assert cube(m**3) and not cube(m**3+1)
    assert powerful(2**3*3**4) and powerful(2**29*3**18)
    assert not powerful(2**57-2)
    assert not powerful(2**30*3203)

def run():
    test()
    fs=forms()
    grid=[(u,v) for v in range(R) for u in range(1-R,R)
          if gcd(u,v)==1 and (v or u>0)]
    rows=[]; pairs=set(); cases=set(); hits=set()
    for i,(f,g,h) in enumerate(fs,1):
        cert=certify(g,h,R,289)
        count=0
        for u,v in grid:
            z=value(h,u,v); b=value(g,u,v)
            if not z or not b or gcd(z,b)!=1 or max(abs(z)**5,abs(b)**3)>LIMIT: continue
            a=abs(value(f,u,v))
            assert a*a+b**3+z**5==0
            if not a:continue
            count+=1
            cases.add((a,b,-z))
            if abs(z)==1:continue
            pairs.add((b,z))
        rows.append({'index':i,'cert':cert,'tested':len(grid),'admissible':count})
    assert {(3,-2,1),(10,-7,-3),(411,-41,10),(654,127,19)}<=cases
    assert {t for t in cases if abs(t[2])==1}=={(3,-2,1)}
    for z in sorted({abs(z) for b,z in pairs}):
        if powerful(z):hits.add(z)
    assert not hits
    files=['edwards12.dat','edwards25.py','check_powerful_fifth.py']
    return dict(method="27 models, exact interval Horner and square-times-cube test",
        inputs={f:sha256(Path(f).read_bytes()).hexdigest() for f in files},
        summary=dict(cutoff_bits=288,grid_radius_exclusive=R,models=len(fs),
            projective_pairs_per_model=len(grid),total_tests=len(fs)*len(grid),
            leaves=sum(j for row in rows for j,_ in row['cert']),
            largest_denominator=max(j for row in rows for _,j in row['cert']),
            distinct_solutions_including_units=len(cases),
            distinct_nonunit_pairs=len(pairs),
            distinct_nonunit_last_bases=len({abs(z) for b,z in pairs}),
            surviving_powerful_bases=sorted(hits)),rows=rows)

if __name__=="__main__":
    report=run()
    print(json.dumps(report['summary'],indent=2))
    if len(sys.argv)==2:
        with open(sys.argv[1],'x',encoding='utf8') as out:
            json.dump(report,out,indent=2)
            out.write('\n')
