"""Reproducible bounded tenth-power search via Edwards's 27 families.

Reference for the parametrization and coefficients: Freitas and Stoll,
arXiv:2506.10667, Theorem 2.1 and Table 3. Use Python 3.10+ without -O.
For x^2+y^3=c^10 the signed third coordinate z of x^2+y^3+z^5=0
equals -c^2. Do not require that the middle term be positive.
"""
from pathlib import Path
from math import gcd, isqrt
import argparse, json
from hashlib import sha256
from edwards25 import forms, value, certify

if not __debug__:
    raise RuntimeError("Enable assertions")
MODULI = (64, 9, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47,
          53, 59, 61, 67, 71, 73, 79, 83, 89, 97)

def slots(h, v, p):
    """A bit at u iff -h(u,v) may be a square at p and u,v are primitive."""
    sq = {a*a%p for a in range(p)}
    return [gcd(u, v, p)==1 and -value(h,u,v)%p in sq for u in range(p)]

def periodic(h,p,R):
    n=2*R-1
    repeats=((1<<(((n+p-1)//p)*p))-1)//((1<<p)-1)
    rows=[]
    for v in range(p):
        allowed=slots(h,v,p)
        block=sum(1<<i for i in range(p) if allowed[(i+1-R)%p])
        mask=(block*repeats)&((1<<n)-1)
        rows.append(mask)
        # Full period including the wraparound and edges of the final copy.
        for i in (0,1,p-1,p,p+1,n-2,n-1):
            if 0<=i<n:
                assert bool(mask>>i&1)==allowed[(i+1-R)%p]
    return rows

def survivors(h,R,mods):
    masks=[(p,periodic(h,p,R)) for p in mods]
    for v in range(R):
        row=(1<<(2*R-1))-1
        for p,m in masks:
            row &= m[v%p]
            if not row:
                break
        while row:
            bit=row&(-row)
            u=bit.bit_length()-R
            row ^= bit
            if (v!=0 or u>0) and gcd(u,v)==1:
                yield u,v

def process(i,form,R,bits,test):
    f,g,h=form
    cert=[] if test else certify(g,h,R,bits)
    pairs=list(survivors(h,R,MODULI))
    if test:
        sq=[(q,{x*x%q for x in range(q)}) for q in MODULI]
        allpairs=[(u,v) for v in range(R) for u in range(1-R,R)
                  if (v!=0 or u>0) and gcd(u,v)==1 and
                  all((-value(h,u,v))%q in s for q,s in sq)]
        assert set(allpairs)==set(pairs)
    matches=0
    hits=[]
    for u,v in pairs:
        z=-value(h,u,v)
        if z<=0 or isqrt(z)**2!=z:
            continue
        matches+=1
        a=abs(value(f,u,v))
        y=value(g,u,v)
        c=isqrt(z)
        assert a*a+y**3==c**10
        if a>0 and y!=0 and gcd(a,y)==1 and max(abs(y)**3,c**10)<1<<bits:
            hits.append((a,y,c,u,v))
    return dict(i=i,cert=cert,survived=len(pairs),squares=matches,hits=hits)

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument("--test",action="store_true")
    ap.add_argument("--bits",type=int,default=768)
    ap.add_argument("--bound",type=int,default=8192)
    ap.add_argument("--out",default="sixty-edwards.json")
    args=ap.parse_args()
    R=18 if args.test else args.bound
    assert R>1 and args.bits>0
    rows=[]
    for i,form in enumerate(forms(),1):
        rows.append(process(i,form,R,args.bits,args.test))
    triples=sorted({x[:3] for r in rows for x in r["hits"]})
    stats=dict(bound=R,bits=args.bits,families=len(rows),grid=len(rows)*R*(2*R-1),
               intervals=sum(n for r in rows for n,d in r["cert"]),
               survivors=sum(r["survived"] for r in rows),
               squares=sum(r["squares"] for r in rows),triples=triples)
    print(stats)
    assert triples==[(3,-2,1)]
    if not args.test:
        sources={name:sha256(Path(name).read_bytes()).hexdigest()
            for name in (Path(__file__).name, "edwards25.py","edwards12.dat")}
        report=dict(parameters=stats,sha256=sources,rows=rows)
        payload=json.dumps(report,indent=1)+"\n"
        dest=Path(args.out)
        if dest.exists():
            assert json.loads(dest.read_text())==json.loads(payload)
        else:
            with dest.open("x",encoding="utf8") as f:
                f.write(payload)

if __name__=="__main__":
    main()
