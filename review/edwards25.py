"""A height cutoff + Edwards parametrization, for x^2+y^3=z^25.
Data: Freitas and Stoll, arXiv:2506.10667, Table 3 and Theorem 2.1;
the 27 rows store alpha_i, not the binomial-weighted coefficients.
Use Python 3.10+, assertions enabled.
"""
from math import comb, gcd
from fractions import Fraction
from pathlib import Path
from argparse import ArgumentParser
import json
from hashlib import sha256
if not __debug__:raise RuntimeError('enable assertions')
def divexact(x,d):
    t,r=divmod(x,d)
    assert r==0
    return t
def mul(*args):
    out=[1]
    for row in args:
        dst=[0]*(len(row)+len(out)-1)
        for i,a in enumerate(row):
            for j,b in enumerate(out):dst[i+j]+=a*b
        out=dst
    return out
def du(row):
    return [(i+1)*x for i,x in enumerate(row[1:])]
def dv(row):
    return [(len(row)-1-i)*x for i,x in enumerate(row[:-1])]
def forms():
    res=[]
    for line in Path('edwards12.dat').read_text().splitlines():
        vals=[Fraction(x)*comb(12,i) for i,x in enumerate(line.split())]
        assert len(vals)==13 and all(x.denominator==1 for x in vals)
        h=[int(x) for x in vals]
        t=du(dv(h))
        g=[divexact(x-y,132**2) for x,y in zip(mul(du(du(h)),dv(dv(h))),mul(t,t))]
        f=[divexact(x-y,240) for x,y in zip(mul(du(h),dv(g)),mul(dv(h),du(g)))]
        assert (len(f),len(g))==(31,21)
        assert all(x+y+z==0 for x,y,z in zip(mul(f,f),mul(g,g,g),mul(h,h,h,h,h)))
        res.append((f,g,h))
    assert len(res)==27 and len({tuple(x[-1]) for x in res})==27
    return res
def lower(row,left,right,den):
    """Interval Horner on [left/den,right/den], returns (distance from 0)*den^degree."""
    low=high=row[-1]
    d=1
    for a in row[-2::-1]:
        d*=den
        vs=(low*left,low*right,high*left,high*right)
        low,high=min(vs)+d*a,max(vs)+d*a
    return max(0,low,-high)
def certify(g,h,R,bits=232):
    """If r=max(|u|,|v|) >= R, then max(|g(u,v)|^3, |h(u,v)|^5) >= 2^bits."""
    stats=[]
    for G,H in [(g,h),(g[::-1],h[::-1])]:
        stack=[(-1,0,1),(0,1,1)]
        ok=deep=0
        while stack:
            l,r,d=stack.pop()
            deep=max(deep,d)
            assert d<=2**34
            if max(lower(G,l,r,d)**3,lower(H,l,r,d)**5)*R**60 >= (2**bits)*d**60:
                ok+=1
            else:
                stack.extend([(2*l,l+r,2*d),(l+r,2*r,2*d)])
        stats.append((ok,deep))
    return stats
def value(row,u,v):
    z=row[-1]
    w=1
    for coeff in row[-2::-1]:
        w*=v
        z=z*u+w*coeff
    return z
def sweep(forms,R,n=25,bits=232):
    assert n%5==0
    power=n//5
    where={}
    x=1
    while x**n<2**bits:
        where[x**power]=x
        if power%2:where[-x**power]=-x
        x+=1
    stats=[]
    for idx,(f,g,h) in forms:
        cert=certify(g,h,R,bits)
        ntests=survived=0
        hits=[]
        # A simultaneous change of signs preserves the forms (all degrees even).
        for v in range(R):
            for u in range(1-R,R):
                if (v==0 and u<=0) or gcd(u,v)!=1:continue
                ntests+=1
                z=where.get(-value(h,u,v))
                if z is None:continue
                survived+=1
                a,b=abs(value(f,u,v)),value(g,u,v)
                assert a*a+b**3==z**n
                if a and b and gcd(a,b)==1 and max(a*a,abs(b)**3,abs(z)**n)<2**bits:
                    hits.append([a,b,z,u,v])
        stats.append(dict(index=idx,certificate=cert,tested=ntests,matched=survived,hits=hits))
    return stats
if __name__=='__main__':
    A=ArgumentParser()
    A.add_argument('mode',choices=['test','pilot','full'])
    A.add_argument('--R',type=int,default=32)
    A.add_argument('--out',default='edwards-25.json')
    o=A.parse_args()
    f=forms()
    if o.mode=='test':
        for a,b,c in f:
            for x,y in [(-3,2),(1,0),(0,-1),(0,1),(-1,-1),(14,7)]:
                for p in (a,b,c):
                    assert value(p,x,y)==sum(d*x**i*y**(len(p)-1-i) for i,d in enumerate(p))
                assert value(a,x,y)**2+value(b,x,y)**3+value(c,x,y)**5==0
        known=sweep(list(enumerate(f,1)),o.R,5,60)
        data={tuple(t[:3]) for k in known for t in k['hits']}
        assert {(3,-2,1),(10,-7,-3),(411,-41,10),(654,127,19)}<=data
        assert all(x*x+y**3==z**5 and gcd(x,y)==1 for x,y,z in data)
        print('PASS covariants and signs. n=5 control sample',sorted(data)[:6])
    else:
        items=list(enumerate(f,1))
        if o.mode=='pilot':items=items[::13]
        stats=sweep(items,o.R)
        facts=dict(R=o.R,forms=len(items),total=sum(r['tested'] for r in stats),
                   max_den=max(d for r in stats for c,d in r['certificate']),
                   pieces=sum(c for r in stats for c,d in r['certificate']),
                   matched=sum(r['matched'] for r in stats),
                   answers=sorted({tuple(t[:3]) for r in stats for t in r['hits']}))
        print(facts)
        if o.mode=='full':
            stamp=sha256(Path(__file__).read_bytes()+Path('edwards12.dat').read_bytes()).hexdigest()
            path=Path(o.out)
            with path.open('x',encoding='utf-8') as h:
                h.write(json.dumps(dict(sha256=stamp,summary=facts,rows=stats),indent=1)+'\n')
