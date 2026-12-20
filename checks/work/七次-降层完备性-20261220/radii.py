"""Extra v_2(b), v_3(c), v_2(c) restrictions on the actual three arc forms.
Use values, not coefficient expansions, to bound valuations. See planes.py.
"""
import planes as p
from fractions import Fraction as Q
from itertools import product
if not __debug__:raise RuntimeError("Keep assertions")
def check(f,P,d,n,bins):
    vp=lambda z:p.vp(int(abs(z)),P)
    r=vp(Q(d).numerator)-vp(Q(d).denominator)
    s=2*vp(n)
    hk=p.cov(f)
    out=set()
    count=0
    for a,x,y in product(range(3),range(P**2),range(P**2)):
        def pt(i,j):
            v=[x+P**2*i,y+P**2*j]
            v.insert(a,1)
            return tuple(v)
        if p.at(f,pt(0,0))%(P**2):continue
        if p.interval([p.at(f,pt(i,j)) for i,j in p.grid(4)],P)[1]!=None:continue
        X=p.interval([hk(pt(i,j))[0] for i,j in p.grid(6)],P)
        Y=p.interval([hk(pt(i,j))[1] for i,j in p.grid(14)],P)
        def ok(q,t,z,last):
            lo,hi=q
            return (hi==None or hi>=t+z) and (last or lo<=t+z)
        for b,c in product(range(bins+1),range(3)):
            if b*c:continue
            if ok(X,r,c,c==2) and ok(Y,s,b,b==bins):out.add((b,c))
        count+=1
    return sorted(out),count
types={4:(2,1,6,2,[(2,0)]),5:(3,72,864,1,[(0,1),(0,2)]),10:(2,Q(1,2),3,2,[(0,1),(0,2)])}
for row in p.source.read_text('ascii').splitlines():
    if not row.startswith('F '): continue
    i,*vals=map(int,row.split()[1:])
    if i not in types:continue
    f={tuple(vals[k:k+3]):vals[k+3] for k in range(0,len(vals),4)}
    P,d,n,L,result=types.pop(i)
    ans,count=check(f,P,d,n,L)
    print(i,P,count,ans)
    assert ans and set(ans)<=set(result)
assert not types
print('PASS after two digits, (v(b),v(c)) truncated above at (2,2) or at (1,2) for p=3')
