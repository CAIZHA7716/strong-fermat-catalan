"""Transport old segment witnesses to the generated quartics.
No old quartic is imported. The matrices align with the two existing scans."""
from covariants import *
from pathlib import Path
base=Path(__file__).resolve().parents[1]
scans=base/'相邻频率-行列式-20261220'
align=[
 (Id,1),
 (((1,1,0),(0,0,1),(1,0,0)),-1),
 (((-1,0,1),(2,-2,0),(0,-2,0)),-8),
 (((0,1,2),(0,1,0),(-2,-1,0)),8),
 (((0,1,0),(0,0,-1),(-1,0,0)),1),
 (((0,-1,0),(1,0,0),(0,0,-1)),1),
 (((0,0,1),(-1,0,0),(0,-1,0)),1)]
def cross(a,b):
    return tuple(a[(i+1)%3]*b[(i+2)%3]-a[(i+2)%3]*b[(i+1)%3] for i in range(3))
def adj(T):
    a,b,c=T
    R=tuple(zip(cross(b,c),cross(c,a),cross(a,b)))
    assert combine(T,R)==tuple(tuple(det3(T)*x for x in r) for r in Id)
    return R
def primitive(v):
    g=gcd(*v)
    assert g
    if next(x for x in v if x)<0:g=-g
    return tuple(x//g for x in v)
def image_vec(M,v):
    return primitive(tuple(sum(x*y for x,y in zip(row,v)) for row in zip(*M)))
def scan_form(g,T,r):
    U=adj(T)
    f=cancel(mul(r,act(g,U)),det3(T)**4)
    assert act(f,T)==mul(r,g) and content(f)==1
    return f
def divisors(x):
    for i in range(1,abs(x)+1):
        if x%i==0:yield i
def section(f,l):
    # choose any Q-basis a,b with l.a = l.b = 0
    a=next(w for t in Id if any(w:=cross(l,t)))
    b=cross(l,a)
    eq=act(f,(a,b,(0,0,0)))
    assert eq
    c=[eq.get((4-i,i,0),0) for i in range(5)]
    if not c[4]:yield primitive(b)
    if not c[0]:yield primitive(a)
    while not c[-1]:c.pop()
    while not c[0]:c.pop(0)
    if len(c)==1:return
    for m in divisors(c[0]):
        for n in divisors(c[-1]):
            if gcd(m,n)>1:continue
            for v in (m,-m):
                p=primitive(tuple(n*x+v*y for x,y in zip(a,b)))
                if val(f,p)==0:yield p
def points(f,i,mode):
    P=set()
    for r in (scans/(mode+'7-out.txt')).read_text(encoding='ascii').splitlines():
        kind,n,*v=r.split()
        if kind not in ('line','point') or int(n)!=i:continue
        t=tuple(map(int,v))
        assert t==primitive(t)
        if kind=='line':P.update(section(f,t))
        else:P.add(t)
    assert all(val(f,p)==0 for p in P)
    return P
def restore(C,d,n,x):
    h,k,J=C
    a,b,c=Q(abs(val(J,x)),n**3),Q(-val(k,x),n**2),Q(val(h,x),d)
    assert a*a+b**3==c**7
    if a*b*c and all(t.denominator==1 for t in (a,b,c)) and gcd(int(b),int(c))==1:
        return tuple(map(int,(a,b,c)))
def rows():
    for i,((tag,raw),(T,r)) in enumerate(zip(cases(),align,strict=True),4):
        G,M,D=reduce(raw)
        f=scan_form(G,T,r)
        C=cov(G);d,n=get_scale(G,*C[:2])
        H=cov(f);u,v=get_scale(f,*H[:2])
        assert check_identity(f,*H)*det3(T)**4==r**3*check_identity(G,*C)
        yield i,tag,G,C,d,n,T,r,f,H,u,v
def verify():
    sol=set();total=good=0
    for i,tag,G,C,d,n,T,r,f,H,u,v in rows():
        print('chart',i,tag,I(f),u,v,'T',T,'factor',r)
        P=points(f,i,'fresh')
        assert P==points(f,i,'reuse')
        for x in sorted(P):
            y=image_vec(adj(T),x)
            assert image_vec(T,y)==x and val(G,y)==0
            out=restore(C,d,n,y)
            assert out==restore(H,u,v,x)
            total+=1
            if out:good+=1;sol.add(out)
            print(' ',i,x,'=>',y,out)
    print('union',total,'valid',good,'rows',len(sol))
    for row in sorted(sol):print('solution',*row)
    assert (total,good,len(sol))==(20,6,5)
if __name__=='__main__':verify()
