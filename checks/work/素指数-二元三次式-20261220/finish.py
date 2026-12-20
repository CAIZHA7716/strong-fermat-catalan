"""Complete bounded Thue step with integer bracketing and continued fractions."""
from lattice import *
from random import Random

def value(p,x):
    a,b,c,d=p
    return ((a*x+b)*x+c)*x+d
def on_y(p,y,t=0):
    a,b,c,d=p
    return (a,b*y,c*y*y,d*y**3-t)
def grid(p):
    # All roots in [-R,R]. Cut at the integers immediately around each critical point.
    a,b,c,d=p
    assert a or b
    if (a or b)<0:
        p=tuple(-x for x in p)
        a,b,c,d=p
    R=2+max(abs(u) for u in p)//(a or b)
    cuts=set([-R,R])
    if not a:
        crt=[(-c)//(2*b)]
    elif b*b>=3*a*c:
        s=isqrt(b*b-3*a*c)
        # ±1 in the numerator gives enclosures whether or not s is exact.
        crt=[(-b+s)//(3*a),(-b-s)//(3*a)]
    else:crt=[]
    for h in crt:
        cuts.update(u for u in range(h-1,h+3) if -R<u<R)
    cuts=sorted(cuts)
    out=[]
    l=cuts[0]; f=value(p,l)
    assert f
    for r in cuts[1:]:
        g=value(p,r)
        if g==0:out.append((r,r))
        if f*g<0:
            i,j=l,r
            while i+1<j:
                t=(i+j)//2
                v=value(p,t)
                if not v:i=j=t
                elif v*f>0:i=t
                else:j=t
            out.append((i,j))
        l,f=r,g
    assert f
    return out

def real_intervals(p,Y,sgn):
    # disc = disc(F) * (m/g)^6 / m^4 = -108*d*m^2/g^6. At infinity there is one root iff p[0]=0.
    n=(3 if sgn<0 else 1)-int(p[0]==0)
    if not n:return
    D=8*Y*Y
    while True:
        cover=grid(on_y(p,D))
        assert len(cover)<=n
        if len(cover)==n:break
        D*=2
    for i,j in cover:
        assert j-i<=1
        yield (i+j,2*D)

def convergents(n,d,B):
    # Floor convention for negative arguments.
    assert d>0
    a,b,h,k=0,1,1,0
    while d:
        z,r=divmod(n,d)
        a,b=b,a+b*z
        h,k=k,h+k*z
        if k>B:return
        yield b,k
        n,d=d,r

def candidates(J,top,small,c):
    yield (1,0)
    for y in range(1,small+1):
        for t in (-1,1):
            for i,j in grid(on_y(J,y,t)):
                if i==j and gcd(i,y)==1:yield (i,y)
    if top>small:
        for n,d in real_intervals(J,top,c):
            for x,y in convergents(n,d,top):
                if y>small:yield (x,y)

def test():
    rng=Random(8881)
    for k in range(1200):
        a,b,g,d=(rng.randrange(-17,18) for _ in range(4))
        if k%3==0:a=0
        if not a and not b:continue
        p=(a,b,g,d)
        assert {u for u,v in grid(p) if u==v}=={x for x in range(-21,22) if value(p,x)==0}
        n,e=rng.randrange(-200,201),rng.randrange(1,60)
        ps=set(convergents(n,e,51))
        for y in range(1,52):
            x=(2*y*n+e)//(2*e)
            if 2*y*abs(x*e-y*n)<e and gcd(x,y)==1:assert (x,y) in ps

def run(names=('forms','zero')):
    test()
    stats=Counter()
    answers=set()
    t=time.perf_counter()
    for f,c,mask in items(names):
        stats['forms']+=1
        if not reduced(f,c):continue
        stats['after reduction']+=1
        for u,v,J in lattices(f,c):
            stats['lattices']+=1
            top,small=bounds(f,c,u)
            stats['small denominators']+=small
            if top:stats['nontrivial range']+=1
            if top>small:stats['CF']+=1
            for x,y in set(candidates(J,top,small,c)):
                stats['tested']+=1
                assert gcd(x,y)==1 and y<=top
                n=value(on_y(J,y),x)
                if abs(n)!=1:continue
                stats['unit value']+=1
                h=plus(scale(x,u),v,y)
                if gcd(*h)!=1:continue
                assert form(f,*h)==n*abs(c)**5
                b=-hess(f,*h)
                if not b or abs(b)>=2**141 or gcd(c,b)!=1:continue
                z=c**11-b**3
                if z<=0:continue
                a=isqrt(z)
                if a*a!=z:continue
                stats['recovery']+=1
                answers.add((a,b,c))
                if len(answers)<=5:print('match',f,c,(x,y),h,'=>',(a,b,c))
    print('totals',sorted(stats.items()))
    print('solutions',sorted(answers),'sec',round(time.perf_counter()-t,1))
    assert answers=={(3,-2,1)}
if __name__=='__main__':run()
