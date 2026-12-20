"""Integer sign comparisons for a cubic, and runs of adjacent fractions.
No numerical root approximation. Terms are the ordinary four coefficients."""
from math import gcd,isqrt
if not __debug__:raise RuntimeError('keep assertions')

def poly(J,x,y):
    a,b,c,d=J
    return ((a*x+b*y)*x+c*y*y)*x+d*y*y*y
def discriminant(J):
    a,b,c,d=J
    return b*b*c*c-4*a*c**3-4*b**3*d-27*a*a*d*d+18*a*b*c*d
def comparer(J,index):
    # index is 0 for one real root, 1,2,3 for three, -1,-2 for a quadratic.
    # Result = sign(x/y - selected root), y>0. First nonzero coefficient positive.
    a,b,c,d=J
    if index==0:
        def side(x,y):
            s=((a*x+b*y)*x+c*y*y)*x+d*y*y*y
            return (s>0)-(s<0)
    elif index<0:
        def side(x,y):
            s=(b*x+c*y)*x+d*y*y
            if s<0:return 1 if index==-1 else -1
            if 2*b*x+c*y<0:return -int(s>0) if index==-1 else -1
            return 1 if index==-1 else int(s>0)
    else:
        def side(x,y):
            s=((a*x+b*y)*x+c*y*y)*x+d*y*y*y
            z=(3*a*x+2*b*y)*x+c*y*y
            if s==0:
                j=2 if z<0 else 1 if 3*a*x+b*y<0 else 3
                return (j>index)-(j<index)
            if z>0 and 3*a*x+b*y<0 and s<0:return -1
            if z>0 and 3*a*x+b*y>0 and s>0:return 1
            if index==1:return 1
            if index==3:return -1
            return 1 if s<0 else -1
    return side

def initial(side):
    # Unbounded part is all integers. First enclose the root using two adjacent ones.
    at=side(0,1)
    if at==0:return 0,0
    if at>0:
        a=-1;b=0
        while side(a,1)>0:b=a;a*=2
    else:
        a=0;b=1
        while side(b,1)<0:a=b;b*=2
    while b-a>1:
        t=(a+b)//2
        e=side(t,1)
        if e==0:return t,t
        if e<0:a=t
        else:b=t
    if side(a,1)==0:return a,a
    if side(b,1)==0:return b,b
    return a,b

def sequence(side,limit):
    if limit<1:return
    a,c=initial(side)
    yield a,1
    if a==c:return
    yield c,1
    b=d=1
    # a/b < root < c/d, bc-ad=1, b,d >0.
    while b+d<=limit:
        h=side(a+c,b+d)
        if h==0:
            yield a+c,b+d
            return
        if h<0:x,y,u,v=a,b,c,d
        else:x,y,u,v=c,d,a,b
        N=(limit-y)//v
        assert N>=1
        i=1;j=2
        while j<=N:
            f=side(x+j*u,y+j*v)
            if f==0:
                yield x+j*u,y+j*v
                return
            if f!=h:break
            i=j;j*=2
        j=min(j,N+1)
        while j-i>1:
            r=(i+j)//2
            f=side(x+r*u,y+r*v)
            if f==0:
                yield x+r*u,y+r*v
                return
            if f==h:i=r
            else:j=r
        x+=i*u;y+=i*v
        yield x,y
        if h<0:a=x;b=y
        else:c=x;d=y
        assert b*c-a*d==1

def large(J,limit):
    disc=discriminant(J)
    assert disc
    if (J[0] or J[1])<0:J=tuple(-w for w in J)
    if J[0]:indices=[1,2,3] if disc>0 else [0]
    else:
        assert J[1]>0
        indices=[-1,-2] if disc>0 else []
    for j in indices:
        yield from sequence(comparer(J,j),limit)

def test():
    import random
    rng=random.Random(1233)
    trials=0
    for t in range(1100):
        n=rng.randrange(-2000,2001)
        d=rng.randrange(1,1001)
        B=rng.randrange(1,151)
        def side(x,y):return (x*d>y*n)-(x*d<y*n)
        got=set(sequence(side,B))
        for y in range(1,B+1):
            w=n*y//d
            for x in (w,w+1):
                if gcd(x,y)==1 and 4*abs(x*d-y*n)*y<d:assert (x,y) in got
        trials+=1
    for t in range(950):
        rs=[]
        for i in range(3):
            x=rng.randrange(-900,901);y=rng.randrange(1,300)
            g=gcd(x,y)
            rs.append((x//g,y//g))
        rs.sort(key=lambda v:v[0]/v[1])
        if len(set(rs))<3:continue
        coeff=[1]
        for x,y in rs:
            coeff=[(s*y-t*x) for s,t in zip(coeff+[0],[0]+coeff)]
        for u,v in [*rs,(0,1),(1,1),(1,63),(-7,4)]:
            for i,(x,y) in enumerate(rs,1):
                assert comparer(coeff,i)(u,v)==(u*y>v*x)-(u*y<v*x)
        assert set(rs)<=set(large(coeff,300))
        other=(0,*[0]*3)
        (x,y),(w,n)=rs[:2]
        quad=(0,y*n,-x*n-y*w,x*w)
        assert set(rs[:2])<=set(large(quad,300))
        trials+=1
    print("PASS exact Farey paths and root comparisons",trials)
if __name__=='__main__':test()

