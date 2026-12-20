"""Alternative catalogue via K, positive controls for the exact descent."""
from all import *
from random import Random
from collections import defaultdict
def catalog():
    top=Dmax
    exact=[True]*(top+1)
    for q in range(2,isqrt(top)+1):
        for z in range(q*q,top+1,q*q):
            exact[z]=False
    assert all(exact[d]==(L[d]>=0) for d in range(1,top+1))
    M=isqrt(top*4//3)
    A0=isqrt(isqrt(256*top//27))
    found=defaultdict(list)
    for d in range(1,top+1):
        if not exact[d]:continue
        for f,z in forms(d):
            if not f[0]:assert disc(f)==4*z;continue
            found[f[0]].append((*f,z))
    assert max(found)==A0
    total=0
    for a in range(1,A0+1):
        current=set(found.pop(a))
        total+=len(current)
        for b in range(a//2+1):
            for c in range(-((M-b*b)//a),(M+b*b)//a+1):
                u=b*b-a*c
                # 2K = 2*b*u + a*(a*D-b*c).
                if a%2==0 and b*c%2:continue
                step=a*a if a%2 else a*a//2
                j0=(b*c)%2 if a%2 else 0
                k0=b*u+a*((a*j0-b*c)//2)
                r=top*a*a+u**3
                if r<0:continue
                high=isqrt(r)
                t=u**3-top*a*a
                low=isqrt(t-1)+1 if t>0 else 0
                ranges=((-high,high),) if not low else ((-high,-low),(low,high))
                for x,y in ranges:
                    for K in range(x+(k0-x)%step,y+1,step):
                        z,rem=divmod(K*K-u**3,a*a)
                        assert not rem and abs(z)<=top
                        if not z or not exact[abs(z)] or 27*a**4>256*abs(z) or 3*u*u>4*abs(z):continue
                        D=(2*K-2*b*u+a*b*c)//(a*a)
                        current.remove((a,b,c,D,z))
        assert not current
    assert not found and total==1383970
    print('full exact squarefree comparison',total,flush=True)
def controls():
    rng=Random(20261220)
    stat=Counter()
    d3=Counter()
    for fac in [[(2,3)],[(3,2)],[(3,7)],[(7,4)],[(2,6),(3,6)],[(2,7),(3,6),(5,8)],[(3,7),(11,6),(13,7)],[(5,6),(7,6),(11,7),(19,7)]]:
        m=1
        for p,k in fac:m*=p**k
        for D in [-1,-2,1,2,3,5,6,7,10,13]:
            if D*m*m%2:continue
            for w in (1,m*abs(D)+1):
                a=abs(w**3-D*m*m//2)
                b=-w*w
                z=(a*a+b**3)//m**2
                f=m,-w,0,D
                assert disc(f)==4*z and z*m*m==a*a+b**3 and gcd(a,b)==1 and z*a
                for p,k in fac:
                    if p==3:d3[z%3==0]+=1
                for _ in range(3):
                    i,j=(rng.randrange(-4,5) for _ in range(2))
                    y=(1,i)
                    t=plus((0,rng.choice([-1,1])),y,j)
                    F=transform(f,y,t)
                    holders=set()
                    logs=[]
                    checkone(F,z,abs(z*m*m),m,fac,3*(abs(b).bit_length()+1),stat,holders,logs)
                    assert (a,b,z*m*m) in holders,(a,b,z,m,fac,F)
                    stat['controls']+=1
    assert min(d3[True],d3[False])>0
    print('positive controls',stat,'3 ramified / unit',d3,flush=True)
if __name__=='__main__':
    controls()
    catalog()
