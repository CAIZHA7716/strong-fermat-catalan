"""All roots over F_p of a homogeneous cubic at y=1 for the squarefree-discriminant branches.
The affine polynomial here is always nonzero. Coefficients are in ascending order."""
def trim(a):
    while a and not a[-1]:a.pop()
    return a
def monic(a,p):
    a=trim(a)
    if not a:return a
    u=pow(a[-1],-1,p)
    return [x*u%p for x in a]
def reducepoly(a,b,p):
    # monic b
    k=len(b)
    assert k and b[-1]==1
    while len(a)>=k:
        t=a.pop()
        if t:
            for j in range(k-1):
                i=len(a)+1-k+j
                a[i]=(a[i]-t*b[j])%p
    return trim(a)
def gcdf(a,b,p):
    while b:
        b=monic(b,p)
        if b:a,b=b,reducepoly(a,b,p)
    return monic(a,p)
def powerpoly(k,t,f,p):
    a=[1]
    for j in bin(k)[2:]:
        u=[0]*(2*len(a)-1)
        for i,x in enumerate(a):
            for l,y in enumerate(a):
                u[i+l]=(u[i+l]+x*y)%p
        if j=='1':
            u=[(x+t*y)%p for x,y in zip([0]+u,u+[0])]
        a=reducepoly(u,f,p)
    return a
def split(f,p):
    n=len(f)-1
    if n<=0:return []
    if n==1:return [-f[0]%p]
    for t in range(p):
        g=powerpoly((p-1)//2,t,f,p)
        if not g:g=[0]
        g[0]=(g[0]-1)%p
        g=gcdf(f[:],trim(g),p)
        if 1<len(g)<len(f):
            out=split(g,p)
            # f has degree 2 or 3. Remove the first root by synthetic division.
            a=out[0]
            q=[1]
            for x in f[-2:0:-1]:q.append((a*q[-1]+x)%p)
            assert (f[0]+a*q[-1])%p==0
            return [a]+split(q[::-1],p)
    raise ArithmeticError((f,p))
def affine(f,p):
    a,b,c,d=f
    u=monic([x%p for x in (d,3*c,3*b,a)],p)
    assert u
    if len(u)<=2:return split(u,p)
    x=powerpoly(p,0,u,p)
    x+= [0]*(2-len(x))
    x[1]=(x[1]-1)%p
    g=gcdf(u,trim(x),p)
    r=split(g,p)
    assert len(g)==len(set(r))+1 and len(r)==len(g)-1
    assert all(((a*t+3*b)*t*t+3*c*t+d)%p==0 for t in r)
    return r
if __name__=='__main__':
    from random import Random
    from sizes import primes
    rr=Random(20261220)
    n=0
    for p in primes(1301):
        if p<5:continue
        for j in range(80):
            f=tuple(rr.randrange(-100,101) for _ in range(4))
            if not any(v%p for v in f):continue
            a,b,c,d=f
            assert sorted(affine(f,p))==[x for x in range(p) if ((a*x+3*b)*x*x+3*c*x+d)%p==0]
            n+=1
    print('PASS exhaustive residue checks',n)
