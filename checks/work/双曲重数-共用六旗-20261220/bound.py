"""Four-map bound for hyperbolic multiplicities. All decisions in Q."""
from maps import *
def spectral(k,mode=0):
    d,x,count=stats(k)
    # Frequencies and weights selected independently of the input values.
    if mode==1:
        p=Profile([(1,'1.116',1),('1.116','1.884',2),('1.884',5,1)])
        ws=(F('.37883')*x,F('.28785')*x)
    elif x==2:
        p=Profile([(1,'1.116',1),('1.116','1.884',2),('1.884',5,1)])
        ws=(F('.75766'),F('.57570'))
    else:
        p=Profile([(1,'1.375',1),('1.375','3.792',2),('3.792','4.125',1)])
        ws=(F('1.525'),F('1.083')) if k=='C108' else (F('2.195'),F('1.667'))
    gains=[p.isolated(x,x-1,w,i)/x for i,w in enumerate(ws)]
    return p,gains
def content(k):
    (N,D,_),j,norm=lists(k)
    e=val(D if k[0]!='C' else N,1)
    n=norm(e)
    assert n>0
    b=n
    for p in (2,3,cases[k][1][2]):b//=p**ordp(b,p)
    assert b==1
    # All roots of unity give the same absolute norm of the flag evaluation.
    # Two independent specializations: T=0, and a zero of N or N-D.
    s0=norm(N[0])
    assert N[0]!=(0,0) and not norm(D[0])
    if k=='C72':
        assert not norm(subst(N,(0,1),1)[0])
        s1=norm(subst(D,(0,1),1)[0])
    else:
        t=-1 if k=='C108' else 1
        assert val(N,t)==((0,0) if k=='B36' else val(D,t))
        s1=norm(val(D,t))
    assert s0*s1>0
    return lo(n)/2,hi(s0*s1)/2
def arch(k,n=0):
    L,h,norm=lists(k)
    d=int(k[1:])
    if not n:
        return d*(hi(2)/2+hi(3)/4)+hi(max(sum(norm(a) for a in p) for p in L))/2
    # One-dimensional integral after taking the circular mean. Jensen on n equal parts.
    c=F(d,2)+d*hi(3)/4
    coeff=[comb(d+1,i) for i in range(d+2)]
    def tail(x):
        v=[m*x**i*(n-x)**(d+1-i) for i,m in enumerate(coeff)]
        return [sum(v[i+1:]) for i in range(0,d+1,h)]
    a=tail(0)
    for j in range(1,n+1):
        b=tail(j)
        W=[F(v-u,(d+1)*comb(d,i*h)*n**d) for i,(u,v) in enumerate(zip(a,b))]
        c+=hi(max(sum(w*norm(v) for w,v in zip(W,p)) for p in L))/(2*n)
        a=b
    return c
def bound(k,mode=0,n=0):
    d,x,count=stats(k)
    p,(s,t)=spectral(k,mode)
    assert 0<t<=s<F(1,3)
    sigma=3*(s+t)
    assert sigma>1
    if x==2:assert (sigma-1)/p.delta>F('.116')
    nz,m,indices,jet=cases[k]
    q,v=content(k)
    u=arch(k,n)
    D=sum(hi(r)*j for r,j in zip((2,3,m[2]),jet))
    # Basic K-delta loss and overlaps at 2 and 3; see proof.
    bad=d*(p.delta*D+s*hi(2)+t*hi(3)/2)
    C=u+d*p.phi+bad-sigma*q+(sigma-1)*v
    base=(C/lo(2)+sigma)/(sigma-1)
    expo=max(count)*p.delta/(sigma-1)
    return p,s,t,sigma,u,q,v,bad,C,base,expo
def show(k,mode=0,n=0):
    p,*a=bound(k,mode,n)
    print(k,mode,n,*(round(float(v),8) for v in [p.phi,p.delta]+a))
if __name__=='__main__':
    check()
    print('map mode n phi delta short long sigma arch logQ logMcontent bad C bits expo')
    for k in cases:
        show(k,0,0)
        show(k,0,32)
        if k[0]=='C':show(k,1,0)
