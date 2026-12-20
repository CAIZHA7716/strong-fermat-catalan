"""Elementary covariants and tests. Does not import the old curve table."""
from models import *
from math import comb
def diff(f,i):
    return {tuple(x-(i==j) for j,x in enumerate(t)):u*t[i] for t,u in f.items() if t[i]}
def val(f,v):
    x,y,z=v
    return sum(u*x**a*y**b*z**c for (a,b,c),u in f.items())
def det(A):
    return add(*(mul(sign(t),*(r[i] for i,r in zip(t,A))) for t in permutations(range(len(A)))))
def cov(f):
    R=[[diff(diff(f,i),j) for j in range(3)] for i in range(3)]
    h=cancel(det(R),-54)
    d=[diff(h,i) for i in range(3)]
    k=cancel(det([r+[v] for r,v in zip(R,d)]+[d+[{}]]),9)
    J=cancel(det([[diff(t,i) for i in range(3)] for t in (f,h,k)]),14)
    return h,k,J
def check_identity(f,h,k,J):
    # Homogeneous long division in lex order.
    g=1728*I(f)
    rem=add(mul(J,J),mul(-1,k,k,k),mul(g,*([h]*7)))
    t=max(f)
    while rem:
        u=max(rem)
        step=tuple(i-j for i,j in zip(u,t))
        assert min(step)>=0
        c=Q(rem[u],f[t])
        for a,b in f.items():
            r=tuple(i+j for i,j in zip(a,step))
            rem[r]=rem.get(r,0)-b*c
            if not rem[r]:del rem[r]
    return g
def chart(f,j):
    return {(t[(j+1)%3],t[(j+2)%3]):v for t,v in f.items()}
@cache
def shift(i,j,x,y,p):
    return tuple(((r,s),comb(i,r)*comb(j,s)*x**(i-r)*y**(j-s)*p**(r+s))
                 for r in range(i+1) if x or r==i for s in range(j+1) if y or s==j)
def translate(f,x,y,p):
    out=Counter()
    for (i,j),a in f.items():
        for t,c in shift(i,j,x,y,p):out[t]+=a*c
    return {t:c for t,c in out.items() if c}
def interval(f,p):
    order=vp(content(f),p)
    fixed=order==vp(f.get((0,0),0),p) and all(c%p**(order+1)==0 for t,c in f.items() if t!=(0,0))
    assert order<10000
    return order,order if fixed else 10**6
def test(f,h,k,p,depth):
    # Disjoint projective charts. Return possible exponents. None marks unresolved infinite intervals.
    e=vp(1728*I(f),p)
    out=set(); stats=[0]*depth
    def rec(G,chart_id,lev):
        for x,y in product(range(p),repeat=2):
            if not lev and any(v for i,v in enumerate([x,y],1) if (chart_id+i)%3<chart_id):continue
            stats[lev]+=1
            F=translate(G[0],x,y,p)
            if interval(F,p)[1]<10**6:continue
            H,K=(translate(z,x,y,p) for z in G[1:])
            l,r=interval(H,p);u,v=interval(K,p)
            a,b=max(-e,min(7*l,3*u-e)),min(7*r,3*v-e)
            t=a+(-7*e-a)%42
            if t>b:continue
            if lev+1<depth:rec((F,H,K),chart_id,lev+1)
            elif b>=10**6:out.add(None)
            else:out.update(w//7 for w in range(t,b+1,42))
    for j in range(3):
        rec([chart(t,j) for t in (f,h,k)],j,0)
    return out,stats
def get_scale(f,h,k):
    g=1728*I(f)
    d=Q(1 if g<0 else -1);n=1
    for p in (2,3,7):
        for a in (1,2,3):
            Z,stats=test(f,h,k,p,a)
            if len(Z)==1 and None not in Z:break
        (v,)=Z
        d*=Q(p)**v
        n*=p**((vp(g,p)+7*v)//6)
    assert -g*d**7==n**6
    return d,n
def run():
    f=poly({310:1,31:1,103:1})
    assert check_identity(f,*cov(f))==1728
    for i in range(1,7):
        f=(hk if i==1 else rev)(*refs[i])
        f=cancel(f,content(f))
        h,k,J=cov(f)
        g=check_identity(f,h,k,J)
        Z,count=test(f,h,k,2,6)
        assert not Z
        print('excluded',names[i]+('+' if i==1 else '-'),g,count)
    for i,(tag,f) in enumerate(cases(),4):
        G,M,D=reduce(f)
        h,k,J=cov(G)
        g=check_identity(G,h,k,J)
        d,n=get_scale(G,h,k)
        print('retained',i,tag,g,d,n)
if __name__=='__main__':run()
