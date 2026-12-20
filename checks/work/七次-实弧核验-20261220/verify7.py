"""Direct verification of a small cubic certificate for each closed interval.
Only Python standard library and the independently generated Klein models.
No import of an LLL routine, grid search, old curve table, point table, or the certificate generator.
"""
from pathlib import Path
from fractions import Fraction as Q
from itertools import product
from math import comb,gcd,isqrt
from collections import Counter
from functools import cache
from time import perf_counter
import sys,json
if not __debug__:raise RuntimeError('Assertions must be on')
ROOT=Path(__file__).resolve().parent
sys.path.insert(0,str(ROOT.parent/'七次-从参考曲线生成-20261220'))
from transport import rows as gen, val, restore, I as invariant
SOURCE=ROOT.parent/'相邻频率-行列式-20261220'/'fresh7.txt'
M3=[(3-j-k,j,k) for k in range(4) for j in range(4-k)]
R=2**128
RAD=(13500,36300,57600,57600,57600,57600,51400)
LIFT=((2,8),(3,6),(5,3),(7,3),(11,2))
def parse():
    groups={}
    for line in SOURCE.read_text(encoding='ascii').splitlines():
        t=line.split()
        if t[0]=='F':
            i,*z=map(int,t[1:])
            assert len(z)%4==0 and i not in groups
            f={tuple(z[a:a+3]):z[a+3] for a in range(0,len(z),4)}
            assert len(f)*4==len(z)
            groups[i]=(f,[])
        else:
            a=list(map(int,t))
            assert a[0]==i and len(a)==24
            groups[i][1].append(a)
    assert list(groups)==list(range(4,11))
    return groups
def shift(f,axes,w,x,y):
    # f of the triple with coordinates w,x+X,y+Y on the given axes.
    out=Counter()
    for a,c in f.items():
        h,s,t=[a[j] for j in axes]
        C=c*w**h
        for i in range(s+1):
            z=C*comb(s,i)*x**(s-i)
            if z:
                for j in range(t+1):out[i,j]+=z*comb(t,j)*y**(t-j)
    return {a:c for a,c in out.items() if c}
def separated(p):return 2*abs(p.get((0,0),0))>sum(map(abs,p.values()))
def coverage(f,A):
    remaining=set()
    for r in A:
        _,i,j,k,w,x,y=r[:7]
        assert sorted((i,j,k))==[0,1,2] and (w&(w-1))==0 and w>=1 and max(abs(x),abs(y))<w
        remaining.add((i,w,x,y) if (i+1)%3==j else (i,w,y,x))
    assert len(remaining)==len(A)
    def tree(i,w,x,y):
        if (i,w,x,y) in remaining:
            remaining.remove((i,w,x,y));return
        if separated(shift(f,(i,(i+1)%3,(i+2)%3),w,x,y)):return
        assert w<2**55,('gap',i,w,x,y)
        for a,b in product((-1,1),repeat=2):tree(i,2*w,2*x+a,2*y+b)
    for i in range(3):tree(i,1,0,0)
    assert not remaining
def vp(z,p):
    assert z
    e=0
    while z%p==0:e+=1;z//=p
    return e
def projective(f,p,k):
    # Independently normalize the LAST unit to 1, then lift only zeros.
    for h in range(3):
        S=[tuple((*v,1,*([0]*(2-h)))) for v in product(range(p),repeat=h)]
        S=[v for v in S if not val(f,v)%p]
        i,j=[a for a in range(3) if a!=h]
        m=p
        for _ in range(k-1):
            A=[]
            for v in S:
                for x,y in product(range(p),repeat=2):
                    z=list(v);z[i]+=x*m;z[j]+=y*m
                    if val(f,z)%(m*p)==0:A.append(tuple(z))
            m*=p;S=A
        yield from S
def needs(z,p,k,a):
    # Required v_p(z) >= a. Also tell if we can force strictness.
    if a<0:return True,True
    return not z%p**min(k,a), k>a and not z%p**(a+1)
def lattice(f,h,K,d,n,basis,T):
    assert T>0 and len(basis)==10 and all(len(B)==10 and all(type(x)==int for x in B) for B in basis)
    counts=[]
    for p,k in LIFT:
        t=p**vp(T,p);T//=t
        if t==1:continue
        assert t<=p**k
        e=vp(d.numerator,p)-vp(d.denominator,p);s=2*vp(n,p)
        points=set()
        for v in projective(f,p,k):
            r1,r2=needs(val(h,v),p,k,e)
            t1,t2=needs(val(K,v),p,k,s)
            if r1 and t1 and not (r2 and t2):
                points.add(tuple(x%t for x in v))
        for v in points:
            for B in basis:
                assert not val(dict(zip(M3,B)),v)%t
        counts.append((p,t,len(points)))
    assert T==1
    return counts
def norm(a):return sum(map(abs,a))
def multiply(a,b):
    C=[0]*(len(a)+len(b)-1)
    for j,x in enumerate(b):
        if x:
            for k,y in enumerate(a):C[j+k]+=x*y
    return C
def affpow(x,y,n):
    return [x**(n-j)*y**j*comb(n,j) for j in range(n+1)]
def eval2(F,m,a,b,L,Z,t):
    # L^m t^m F((a+bX)/L,Z/t) in descending Y powers.
    C=[]
    for j in range(m,-1,-1):
        C=multiply(C,Z) if C else []
        C.extend([0]*max(0,m-j+1-len(C)))
        for k in range(m-j+1):
            s=F.get((k,j),0)*L**(m-k)*t**(m-j)
            if s:
                for l,v in enumerate(affpow(a,b,k)):C[l]+=s*v
    return C
def residual(F,D,U,a,b,Z):
    # U^4 D^4 F((a+bT)/U,Z/D), derivative lower bound in D^3 units
    B=max(norm(Z),D)
    H=abs(F[0,1])*D**3
    for (i,j),v in F.items():
        if j and (i,j)!=(0,1):H-=j*abs(v)*B**(j-1)*D**(4-j)
    assert H>0
    r=norm(eval2(F,4,a,b,U,Z,D))
    L=H*U**4
    return -(-r//L)
def image(P,E,u,b,r):
    # Return center and radius of P((b+rT)/u) in units of 1/(R*u^12).
    L=[0]*len(P)
    for j,c in enumerate(P):
        C=c*u**(12-j)
        for k,a in enumerate(affpow(b,r,j)):L[k]+=C*a
    return L[0],norm(L[1:])+E*u**12,R*u**12
def outside(P,E,a,b):
    if a==b:return
    assert -1<=a<b<=1
    # Missing intervals from the builder are unions of complete 1/32 cells.
    assert (a*32).denominator==(b*32).denominator==1
    for t in range(int(a*32),int(b*32)):
        c,z,w=image(P,E,64,2*t+1,1)
        assert abs(c)>w+z,('missing live portion',a,b,t)
def rect(P,E,u,b,r):
    c,z,M=image(P,E,u,b,r)
    # centers and radii in units 1/(4u), for use with scaled forms
    a=max(-2*u,2*u*(c-z)//M)
    h=min(2*u,-(-2*u*(c+z)//M))
    if a>h:return None
    return 4*u,4*b,4*r,a+h,h-a
def radius(poly,m,D,X,s,Y,t):
    v=err=0
    for (i,j),c in poly.items():
        a=c*D**(m-i-j)
        z=a*X**i*Y**j
        v+=z
        err+=abs(a)*(abs(X)+s)**i*(abs(Y)+t)**j-abs(z)
    return max(0,abs(v)-err),abs(v)+err
def height(row,d,g,h,K,q,box,bits=38):
    # Check any of the three ATG consequences from seven.md.
    i,_,_,_,w=row[:5];r=RAD[i-4]
    assert q>=1
    for A in [box,(1,0,1,0,1)]:
        m,_=radius(h,6,*A)
        t,U=radius(K,14,*A)
        a=q**42*d.denominator**7
        B=(w*A[0])**42*abs(d.numerator)**7
        if a*t**3>=B*g*2**(bits*42):return
        if a*m**7>=B*r**42 and a*a*g**9*m**77>=B**2*r**84*U**27:return
        if a*m**7>=B*90000**42 and a*g**4*m**35>=B*90000**42*U**12:return
    raise ValueError(('uncertified height',i,w,q,box))

def approx(F,P,u,b,r,Qmax,ext):
    # Produce a suggestion for the graph. Its actual residual is checked afterwards.
    D=1<<(max(180,6*Qmax.bit_length()+48)+56*ext)
    A=Counter()
    for (i,j),x in F.items():
        v=x*u**(4-i)*D**(4-j)
        for k,y in enumerate(affpow(b,r,i)):A[k,j]+=v*y
    y=0
    for x in reversed(P):y=y*b//u+x*D//R
    for _ in range(9):
        f=sum(A[0,j]*y**j for j in range(5))
        h=sum(A[0,j]*j*y**(j-1) for j in range(1,5))
        assert h
        if abs(f)<=abs(h):break
        y-=(2*f+h)//(2*h)
    V=[[y**j] for j in range(5)]
    for k in range(1,18+10*ext):
        for j in range(5):
            V[j].append(sum(V[1][l]*V[j-1][k-l] for l in range(1,k)) + y*V[j-1][k] if j>1 else 0)
        t=sum(x*V[j][k-i] for (i,j),x in A.items() if i<=k)
        w=(h-2*t)//(2*h)
        for j in range(1,5):V[j][k]+=j*w*y**(j-1)
    return D,V[1]
def sup(L):
    # Use cos(t)*cos(jt)=(cos((j+1)t)+cos((j-1)t))/2. Returned bound in units 1/4096.
    v=(L+[0]*13)[:13]
    B=[v[12]]
    for k in range(11,-1,-1):
        C=[0]*(len(B)+1)
        for i,c in enumerate(B):C[i+1]+=c;C[abs(i-1)]+=c
        C[0]+=v[k]<<(12-k)
        B=C
    return norm(B)+(norm(L[13:])<<12)
def real(row,F,P,u,b,r,q,ext,G,T):
    D,V=approx(F,P,u,b,r,q,ext)
    E=residual(F,D,u,b,r,V)
    _,I,J,K,w,x,y=row[:7]
    S=w*D*u
    W=[u*z for z in V];W[0]+=u*y*D
    f={(a[J],a[K]):v for a,v in G.items()}
    L=eval2(f,3,D*(x*u+b),D*r,S,W,S)
    extra=sum(j*abs(v) for (i,j),v in f.items())*u*E*(S+u*E)**2
    # L = S^6 G(1,u_1/q,v_1/q) at the graph approximation.
    A=(sup(L)+(extra*S**3<<12))*q**3
    C=(S**6*T)<<12
    assert A<C,('auxiliary not small',u,b,r,q)
    return A/C
def primitive(X):
    a=gcd(*X)
    assert a>0
    if next(j for j in X if j)<0:a=-a
    return tuple(j//a for j in X)
def centers(f):
    return set(primitive(v) for v in product(range(-2,3),repeat=3) if any(v) and val(f,v)==0)
def same(v,X,p):
    return all((a*y-b*x)%p==0 for x,a in zip(v,X) for y,b in zip(v,X))
def order(f,g,X,p):
    # Congruent points normalized in coordinate i. The true branch is regular by F_Y a p-unit.
    for i in range(3):
        if X[i]%p==0:continue
        for k in range(3):
            if k==i:continue
            a=(i,3-i-k,k)
            F,G=[shift(z,a,*(X[t] for t in a)) for z in (f,g)]
            e=F.get((0,1),0)
            if e%p==0:continue
            assert not F.get((0,0),0) and not G.get((0,0),0)
            V=[0]
            for m in range(1,13):
                L=eval2(F,4,0,1,1,V,1)
                V.append(-Q((L+[0]*(m+1))[m],e))
                H=eval2(G,3,0,1,1,V,1)
                c=Q((H+[0]*(m+1))[m])
                if c:
                    if c.numerator%p and c.denominator%p:return m
                    return 0
            return 0
    return 0
def section(f,C,p,G,cache_p):
    if p not in cache_p:
        assert type(p)==int and 1<p<500 and all(p%d for d in range(2,isqrt(p)+1))
        cache_p[p]=tuple(projective(f,p,1))
    out=[]
    for v in cache_p[p]:
        if val(G,v)%p:continue
        ls=[X for X in C if same(v,X,p) and val(G,X)==0]
        assert len(ls)==1,('unaccounted residue',v,p)
        O=ls[0]
        m=order(f,G,O,p)
        assert m,('uncontrolled contact',p,v,O)
        out.append((O,m))
    return out
def audit(i,f,C,d,n,A,source,details=False,bits=38):
    assert bits in (38,95)
    ts=perf_counter()
    h,K,J=C;g=abs(1728*invariant(f))
    assert g*d**7 in (Q(n**6),Q(-n**6))
    assert -1728*invariant(f)*d**7==n**6
    coverage(f,A)
    data=iter(source)
    tag,deg,T,B=next(data)
    assert tag==i and deg==3 and type(T)==int
    lc=lattice(f,h,K,d,n,B,T)
    pts=centers(f)
    cnt=Counter();cache_p={};met=set();peak=0.;Rmax=0
    for pos,row in enumerate(A):
        index,ls=next(data)
        assert index==pos
        _,a,b0,c,w,x,y,_,old,E,_,*P=row
        F,H,L=[shift(j,(a,b0,c),w,x,y) for j in (f,h,K)]
        assert residual(F,R,1,0,1,P)<=E
        cnt['charts']+=1;cnt['old']+=old
        cursor=Q(-1)
        for cert in ls:
            assert len(cert) in (3,16) and all(type(v)==int for v in cert)
            u,b,r=cert[:3]
            assert r>0 and r+abs(b)<=u
            outside(P,E,cursor,Q(b-r,u))
            cursor=Q(b+r,u)
            box=rect(P,E,u,b,r)
            if len(cert)==3:
                assert box is None
                cnt['outside']+=1;continue
            q,ext,p,*z=cert[3:]
            assert ext in (0,1) and len(z)==10 and box is not None
            height(row,d,g,H,L,q,box,bits)
            G={e:sum(h*c0 for h,c0 in zip(col,z)) for e,col in zip(M3,zip(*B))}
            assert any(G.values())
            res=real(row,F,P,u,b,r,q,ext,G,T)
            if res>peak:peak=res
            S=section(f,pts,p,G,cache_p)
            Rmax=max(Rmax,q)
            cnt['cubic']+=1
            if ext:cnt['extended']+=1
            if S:cnt['nonempty']+=1
            for O,m in S:
                met.add(O);cnt['contact'+str(m)]+=1
        outside(P,E,cursor,Q(1))
    assert next(data,None) is None
    answers=[]
    for O in sorted(met):
        assert val(f,O)==0 and primitive(O)==O
        out=restore(C,d,n,O)
        if out:
            assert out[0]>0 and gcd(out[0],out[1])==1 and out[0]**2+out[1]**3==out[2]**7
            answers.append(out)
        if details:print('point',i,O,'gives',out)
    print('model',i,'N',T,'lifts',lc,'centers',len(pts),'used',len(met),'valid',len(answers),'peak',round(peak,8),'qmax',Rmax,'pmax',max(cache_p),flush=True)
    print('checked',i,dict(sorted(cnt.items())),'sec',round(perf_counter()-ts,2),flush=True)
    return cnt,answers,met
def run(tags,details=True):
    A=parse()
    total=Counter();result=set()
    t=perf_counter()
    for i,tag,_,_,_,_,_,_,f,C,d,n in gen():
        if i not in tags:continue
        assert f==A[i][0]
        inputfile=ROOT/('arc%d.jsonl'%i)
        with inputfile.open(encoding='ascii') as fp:
            cnt,sol,met=audit(i,f,C,d,n,A[i][1],(json.loads(line) for line in fp),details)
        total.update(cnt);result.update(sol);total['centers']+=len(met);total['valid']+=len(sol)
    print('total',dict(sorted(total.items())))
    print('results',sorted(result))
    if set(tags)==set(range(4,11)):
        assert result=={(3,-2,1),(71,-17,2),(2213459,1414,65),(15312283,9262,113),(21063928,-76271,17)}
        print('PASS 7 models, full bounded recovery, five signed rows. Seconds',round(perf_counter()-t,2))
    return total,result
if __name__=='__main__':run(list(map(int,sys.argv[1:])) if len(sys.argv)>1 else range(4,11))
