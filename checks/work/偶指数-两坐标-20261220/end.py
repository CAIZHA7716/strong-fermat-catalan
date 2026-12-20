from planes import *
from hashlib import sha256
from collections import Counter,defaultdict
def missing(t,u,v):
    # gcd of the projected pair divides the coefficient of x^k
    c=pivot(t)
    lead=t.scalar(coords(t,0,0,1))
    assert lead!=0 and gcd(u,v)==1
    for d in range(1,abs(lead)+1):
        if lead%d:continue
        P=coords(t,d*u,d*v,0)
        if any(abs(x)>B for x,B in zip(P,t.box())):continue
        A=[0]*(t.k+1)
        for l,i,j,k in monomials(t):
            A[k]+=l*(u*d)**i*(v*d)**j
        assert A[-1]==lead
        def F(x):
            s=0
            for a in A[::-1]:s=s*x+a
            return s
        M=t.box()[c]
        # residue test in the actual missing integer, no inverse
        p=101
        for w in range(p):
            if F(w)%p:continue
            for x in range((w+M)%p-M,M+1,p):
                if F(x)!=0 or gcd(x,d)!=1:continue
                z=coords(t,d*u,d*v,x)
                assert t.scalar(z)==0 and gcd(*z)==1
                yield z
def recover(g,verbose=True):
    seen=set()
    count=Counter()
    allsols=set()
    for t in models():
        for u,v in sorted(g[t.name()]):
            assert (v>0 or v==0 and u>0) and gcd(u,v)==1
            assert (t,u,v) not in seen
            seen.add((t,u,v))
            count['directions']+=1
            for z in (missing(t,u,v) if t.D=='C' else [(u,v)]):
                assert all(abs(x)<=B for x,B in zip(z,t.box()))
                if t.D=='C':count['plane_lifts']+=1
                res=t.reconstruct(z)
                if verbose:print(t.name(),z,t.image(z),res)
                if res:
                    allsols.add(res)
                    count['matches']+=1
    if verbose:print(count,sorted(allsols))
    return allsols
def read(table='sieve.txt',out='pairs.txt'):
    stats=Path(table).read_text(encoding='utf-8-sig').splitlines()
    assert stats.pop()=='completed 29'
    g=defaultdict(list)
    for row in Path(out).read_text(encoding='utf-8-sig').splitlines():
        name,u,v=row.split()
        g[name].append((int(u),int(v)))
    assert g.keys()<={t.name() for t in models()}
    for t,row in zip(models(),stats,strict=True):
        name,u,v,n,r,a,b,timer=row.split()
        X=list(t.box())
        if t.D=='C':X.pop(pivot(t))
        assert name==t.name() and [int(u),int(v)]==X and int(b)==len(g[name])
    return g
def bounds():
    sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'2311-ATG-辅助覆盖-20261220'))
    from costs import F,lo
    assert F('279.5')<404*lo(2)
    assert 2**69*4**2<3**2*182000**4 and 2**138*4**5<3**5*16600**10
    assert all(2**69*5**k<(4*X)**k and X**2<3*Y**2 for k,X,Y in [(4,200000,116000),(5,18000,11000)])
    assert 2**17*F('3.415')<3*150000 and F('1.415')**2>2
    assert 2**68*5**5<(3*21500)**5 and 2**2<=F(3,2)**5
    for k in (4,5):
        A,B,C=Twist('C',k,0).box()
        assert A*4<=B*5 and A*16<=C*25 and F(5,4)**3<2
    assert mul('C',(1,1,1),(-1,1,0))==(1,0,0)
    assert 1+F('1.26')+F('1.26')**2<4 and F('1.26')**3>2
    assert {w for w in product(range(-1,2),repeat=3) if norm('C',w)==1}=={(-1,1,0),(1,0,0),(1,1,1)}
    for j in range(4):
        a,b,c=power('C',(1,1,1),j)
        if a%2 and c%2==0:assert j in (0,3)
    print('bounds and unit checks PASS')
if __name__=='__main__':
    bounds()
    print('data hashes',*(sha256(Path(f).read_bytes()).hexdigest() for f in ('tables.bin','pairs.txt')))
    seen=recover(read())
    for k in (4,5):print(2*k,sorted(v[1:] for v in seen if v[0]==k))
