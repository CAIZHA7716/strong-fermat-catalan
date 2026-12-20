"""Full replay from the original charts, integer cubics, and optional replacement rows.
No generated height table, LLL, candidate set, or estimates from margin.py are read.
"""
from pathlib import Path
import sys
HERE=Path(__file__).resolve().parent
BASE=HERE.parent/'七次-实弧核验-20261220'
sys.path.insert(0,str(BASE))
from verify9pull import *
if not __debug__:raise RuntimeError()
SCALE=10**6
def cut(row,F,P,u,b,r,seed,ext,G,T):
    # seed only fixes a graph approximation. No inequality about q uses it as input.
    D,V=approx(F,P,u,b,r,seed,ext)
    E=residual(F,D,u,b,r,V)
    _,I,J,K,w,x,y=row[:7]
    S=w*D*u
    Y=[t*u for t in V];Y[0]+=u*y*D
    M=eval2({(e[J],e[K]):v for e,v in G.items()},3,D*(x*u+b),D*r,S,Y,S)
    extra=sum(abs(v)*e[K] for e,v in G.items())*u*E*(S+u*E)**2
    num=sup(M)+4096*S**3*extra
    threshold=4096*T*S**6
    assert threshold>0 and num>0
    l=0;h=1
    while num*h**3<threshold:h*=2
    while l+1<h:
        m=(l+h)//2
        if num*m**3>=threshold:h=m
        else:l=m
    assert num*l**3<threshold<=num*h**3 and h>seed>=1
    return h
def check_height(i,w,d,g,H,K,q,box,bits,m5,m11):
    for z in (box,(1,0,1,0,1)):
        a,_=radius(H,6,*z);b,c=radius(K,14,*z)
        L=q**42*d.denominator**7
        den=g*(w*z[0])**42*abs(d.numerator)**7
        if L*b**3>=den<<(42*bits):return 'abs'
        if not a:continue
        C=L*g*a**7
        M=max(C,L*c**3)
        if m11 and SCALE**84*C**11>=(m11*RAD[i-4])**84*den**2*M**9:return 'eleven'
        if m5 and SCALE**42*C**5>=(m5*90000)**42*den*M**4:return 'five'
    raise ValueError((i,q,'height check failed'))
def pack(panel,name,m5,m11):
    bits={'A':38,'B':95}[panel]
    assert all(x is None or type(x)==int and x>=SCALE for x in [m5,m11])
    edits={}
    if name!='base':
        assert name.isalnum()
        with (HERE/('patch-'+name+'.jsonl')).open(encoding='ascii') as f:
            header=json.loads(next(f))
            # Replacement intervals are verified directly even when shared between A and B.
            assert header[2:]==[m5,m11]
            for line in f:
                i,j,l,group=json.loads(line)
                assert (i,j,l) not in edits and group
                edits[i,j,l]=group
    return bits,edits
def rows0(panel,i):
    if panel=='A':
        with (BASE/f'arc{i}.jsonl').open(encoding='ascii') as f:
            for line in f:yield json.loads(line)
    else:yield from merged(i)
def encode(x):return len(json.dumps(x,separators=(',',':')))+1
def verify(panel,name,m5,m11):
    bits,edits=pack(panel,name,m5,m11)
    print('inputs',panel,name,bits,m5,m11,'replaced',len(edits))
    charts=parse()
    s=perf_counter();stats=Counter();res=set();width=widthZ=0
    for i,tag,_,_,_,_,_,_,f,(h,k,J),d,n in gen():
        assert charts[i][0]==f and -1728*invariant(f)*d**7==n**6
        g=abs(1728*invariant(f))
        coverage(f,charts[i][1])
        data=iter(rows0(panel,i));meta=next(data)
        ii,deg,T,B=meta
        assert (ii,deg)==(i,3) and type(T)==int
        stats['bytes']+=encode(meta)
        lattice(f,h,k,d,n,B,T)
        pts=centers(f);cache_p={};met=set();count=Counter()
        for j,row in enumerate(charts[i][1]):
            index,source=next(data)
            assert index==j
            group=[v for l,c in enumerate(source) for v in edits.pop((i,j,l),[c])]
            count['bytes']+=encode([j,group])
            count['charts']+=1
            _,a,b0,c0,w,x,y,_,_,E,_,*P=row
            F,H,K=[shift(z,(a,b0,c0),w,x,y) for z in (f,h,k)]
            assert residual(F,R,1,0,1,P)<=E
            cursor=Q(-1)
            for cert in group:
                assert len(cert) in (3,16) and all(type(v)==int for v in cert)
                u,b,r=cert[:3]
                assert r>0 and r+abs(b)<=u
                outside(P,E,cursor,Q(b-r,u))
                cursor=Q(b+r,u)
                box=rect(P,E,u,b,r)
                if len(cert)==3:
                    assert box is None
                    count['outside']+=1;continue
                seed,ext,p,*z=cert[3:]
                assert ext in (0,1) and seed>=1 and len(z)==10 and box is not None
                G={e:sum(v*a for v,a in zip(z,col)) for e,col in zip(M3,zip(*B))}
                assert any(G.values())
                width=max(width,*(abs(v).bit_length() for v in G.values()))
                widthZ=max(widthZ,*(abs(v).bit_length() for v in z))
                q=cut(row,F,P,u,b,r,seed,ext,G,T)
                try:route=check_height(i,w,d,g,H,K,q,box,bits,m5,m11)
                except Exception:
                    print('at',i,j,cert[:4])
                    raise
                count[route]+=1
                Pts=section(f,pts,p,G,cache_p)
                count['cubic']+=1
                if Pts:count['nonempty']+=1
                for O,m in Pts:
                    met.add(O);count['contact'+str(m)]+=1
            outside(P,E,cursor,Q(1))
        assert next(data,None) is None
        for O in sorted(met):
            assert val(f,O)==0 and primitive(O)==O
            out=restore((h,k,J),d,n,O)
            print('point',i,O,'gives',out)
            if out:
                a,b,c=out
                assert a>0 and b*c and gcd(a,b)==1 and a*a+b**3==c**7
                res.add(out);count['valid']+=1
        count['centers']=len(met)
        stats.update(count)
        print('checked',i,dict(sorted(count.items())),flush=True)
    assert not edits and stats['charts']==3142
    print('total',dict(sorted(stats.items())))
    print('results',sorted(res))
    print('size',width,widthZ,stats['bytes'],'seconds',round(perf_counter()-s,2))
    assert res=={(3,-2,1),(71,-17,2),(2213459,1414,65),(15312283,9262,113),(21063928,-76271,17)}
    print('PASS 7 models, adaptive bounded recovery, five signed rows.')
if __name__=='__main__':
    _,p,m,a,b=sys.argv
    verify(p,m,int(a) or None,int(b) or None)
