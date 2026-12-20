"""Show one exact sample from the real arc certificates in the article."""
from certify import *

def example():
    bits,edits=pack('B','just11',None,SCALE)
    charts=parse()
    i,_,_,_,_,_,_,_,f,(h,k,J),d,n=next(t for t in gen() if t[0]==6)
    g=abs(1728*invariant(f))
    assert charts[i][0]==f and -1728*invariant(f)*d**7==n**6
    data=iter(rows0('B',i))
    ii,deg,T,B=next(data)
    assert (i,3)==(ii,deg)
    lattice(f,h,k,d,n,B,T)
    pts=centers(f)
    cache={}
    for j,row in enumerate(charts[i][1]):
        index,source=next(data)
        assert index==j
        group=[v for l,c in enumerate(source) for v in edits.pop((i,j,l),[c])]
        _,a,b0,c0,w,x,y,_,_,E,_,*P=row
        F,H,K=[shift(z,(a,b0,c0),w,x,y) for z in (f,h,k)]
        assert residual(F,R,1,0,1,P)<=E
        for ell,cert in enumerate(group):
            if len(cert)==3:continue
            u,b,r,seed,ext,p,*z=cert
            G={e:sum(v*a for v,a in zip(z,col)) for e,col in zip(M3,zip(*B))}
            for O,m in section(f,pts,p,G,cache):
                if O!=(0,1,1):continue
                if not O[a] or abs(u*(w*O[b0]-x*O[a])-b*O[a])>r*abs(O[a]) or abs(w*O[c0]-y*O[a])>abs(O[a]):continue
                out=restore((h,k,J),d,n,O)
                assert val(f,O)==0 and primitive(O)==O and out==(15312283,9262,113)
                assert u>=abs(b)+r and r>0 and ext in (0,1) and seed>=1 and any(G.values())
                q=cut(row,F,P,u,b,r,seed,ext,G,T)
                box=rect(P,E,u,b,r)
                assert box is not None
                route=check_height(i,w,d,g,H,K,q,box,bits,None,SCALE)
                print('model, chart, interval (last two zero-based)',i,j,ell)
                print('permutation, w, x, y',a,b0,c0,w,x,y)
                print('u, b, r, seed, extension, p',u,b,r,seed,ext,p)
                print('threshold T, q, route',T,q,route)
                print('point, contact, recovery',O,m,out)
                print('lattice coefficients',*z)
                print('coefficients of G in order',M3)
                print(*[G[t] for t in M3])
                return
    raise ValueError("missing example")

if __name__=='__main__':example()
