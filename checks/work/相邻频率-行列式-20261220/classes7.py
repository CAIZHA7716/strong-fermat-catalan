"""Possible valuations for integral points on the seven twists."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'素指数-共用降层-20261220'))
from local7 import F,forms,vp,box,chart,sub2,Q,product
def cases(i,p,limit):
    d=(1,72,-12,4,8,8,Q(1,2))[i-4]
    t=(6,864,144,48,96,96,3)[i-4]
    v=vp(d.numerator,p)-vp(d.denominator,p)
    u=2*vp(t,p)
    G=F[i]
    polys=[G,*forms(G)]
    types=set();counts=[0]*limit
    def visit(H,r):
        counts[r-1]+=1
        if box(H[0],p)[1]<10000:return
        a,b=box(H[1],p);c,e=box(H[2],p)
        if b<v or e<u or (a>v and c>u):return
        # 0 means 0, 1 means 1, 2 means >=2. For 3 allow 0 or positive on b.
        L=2 if p==2 else 1
        s=[(m,n) for m,n in product(range(L+1),range(3)) if not m*n and
           ((c<=u+m or m==L) and u+m<=e) and ((a<=v+n or n==2) and v+n<=b)]
        if len(s)<=1 or r==limit:
            types.update(s)
            return
        for x,y in product(range(p),repeat=2):
            A=sub2(H[0],x,y,p)
            if box(A,p)[1]==10000:visit([A,sub2(H[1],x,y,p),sub2(H[2],x,y,p)],r+1)
    for m in range(3):
        ps=[chart(T,m) for T in polys]
        for x,y in product(range(p),repeat=2):
            visit([sub2(T,x,y,p) for T in ps],1)
    return sorted(types),counts
if __name__=='__main__':
    for i in range(4,11):
        for p in [2,3]:
            print(i,p,*cases(i,p,7),flush=True)
