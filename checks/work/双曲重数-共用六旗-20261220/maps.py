"""Four explicit covers. Only Python standard library, exact integer identities."""
import sys
from pathlib import Path
root=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(root/'237-ATG-辅助覆盖-20261220'))
sys.path.insert(0,str(root/'2311-ATG-辅助覆盖-20261220'))
import nine
from math import comb
from costs import F,Profile,hi,lo
from nine import ordp
if not __debug__:raise RuntimeError('keep assertions')
# K=Q(i) at 5, K=Q(sqrt(-7)) at 7. Elements for K=Q(i) have type list pair tuples.
def p5(v):return v if isinstance(v,tuple) else (v,0)
def conj(v):
    a,b=p5(v);return (a,-b)
def n5(v):
    a,b=p5(v);return a*a+b*b
def mult(u,v):
    a,b=p5(u);c,d=p5(v);return a*c-b*d,a*d+b*c
def arr(A):return list(map(p5,A)) if isinstance(A,list) else [p5(A)]
def prod(*terms):
    f=[(1,0)]
    for L in terms:
        g=arr(L);out=[(0,0)]*(len(f)+len(g)-1)
        for j,v in enumerate(f):
            for k,w in enumerate(g):
                r,s=mult(v,w);a,b=out[j+k];out[j+k]=a+r,b+s
        f=out
    return f
def add(*terms):
    L=list(map(arr,terms))
    return [(sum(A[i][0] for A in L if i<len(A)),sum(A[i][1] for A in L if i<len(A))) for i in range(max(map(len,L)))]
def pow5(A,n):return prod(*([A]*n))
def der(A):return [mult(j,v) for j,v in enumerate(arr(A)) if j]
def subst(H,A,B):
    return add(*(prod(v,pow5(A,i),pow5(B,len(H)-1-i)) for i,v in enumerate(H)))
def val(H,x):return (sum(v*x**i for i,(v,w) in enumerate(H)),sum(w*x**i for i,(v,w) in enumerate(H)))
z=[0,1]
P=[16,0,1];U=[22,1];V=[-3,1];R=[-1952,-148,-84,1]
N=prod(P,pow5(U,4))
D=prod(256,pow5(V,5),[1,0])
Y=prod(R,R)
def check5():
    assert add(N,prod(-1,D))==Y
    assert add(prod(der(P),U,V),prod(4,P,V),prod(-5,P,U))==arr(R)
    assert val(arr(P),-22)==(500,0) and val(arr(P),3)==(25,0)
    J=add(prod(N,[mult(t,(-1)**j) for j,t in enumerate(D)]),prod(-1,D,[mult(t,(-1)**j) for j,t in enumerate(N)]))
    l=[105223536,33780384,1158661,4314,1]
    assert J==prod(-512,z,P,subst(l,[0,0,1],1),[1,0])
    assert all(val(arr(l),t)[0]%7 for t in range(7))
    for k in ('B36','C72'):
        a,b=pair(k)
        t=add(pow5(a,2),prod(16,pow5(b,2)))
        assert t==(prod(-4,pow5([-1,0,1],2)) if k=='B36' else pow5([1,0,1],4))
        assert add(prod(der(a),b),prod(-1,a,der(b)))==(prod((0,2),[-1,0,1],[1,0]) if k=='B36' else prod(-1,pow5([1,0,1],3),[1,0]))
def pair(k):
    if k=='B36':return [(0,2),0,(0,2)],[0,1,0]
    assert k=='C72'
    return [1,0,-6,0,1],[0,1,0,-1,0]
def lists(k):
    if k in ('A54','C108'):return nine.forms(k[0]),6,nine.norm
    a,b=pair(k)
    return [subst(p,a,b) for p in [N,D,Y]],3,n5
# Every row specifies target, thresholds, ramification lists in the order A,B,C,
# and upper bounds on 1+v_p(e) at 2,3,nu for the flag chart fields.
cases={
 'A54': (0,(2,3,7),([1]*6+[2]*24,[3]*18,[6]*2+[7]*6),(5,4,2)),
 'C108':(2,(2,3,7),([2]*54,[3]*36,[2]*6+[6]*2+[7]*12),(6,4,2)),
 'B36': (1,(2,4,5),([2]*18,[2]*6+[4]*6,[3]*2+[5]*6),(5,3,2)),
 'C72': (2,(2,4,5),([2]*36,[4]*18,[1]*6+[3]*2+[5]*12),(5,3,2))}
def stats(k):
    target,m,indices,jet=cases[k]
    d=int(k[1:]);e=indices[target][0];x=F(m[target],e)
    assert all(sum(v)==d and max(v)<=r for r,v in zip(m,indices))
    assert sum(d-len(v) for v in indices)==2*d-2
    assert all(t==e for t in indices[target][:6])
    counts=[sum(l-1 for l in v) for v in indices]
    counts[target]+=6*(1-F(1,x))
    return d,x,counts
def check():
    nine.identities();nine.rational_test()
    check5()
    for k in cases:
        L,h,norm=lists(k);a,b,c=L
        assert all(len(p)*h-h==int(k[1:]) for p in L)
        for x in ((1,) if h==6 else (1,-1)):
            u,v,w=map(lambda H:val(H,x),L)
            assert not norm([w,u,v][cases[k][0]])
            assert norm(u if k[0]=='C' else v)>0
            if h==3:assert norm(v if k[0]=='B' else u)==norm(val(b if k[0]=='B' else a,1))
        assert norm(a[0]) and norm(a[-1]) and not norm(b[0]) and not norm(b[-1])
        print(k,'degrees',stats(k),'N,D at short flag',val(a,1),val(b,1))
if __name__=='__main__':check()
