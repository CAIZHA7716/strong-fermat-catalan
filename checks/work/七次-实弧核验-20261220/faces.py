"""Symbolic lower faces for the 9-sheeted map. p-adic derivative proofs are separate.
For z>=0 an affine function is encoded by (value at 0, slope). Both N-jD and
E-(j-1)D are allowed at every coefficient. No samples of z are used.
"""
from nineonly import nine as n
from fractions import Fraction as Q
from functools import cache
if not __debug__:raise RuntimeError('assertions off')
def af(x):
    if x is None:return None
    return tuple(map(Q,x)) if isinstance(x,tuple) else (Q(x),Q(0))
def add(x,y,a=1):
    if x is None or y is None:return None
    return tuple(v+a*w for v,w in zip(af(x),af(y)))
def ge(x,y,strict=False):
    if x is None:return True
    t,m=add(x,y,-1)
    return m>=0 and (t>0 if strict else t>=0)
def display(x):
    t,s=af(x)
    return str(t)+((('+' if s>0 else '')+str(s)+'z') if s else '')
@cache
def table(p,c):
    def coeff(P):
        return [None if n.norm(x)==0 else n.val(x,p)
                for x in n.subst(P,[c,1],1,9)]
    return list(zip(*map(coeff,(n.N,n.E,n.D))))
def face(p,c,j,j1,s,i,k,at,weak=False):
    # Left/right endpoints of the Newton face, and its ordinates evaluated at s.
    # Weak mode permits the left endpoint to fail equality and checks all <=k.
    for t,(a,b,d) in enumerate(table(p,c)):
        options=[(af(v),add(d,m)) for v,m in ((a,j),(b,j1))]
        threshold=add(at,s,-t)
        assert any(ge(l,threshold, t<i or t>k) and ge(r,threshold,t<i or t>k)
                   for l,r in options),(p,c,j,j1,s,i,k,t,'lower',threshold,options)
        if t==k or (t==i and not weak):
            assert any(l==threshold and ge(r,threshold,True) or r==threshold and ge(l,threshold,True)
                       for l,r in options),(p,c,j,j1,s,i,k,t,'vertex',threshold,options)
    print(p,'at',c,'j,j-1',display(j),display(j1),'order',('>=' if weak else '')+display(s),'count',k-i)
def check():
    n.identities()
    # 2. xi even. The other embedding inverts W.
    for j,j1,s in [(0,(2,2),0),(3,0,-3),(-7,-7,7),(-14,-14,14),((-21,-7),(-21,-7),(21,7))]:
        face(2,0,j,j1,s,0,1,0)
        if isinstance(j,tuple):
            face(2,0,j,j1,-7,1,8,add(j,-7))
            face(2,0,j,j1,(-14,-7),8,9,add(42,(-14,-7),9))
        else:
            e=Q(j-42,8)
            face(2,0,j,j1,e,1,9,j+e)
    face(2,0,(6,3),0,Q(-14,3),0,9,0)
    # 3. n>=7.
    q=(-7,-7)
    for e,i,k,at in [((4,7),0,1,0),(0,1,8,(-4,-7)),((-4,-7),8,9,(-36,-63))]:
        face(3,0,q,q,e,i,k,at)
    # 3. n=0. The d-disc needs at least 1/2, not an exact slope.
    for j,j1 in [((0,3),0),(0,2),(0,(4,2))]:
        face(3,n.d,j,j1,Q(1,2),0,6,3,True)
    face(3,1,(0,3),0,1,0,3,3)
    face(3,1,0,2,Q(5,3),0,3,5)
    face(3,1,0,(4,2),(3,2),0,1,(7,2))
    face(3,1,0,(4,2),2,1,3,6)
    # 7. Infinite family of negative orders; except axes, unit roots are in W=1.
    for e,i,k,at in [((7,7),0,1,Q(7,2)),(0,1,8,(Q(-7,2),-7)),(q,8,9,(Q(-119,2),-63))]:
        face(7,0,q,q,e,i,k,at)
    face(7,1,0,2,Q(25,14),0,7,16)
    face(7,1,0,(4,2),(Q(7,2),2),0,1,(18,2))
    face(7,1,0,(4,2),Q(11,6),1,7,Q(49,3))
    face(7,1,(3,3),0,Q(7,6),0,9,14)
    face(7,1,(0,-7),(0,-7),Q(3,2),0,7,(14,-7))
    print('PASS. All affine inequalities are checked on the full ray.')
if __name__=='__main__':check()
