"""Recover the seven integer premises of Six.OrientedHeight from the fee table.
The entire argument uses W=U+V>0 with U,V positive and W maximal.
"""
from spectral import Q,Step,metric,hi,lo,show
if not __debug__:raise RuntimeError('assertions needed')
def run():
    q=Step('1.372','3.886','4.26')
    k=6*(metric(1)+q.phi)
    s=Q('1.3326')
    assert 3*q.shortlong(6,5,'2.614','1.986')>6*s
    assert 3*q.shortlong(1,1,'.442','.336')>s
    two_axes=-6*q.at(2,0,'-11/6')
    two32=-6*q.at(2,0,'-7/6')
    two_W=[s-6*q.at(2,0,-1),2*s-6*q.at(2,1,0,'.30'),
           3*s-3*q.shortlong(2,1,'.765',0,2),4*s-3*q.shortlong(3,2,'1.25','.876')]
    three_axes=[-6*q.at(3,'1/2',e) for e in ['-1/2','-5/6']]
    three_W=[3*s-Q(3,2)-3*(q.at(3,'3/2','1/2','.416')+q.at(3,'5/2','3/2','.650',1)),
             4*s-Q(3,2)-3*(q.at(0,'5/2','3/2','1.013')+q.at(0,'7/2','5/2','1.095',1))]
    show('K, s',k,s)
    show('D2 axes,axes32, W_1..4',two_axes,two32,*two_W)
    show('D3 axes ordinary,special,W_3,W_4',*three_axes,*three_W)
    d2=max(two_axes,*two_W);d3=max(*three_axes,*three_W)
    even=max(two_W);ordinary=max(three_axes[0],*three_W)
    for name,a,b,r,goal in [
        ('cap',d2,d3,0,27*5**6),('uv32',two32,d3,0,5**6),
        ('evenOrd',even,ordinary,0,5**6),('evenSmall',even,d3,4,5**6),
        ('ordinary',d2,ordinary,0,7**6),('small3',d2,d3,3,7**6),
        ('small9',d2,d3,9,5**6)]:
        assert min(a,b)>0
        drop=lo(2) if not r else 3*lo(Q(2*r,r+1))
        ub=(k+a*hi(2)+b*hi(3)-drop)/(s-1)
        assert ub<lo(goal)
        show(name,ub,'< log',goal,'slack',lo(goal)-ub)
    print('PASS seven OrientedHeight implications given the stated local inequalities')
if __name__=='__main__':run()

