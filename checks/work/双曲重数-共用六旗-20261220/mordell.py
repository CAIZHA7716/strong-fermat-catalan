"""Exact bounds for the two projections used for Mordell denominators.
This only uses rational endpoints. No integral points are enumerated.
"""
from endpoints import up
from bound import *

def verify():
    p=Profile([(1,'1.5',1),('1.5','3.5',2),('3.5',5,1)])
    delta=p.delta
    assert delta==F(10,31) and p.phi<F('-.29457')
    phi=F('-.29457')
    S=hi(2)/2+hi(3)/4
    sigma=[]
    for k,x,weights,gg in [('B60',3,('1.205','.793'),('.269199','.117141')),
                           ('C108',6,('2.521','1.835'),('.30038','.12996'))]:
        g,t=map(F,gg)
        s=3*(g+t)
        assert 0<t<=g<F(1,3) and delta>=g and s>1
        for i,gain in enumerate((g,t)):
            assert p.isolated(x,x-1,weights[i],i)/x>=gain
        sigma.append(s)
        eps=max(F(0),t/2-delta/x)
        if k=='B60':
            assert s==F('1.15902') and eps==0
            d=60
            assert 17**2+2*56**2==81**2 and 3213**2+2*1080**2<3560**2
            assert 7**2+2*4**2==9**2 and 4*(8**2*2)**4==2**30
            Q=30*lo(2)
            V=12*hi(3)+30*hi(2)
            H=d*S+hi(2*(2*81+2*3560)**3+4*18**8)
            K=6*hi(2)+4*hi(3)
        else:
            assert s==F('1.29102') and 0<eps<F('.01122')
            d=108
            Q,V=content('C108')
            H=arch('C108')
            K=F(17,3)*hi(2)+3*hi(3)+F(16,9)*hi(7)
        C=H+d*phi+d*(delta*K+g*hi(2)+eps*hi(3))-s*Q+(s-1)*V
        assert 0<C<F('205.1' if k=='B60' else '448.6')
        print(k,'sigma',s,'epsilon3',up(eps),'upper constant',up(C))

    b,c=sigma
    # Order >=1 for arbitrary exceptional primes. The multiplicity at
    # the six flags contributes 6*e*(1-1/m_Y), in units of Delta.
    assert max(30,18*2+6*(1-F(1,3)),2*5+6*7)==52
    assert max(54,36*2,2*5+12*6+12*(1-F(1,12)))==93
    L=12*delta+6*(c-b)
    assert 0<5*delta<L and c>b
    for branch in ('C','B'):
        # Upper bounds for H/log(2) and log(C)/log(2) as affine forms
        # in log2(R), log2(U).
        if branch=='C':
            h=[(F('448.6')/lo(2)+c)/(c-1),93*delta/(c-1),L/(c-1)]
            z=h
        else:
            h=[(F('205.1')/lo(2)+b)/(b-1),52*delta/(b-1),12*delta/(b-1)]
            z=[(i+j)/c for i,j in zip(h,(F('448.6')/lo(2),93*delta,L))]
        assert all(0<i<j for i,j in zip(h,[2230,106,25]))
        assert all(0<i<j for i,j in zip(z,[2230,105,F(45,2)]))
        assert all(i*2<3*j for i,j in zip(z,[1500,70,15]))
        print(branch,'large, H',*map(up,h),'log C',*map(up,z))
    assert 11**2==(-23)**3+3*4**6
    assert F(-383,1000)**2==F(129,100)**3-2
    assert F(27,10)**2-6==F(129,100)
    assert F(27,10)*(3-F(129,100))-5==F(-383,1000)
    print('PASS denominator inequality and two examples')

if __name__=='__main__':verify()
