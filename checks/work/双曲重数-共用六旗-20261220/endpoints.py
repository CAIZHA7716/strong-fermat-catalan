"""Use the exact terminating lower endpoints printed for the four maps."""
from bound import *

def up(z,digits=6):
    fac=10**digits
    n=-((-z*fac)//1)
    assert n>=0 and z<=F(n,fac)
    return f'{n//fac}.{n%fac:0{digits}d}'

def endpoints():
    check()
    caps={'A54':('193.772',7713,397),'C108':('433.766',6700,309),
          'B36':('127.413',5100,242),'C72':('275.398',4250,190)}
    print('map x short long sigma sign C bits exponent (last three rounded up)')
    for k in caps:
        d,x,count=stats(k)
        p,(s,t)=spectral(k,1)
        a=p.delta/x
        assert p.delta==F(20000,63803) and p.phi<F('-.24443')
        pair=('0.250806434','0.094653508') if x==2 else ('0.269153678','0.095446825')
        g,h=map(F,pair)
        assert g<=s and h<=t and 0<h<=g<F(1,3)
        assert a>=h/2 and p.delta>=g
        sigma=3*(g+h)
        assert sigma==F('1.036379826' if x==2 else '1.093801509')
        target,m,indices,jet=cases[k]
        j=list(jet)
        if k in ('A54','C108'):
            j[0]-=F(1,3);j[1]-=1;j[2]-=F(2,9)
        if x==2:
            assert a*a-g*h>F('.000825')
            extra=F(0)
        else:
            assert a*a-g*h<0
            extra=g*hi(2)
        bad=d*(p.delta*sum(b*hi(q) for b,q in zip(j,(2,3,m[2])))+extra)
        Q,V=content(k)
        C=arch(k)+d*p.phi+bad-sigma*Q+(sigma-1)*V
        bits=(C/lo(2)+sigma)/(sigma-1)
        exponent=max(count)*p.delta/(sigma-1)
        Ct,bt,rt=caps[k]
        assert 0<C<F(Ct) and bits<bt and exponent<rt
        print(k,x,*pair,sigma,'+' if a*a>=g*h else '-',up(C),up(bits),up(exponent))
if __name__=='__main__':endpoints()
