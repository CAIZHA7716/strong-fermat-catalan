"""Common spectrum, powers of the radical, and a short proof with no per-solution root search."""
from bound import *
def verify():
    check()
    # W at 3 in the degree-nine map: f mod 3 has a simple and a double zero,
    # r and W are prime to f. At denominator order three the derivative is
    # a scalar multiple of r^6 (r + 7 W r') with final factor nonconstant.
    assert nine.row(nine.subst(nine.f,[1,1],1,3),3)==(1,0,0,0)
    assert nine.row(nine.subst(nine.f,[nine.d,1],1,3),3)==(1,1,0,0)
    assert nine.row(nine.r,3)==(0,0)
    assert nine.row(nine.L,3)==(0,0)
    print('map x phi Delta short long sigma total-bad C H/log2 exponent')
    for k in cases:
        d,x,count=stats(k)
        p,(s,t)=spectral(k,1)
        sigma=3*(s+t)
        assert F(0)<t<=s<F(1,3) and sigma>1
        target,m,indices,jet=cases[k]
        j=list(jet)
        assert p.phi<F('-.24443') and p.delta<F('.313465')
        if x==2:assert (sigma-1)>F('.116')*p.delta
        if k in ('A54','C108'):
            j[0]-=F(1,3)
            j[1]-=1
            j[2]-=F(2,9)
        extra=F(0)
        if x==2:
            a=p.delta/x
            assert a*a>=s*t and p.delta>=s
        else:
            extra=s*hi(2)
        # At 3, the coordinate content pays for collisions of the three short flags.
        # A long flag has half a unit of extra contact there.
        assert p.delta/x >= t/2
        bad=d*(p.delta*sum(h*hi(q) for h,q in zip(j,(2,3,m[2])))+extra)
        Q,M0=content(k)
        C=arch(k)+d*p.phi+bad-sigma*Q+(sigma-1)*M0
        L=(C/lo(2)+sigma)/(sigma-1)
        expo=max(count)*p.delta/(sigma-1)
        print(k,x,*(round(float(v),8) for v in [p.phi,p.delta,s,t,sigma,bad,C,L,expo]))
        assert C>0 and L<7800 and expo<397
        if k=='A54':assert L<7713
        if k=='B36':assert L<5100 and expo<242
        if k=='C72':assert L<4250 and expo<190
        if k=='C108':assert L<6700 and expo<309
if __name__=='__main__':verify()
