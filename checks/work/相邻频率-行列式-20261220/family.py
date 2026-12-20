"""24 and 60 marks for exponents 8,9,>=10. Assumes the U rows in the older uniform.py."""
from bound11 import *
def ar60():
    return 60*(metric(1)+m.phi)-6*lo(2)+hi(4*9**8)
def err60(J,r,z,A,small):
    z,r,A,small=map(F,(z,r,A,small))
    assert z**6<r<1 and r>1/A and small**3>=1/A
    assert all(ratio(w)<J for w in [r,1/r,A,1/A])
    t=1/A
    f=(1+t)**8/(1-F(3560,81)*(t+t*t)-t**3)**3/(1-t)
    return 6*hi(1+small)+24*hi((z+1/z)/2)+hi(f)
def bonus(n):
    # n=v2(C), only n=8,9,10,11 required. Related h decreases thereafter.
    e=min(F(0),F(n+2,8)-F(3,2))
    # Polynomial (1-W)H0^3 C - 4 b^3 W (beta-alpha W)^8 has 2-content at least 2 when 2 | C.
    return 2+24*(joint(m,2,'2.5',e,'.641',0)+joint(m,2,'2.5',e))+12*joint(m,2,0,F(n-2,6)-3)
def main():
    v=[bonus(n) for n in [8,9,10,11]]
    show("at 2, n=8..11",*v)
    assert min(at2(m,s)[1])>F('12.507') and max(at3(m,s))<F('27.118')
    assert all(x>F(y) for x,y in zip(v,['9.659','12.742','12.507','12.507']))
    assert 32*(1+F(2,64))**3*(1+F(1,128))**3/(1-F(1,64))**8<64
    uerr=(hi(F(17,8))+hi(F(5,4)))/8
    assert uerr<F('.1222')
    B3=F('27.118')*hi(3)
    for exp,a,K,H,J,r,z,A,sm,p2 in [
         (9,'.04628','.685',292,10**6,'.59','.915',10**8,'.0025','12.507'),
         (10,'.04839','.700',292,10**11,'.88','.978',10**12,'.0001','12.507')]:
        a,K,H=map(F,(a,K,H))
        assert a>F(1,24)
        gap=H-(H/24+K+uerr)/a
        assert gap>hi(50001)
        gap1=H-(H/24+K+F('.007'))/a
        assert gap1>hi(1+J)
        err=err60(J,r,z,A,sm)
        upper=(ar60()+err+B3-F(p2)*lo(2))/(s-1)+hi(1+F(1,J))
        show('gaps, error, H for '+str(exp),gap,gap1,err,upper)
        assert upper<H
    print('PASS k>=9: H<292 (11+ from bound11.py and U rows).')
if __name__=='__main__':main()
