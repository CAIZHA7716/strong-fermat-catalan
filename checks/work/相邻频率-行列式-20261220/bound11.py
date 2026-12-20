"""Re-evaluate the existing 60 and 24 comparisons with the adjacent-slot bound."""
from joint import *
d=F
ab=F('1.28'),F('3.51'),F('4.8')
m=prof(*ab)
s=F('1.18334')
sig=m.isolated(3,2,'1.266',0)+m.isolated(3,2,'.833',1)
assert sig>s
assert m.R==F(14467,11232) and m.delta==F(5575,14467)
def at2(m,s):
    def avg(c,e,w,v=0):
        return (joint(m,2,c,e,w,0)+joint(m,2,c,e,v,1))/2
    A=avg('2.5','-.25','.641')
    B=avg('2.5',0,'.641')
    C=avg('2.75',0,'.705')
    D=avg('2.25','-.25','.577')
    E=avg('1.5','-.5','.385')
    F0=avg(2,0,'.513')
    G=avg('3.5','1.5','1.097','.347')
    return (A,B,C,D,E,F0,G),[
        48*A+12*joint(m,2,'.5',-1,'.128',0),
        48*B+12*joint(m,2,0,'-1.5'),
        24*C+24*D+12*E-3*s,
        24*G+36*F0-9*s,18*G+36*F0-9*s]
def at3(m,s):
    h,h1,h2=[-joint(m,3,'.5',d,0,1) for d in [-F(25,18),-F(3,2),-F(7,5)]]
    return [54*h+3*s-F(3,2),54*h+6*h1,60*h2]
def show(name,*vs):
    assert all(isinstance(v,F) for v in vs)
    print(name,*(round(float(v),9) for v in vs))
def ratio(r):
    r=F(r)
    return (1+r)*(81+3560*r+3560*r**2+81*r**3)**3/(4*r*(9*abs(1-r))**8)
if __name__=='__main__':
    means,v2=at2(m,s)
    v3=at3(m,s)
    show("S slope Phi",sig,m.phi)
    show("A ... G",*means)
    show("at two",*v2)
    show("at three",*v3)
    assert min(v2)>F('12.507') and max(v3)<F('27.118')
    H0=F(292)
    ku=F('.718')
    def den(x,E):return 20*(F(x)/24+ku+F(E))
    assert H0-den(H0,'.337')>hi(50001)
    assert H0-den(H0,'.007')>hi(1+10**14)
    for u in [F(1,10**12),F('.94'),F('1.06'),10**12]:assert ratio(u)<10**14
    t=F(1,10**12)
    factor=(1+t)**8/(1-F(3560,81)*(t+t*t)-t**3)**3/(1-t)
    assert factor<F('1.001')
    assert F('.989')**6<F('.94') and F('1.011')**6>F('1.06')
    error=6*hi(1+F(1,10**4))+24*hi(1+F(11,1000)**2/(2*F('.989')))+hi(F('1.001'))
    assert error<F('.02')
    arch=60*(metric(1)+m.phi)-6*lo(2)+hi(4*9**8)+F('.02')
    L=(arch-F('12.507')*lo(2)+F('27.118')*hi(3)+hi(1+F(1,10**14)))/(s-1)
    assert L<H0
    assert H0/(3*lo(2))<141
    assert F(249)-den(249,'.337')>hi(50001)
    small=max(den(249,'.337'),den(H0,'.007'))
    assert small/(11*lo(2))<34
    assert H0/3<153*lo(2)+11*lo(F(27500,60000))
    assert 2**34<2**42*F(27500,60000)**3
    show("gap(292), arch, required limit",H0-den(H0,'.007'),arch,L)
    show("bits",H0/(3*lo(2)),small/(11*lo(2)))
    print("PASS, subject to local arguments and the existing U and 60 comparison data.")
