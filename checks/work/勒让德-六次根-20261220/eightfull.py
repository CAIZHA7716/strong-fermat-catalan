"""Two comparisons over the same j. Decimal constants mean exact rationals.
Run using python -B eightfull.py from this folder. No external modules."""
from quartic import profile,price
from family import F,lo,hi,lm,metric,m,s,sig,joint,show,at2,bonus,ar60,err60
q=profile('1.12','2.8',3)
a=F('1.08874')
def g(c,e,u,v):
    return price(q,0,c,e,u,0)+price(q,0,c,e,v,1)
def z2(h):
    return joint(q,2,'.5',-F(h),0,1)
def z3(h):
    return joint(q,3,0,-F(h),0,1)
def zero3(h):
    return -joint(m,3,'.5',-F(h),0,1)
def l24():
    b=g(4,3,'2.211','1.86')/2
    inc=4*g('.5','.5','.28','.22')
    assert b>a>1 and inc>a
    two=[
        2+16*z2('7/4')+8*z2('3/2'),
        2+24*z2('5/3'),
        6+16*z2(1)+4*(price(q,0,2,1,'1.095',0)+price(q,0,3,2,'1.291',1))-8*a,
        6+16*z2('13/8')+4*(price(q,0,'2.5','.5','1.643',0)+price(q,0,'3.5','1.5','1.037',1))-9*a]
    three=[
        24*z3('1/2'),
        3+16*z3('3/8')+4*g('2.5','1.5','1.308','.968')-8*a]
    assert min(two)>-F('10.713') and min(three)>-F('5.347')
    K=24*(q.phi+hi(2))+hi(4)+F('10.713')*hi(2)+F('5.347')*hi(3)
    show('L24 phi, slope, increment, K',q.phi,b,inc,K)
    show('g2-a*n',*two)
    show('g3-a*n',*three)
    assert q.R==F(101,84) and q.delta==F(45,101)
    return K
def bootstrap(H,K,steps,sl=a):
    J=1
    for t,J1 in steps:
        t=F(t)
        assert t>=1 and t**4>F(3,2) and (t**4-F(3,2))**2>F(27*J,4)
        err=8*hi((t+1/t)/2)-lo(J)
        gap=H-(H+K+err)/sl
        show(f'Q>={J} implies |j|>{J1}, gap, needed',gap,hi(1+J1))
        assert gap>hi(1+J1)
        J=J1
    return J
def b60():
    assert sig>s
    means,two=at2(m,s)
    n8=2+48*means[1]+12*joint(m,2,0,-2)
    more=[n8,bonus(9),bonus(10),bonus(11)]
    assert min(two+more)>F('12.507')
    show('B60 g2-s*m base',*two)
    show('n=8..11 improved',*more)
    short=m.isolated('1.5','.5','.40',0)
    long=m.isolated('2.5','1.5','.68',1)
    nine=54*zero3('25/18')
    three=[
        nine+3*s-F(3,2)-3*(short+long),
        nine+6*zero3('.5'),
        54*zero3('71/54')+6*zero3('7/6'),
        60*zero3('11/10'),
        54*zero3('73/54')+6*zero3('.5')]
    assert max(three)<F('24.806')
    show('B60 s*m-g3',*three)
    return three
def finish(J,r,z,A,small,fee3='24.806',fee2='12.507'):
    err=err60(J,r,z,A,small)
    val=(ar60()+err+F(fee3)*hi(3)-F(fee2)*lo(2))/(s-1)+hi(1+F(1,J))
    show('B60 error, contradiction upper H',err,val)
    return val
def main():
    K=l24()
    H=282
    J=bootstrap(H,K,[('1.423',30),('1.992',210),('2.502',450),('2.744',550)])
    b60()
    up=finish(J,'.25','.7937',100000,'.02155')
    assert up<F('281.657')<H
    print('PASS: H<282 for primitive nonzero a^2+b^3=N with |N| 8-full assuming G and the local arguments.')
if __name__=='__main__':main()
