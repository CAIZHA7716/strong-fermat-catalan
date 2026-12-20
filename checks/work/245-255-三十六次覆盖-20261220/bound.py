"""Rational verification of constants in the 255 and scaled-255 comparison."""
from map5 import *
from costs import mu

def bound():
    check()
    a,b,c=map(F,('1.375','3.792','4.125'))
    m=Profile([(1,a,1),(a,b,2),(b,c,1)])
    assert b/3<a==c/3 and a<b/2<2
    sig=F(3,5)*(m.isolated(5,4,'2.195',0)+m.isolated(5,4,'1.667',1))
    def loss(p,h,d=0):
        h,d=F(h),F(d)
        e=min(h,F(1,p))
        u=e+min(F(1),h)/p
        assert h>=0 and 0<=d<=1
        if p==2:
            v=mu(1,a)*min(h+d,1)/2+mu(a,b/2)*u+mu(b/2,2)*e
        if p==3:
            v=mu(1,b/3)*min(h+d,1)/3+mu(b/3,a)*d/3
        return h*m.delta-v/m.R
    at2=[36*loss(2,'3/2'),36*loss(2,1,'1/2')+3*sig,36*loss(2,'1/3','1/2')+5*sig,6*sig]
    at3=[36*loss(3,'1/2','1/2'),30*loss(3,'1/2','1/2')+2*sig-F(3,2)]
    d2,d3,d5=max(at2),max(at3),15*m.delta
    K=arch(48)
    T=K+36*m.phi+d2*hi(2)+d3*hi(3)+d5*hi(5)
    B=(T+sig*hi(2))/(sig-1)
    assert all(isinstance(v,F) for v in at2+at3+[B])
    print('charges',*[float(q) for q in at2+at3])
    print('sigma phi delta K d2 d3 d5 T bound',*[round(float(q),10) for q in (sig,m.phi,m.delta,K,d2,d3,d5,T,B)])
    assert sig>F('1.308') and B<114
    return B
if __name__=='__main__':bound()
