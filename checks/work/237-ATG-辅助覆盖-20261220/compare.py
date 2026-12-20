"""Check 54- and 108-mark gains. This file checks constants, not local proofs."""
from nine import *
def gamma(p,h):
    h=F(h)
    # Worst two-slot loss at w=0 with pattern (2,2), measured as improvement.
    if h<=F(1,p):return h/p
    return min((1+min(1,h))/p,h*(1+F(1,p))-F(1,p))
def charge(p,h,m):
    a,b,k=m.seg[0]
    assert a==1 and k==2 and b<=4
    bonus=gamma(p,h)*max(0,1-F(p)/b)/m.R if p==2 or p==3 else 0
    return h*m.delta-bonus
def a54():
    m=Profile([(1,'1.88',2),('1.88','4.76',1)])
    sig=F('1.0398')
    v=m.isolated(2,1,'.789',0)+m.isolated(2,1,'.599',1)
    assert 3*v>2*sig
    d2=(48*F(15,8)+6*F(3,2))*m.delta+2*sig
    d3=(36+18*F(3,2))*m.delta+4*sig
    d7=12*m.delta+2*sig
    K=arch('A')
    bound=K+54*m.phi+sum(d*hi(p) for d,p in zip((d2,d3,d7),(2,3,7)))
    print('A54',*(float(z) for z in (sig,K,m.phi,m.delta,d2,d3,d7,bound,(bound+sig*hi(2))/(sig-1))))
    return sig,bound
def c108():
    m=Profile([(1,'3.76',2)])
    sig=F('1.25509')
    v=m.isolated(F(7,2),F(5,2),'1.668',0)+m.isolated(F(7,2),F(5,2),'1.268',1)
    assert 6*v>7*sig
    def loss2(h):return charge(2,F(h),m)
    def loss3(h):return charge(3,F(h),m)
    def reciprocal(e,k):
        # Combined charge over both 2-adic orientations for a pair W,W^-1.
        e,k=F(e),F(k)
        assert e>2 and k>=1
        return 6*(loss2(max(0,1+k-(e-2)/6))+loss2(max(0,1+k-e/2)))
    z=F
    d2=max(8*reciprocal(z(21,4),z(7,4))+12*loss2(1),
           8*reciprocal(z(39,8),z(13,8))+reciprocal(3,1),
           9*reciprocal(z(14,3),1),
           8*reciprocal(z(49,8),z(15,8))+6*loss2(z(7,6))+5*sig,
           9*reciprocal(7,1))
    # n=7: first orientation gives >=4 sigma. The other is allowed zero.
    # n>=14: both give >= n sigma.
    d3=max(108*loss3(1),
           12*loss3(z(1,2))+12*loss3(z(5,6))+84*loss3(z(13,14))+7*sig,
           96*loss3(z(1,2))+6*sig)
    d7=(2*12+7*12*z(5,12))*m.delta
    K=arch('C')
    bound=K+108*m.phi+sum(d*hi(p) for d,p in zip((d2,d3,d7),(2,3,7)))
    print('C108',*(float(t) for t in (sig,K,m.phi,m.delta,d2,d3,d7,bound,(bound+sig*hi(2))/(sig-1))))
    return sig,bound
if __name__=='__main__':
    identities()
    rational_test()
    a54()
    c108()
