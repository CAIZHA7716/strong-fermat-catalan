"""Orthogonality of the eight branches near x=infinity in the degree-ten comparison."""
from eightfull import *
from family import ratio
from functools import lru_cache
def binomial(poly,r,n):
    # Coefficients through degree n by P*(P^r)' = r*P'*P^r
    assert poly[0]==1
    a=[F(1)]
    for i in range(1,n+1):
        a.append(sum(((1+r)*j-i)*poly[j]*a[i-j] for j in range(1,min(len(poly),i+1)))/i)
    return a
@lru_cache(None)
def coeff(k):
    a=F(k,8)
    x=binomial([1,6,15,12],3*a,k-1)
    y=binomial([1,F(14,3),9],-1-a,k-1)
    return -F(8,3*k)*sum(i*j for i,j in zip(x,y[::-1]))
def rootup(v,k,d=10**9):
    l=0;h=d
    while h**k<v*d**k:h*=2
    while h>l+1:
        u=(l+h)//2
        if u**k<v*d**k:l=u
        else:h=u
    assert F(h,d)**k>=v
    return F(h,d)
def eight(J,K=16):
    # Analytic functions on t^8=-4/(81j), |t|<=.67.
    radius=F('.67')
    J0=F(4,81)/radius**8
    assert J>=J0>max(1,ratio(F(1,100)),ratio(100))
    t=rootup(F(4,81*J),8)
    assert t<radius
    d=2*hi(100)
    sq=F('1.414214')
    assert sq**2>=2
    vals=[d*(t/radius)**(K+i)/(1-(t/radius)**8) for i in range(8)]
    assert K%8==0
    for k in range(1,K):
        vals[k%8]+=sq*abs(coeff(k))*t**k
    return (2*vals[0]**2+2*vals[4]**2+sum((vals[i]+vals[8-i])**2 for i in (1,2,3)))/6
def outside(J,A):
    assert A>1 and max(ratio(A),ratio(1/F(A)))<J
    t=1/F(A)
    u=1-F(3560,81)*(t+t*t)-t**3
    assert u>0
    f=(1+t)**8/u**3/(1-t)
    return 6*hi(1+rootup(t,3))+hi(f)
def improved(J,A,fee3='24.806',fee2='12.507',display=True):
    err=eight(J)+outside(J,A)
    val=(ar60()+err+F(fee3)*hi(3)-F(fee2)*lo(2))/(s-1)+hi(1+F(1,J))
    if display:show('Eight middle, outer, sum, upper H',eight(J),outside(J,A),err,val)
    return val
if __name__=='__main__':
    print('coefficients of sqrt(-2)',*[str(coeff(k)) for k in range(1,9)])
    K=l24()
    b60()
    J=bootstrap(F('279.5'),K,[('1.423',27),('1.969',190),('2.474',380),('2.692',450)])
    assert improved(J,144000)<F('279.5')
    print('PASS H<279.5, conditional on G and the local analysis.')
