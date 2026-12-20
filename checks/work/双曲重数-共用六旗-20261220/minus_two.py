"""Twenty small tests on the Mordell curve of coefficient -2."""
from fractions import Fraction as F
from math import gcd,isqrt

if not __debug__:raise RuntimeError('keep assertions')
def points(n):
 x=F(3);y=F(5)
 for i in range(1,n+1):
  den=isqrt(x.denominator)
  assert den**2==x.denominator and den**3==y.denominator
  yield i,x.numerator,y.numerator,den
  s=F(27,10) if i==1 else (y-5)/(x-3)
  z=s*s-x-3
  y=s*(3-z)-5;x=z
  assert y*y==x**3-2

def example():
    witnesses=[5,19,5,29,5,769,5,19,29,263,5,229,5,19,5,101,5,13,29,19]
    assert 2**2230 * 9 < 3**(3*22**2)
    assert 2**12>3**5
    assert not any(x**3%9==2 for x in range(9))
    print('n, bits in X, bits in denominator Z, witness p, Z mod p^2')
    for n,X,Y,Z in points(21):
        assert gcd(X,Z)==1 and Y*Y==X**3-2*Z**6 and gcd(X*Y, Z)==1
        assert X%2 and Y%3 and gcd(X*(X**3+16*Z**6),4*Y**2*Z**2)==1
        if n==1:
            assert (X,Y,Z)==(3,5,1)
            continue
        p=witnesses[n-2]
        assert 3<p and all(p%i for i in range(2,isqrt(p)+1))
        assert Z%p==0 and Z%(p*p)>0
        print(n,X.bit_length(),Z.bit_length(),p,Z%(p*p))
    print('PASS 20 small multiples')

if __name__=='__main__':example()
