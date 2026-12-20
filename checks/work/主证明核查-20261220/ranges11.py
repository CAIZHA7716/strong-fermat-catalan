"""Bounding boxes for arithmetic in FiberCount, Shorter and Steps, narrow run only."""
from math import isqrt
if not __debug__:raise RuntimeError('keep assertions')
Z=3175000000
A=416;B=A//2;U=65065
assert 27*A**4<=256*Z<27*(A+1)**4 and 4*Z<3*U**2
C=B*B+U
K=isqrt(U**3+A*A*Z)
V=2*(K+B*U)
D=V+(C+1)//2
W=C*C+B*D
assert C<110000 and K<32000000 and V<85000000 and D<10**8
print('A B C D K U V W',A,B,C,D,K,U,V,W)
def bound(name,value,n):
    assert 0<=value<2**n
    print(name,'bits <=',value.bit_length(),'available',n)
# Mod 8 and mod 9 tests, all coordinates have magnitude at most 7 and 1.
bound('At2 expression',max(8*7**4,3*7**4,2*7**4,7**3+7),31)
bound('At3 expression',(2*(4*8)*(3*8**2))**2+4*((3*8**2)**3+8*(8*8)**2),31)
bound('BC, AC',max(B*C,A*C),31)
bound('widened ABC',A*B*C,63)
bound('D progressions',max((K+1)**2,U**3+A*A*Z,2*B*U+A*B*C+A*A*72+K+36*A*A),63)
bound('disc check',V**2+U*W,63)
bound('reduction prior to square',max(2*Z*A*A+U**3,16*Z+9*U**2,4*(U**2+Z)),63)
bound('reduction squared',max(27*(2*Z*A*A+U**3)**2,4*Z*(16*Z+9*U**2)**2),127)
bound('direction and final shear',max(4*Z**2,2*(2**44)*(2**42),2*2**88),127)
bound('last modular step',2*Z**2*2**44,127)
bound('mod 100003',max((A+3*B)*100003,(3*C+100003)*100003,2*100003**2),63)
j=(Z.bit_length()+2*D.bit_length()+2)//3
assert j<63
q=(2<<j)+max(U,W)
bound('individual Q upper',q,64)
bound('Small left',4*q*2**42,128)
bound('Small right',Z*(2**18-1)**5,128)
assert max(A,B)<2**15 and max(C,D)<2**31
print('PASS size inequalities. Variable bit checks in Steps.Move and Lift are in the paper argument.')
