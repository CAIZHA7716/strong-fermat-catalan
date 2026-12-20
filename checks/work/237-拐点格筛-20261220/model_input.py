"""Twists from Poonen--Schaefer--Stoll, Table 2, in their numbering.
A digit tuple abc for a monomial x^a y^b z^c is stored as an integer.
"""
from itertools import product
if not __debug__:raise RuntimeError('Run without -O')
data=[None,
 {310:6,31:1,103:1},
 {310:3,31:1,103:2},
 {310:3,31:2,103:1},
 {301:7,220:3,112:-3,31:1,4:-1},
 {310:-2,301:-2,211:6,130:3,121:-9,112:3,103:-1,31:3,13:-1},
 {400:1,310:2,220:3,130:2,112:18,22:9,4:-9},
 {400:-3,301:-6,220:6,211:-6,202:15,130:-4,112:-6,103:-4,22:6,13:-6},
 {400:2,310:-1,220:-12,202:3,130:-5,121:-6,103:2,40:-2,31:6,22:3,13:2},
 {400:2,310:4,301:-4,220:-3,211:-6,202:6,130:-1,112:-6,40:-2,31:2,22:-3,13:6},
 {310:1,301:-1,202:3,121:3,112:3,103:3,40:-1,31:1,22:3,13:-12,4:3}]
F=[None]+[{tuple(map(int,f'{i:03d}')):v for i,v in row.items()} for row in data[1:]]
def val(f,x):return sum(c*x[0]**i*x[1]**j*x[2]**k for (i,j,k),c in f.items())
def derivative(f,i):
    return {tuple(v-(k==i) for k,v in enumerate(q)):c*q[i] for q,c in f.items() if q[i]}
from itertools import permutations
from math import factorial,gcd,isqrt
from fractions import Fraction
def sign(perm):
    return (-1)**sum(x>y for i,x in enumerate(perm) for y in perm[i+1:])
def exact(a,b):
    assert a%b==0
    return a//b
def invariant(f):
    s=0
    for m in product(permutations(range(3)),repeat=4):
        v=1
        for perm in m:v*=sign(perm)
        for u in zip(*m):
            v*=f.get(tuple(u.count(j) for j in range(3)),0)
            for j in range(3):v*=factorial(u.count(j))
        s+=v
    return exact(s,5184)
def root(n,k):
    t=1
    while t**k<n:t*=2
    h=0
    while t-h>1:
        z=(h+t)//2
        if z**k>=n:t=z
        else:h=z
    if t**k==n:return t
def recover(j):
    if j in (None,0,1728):return None
    r=j/1728
    b=root(abs(r.numerator),3);c=root(r.denominator,7)
    if b==None or c==None:return None
    if r>1:c=-c
    if r*c<0:b=-b
    n=c**7-b**3
    a=isqrt(n)
    if a*a!=n:return None
    assert gcd(b,c)==1 and a and b and c and Fraction(1728*b**3,c**7)==j
    return a,b,c

