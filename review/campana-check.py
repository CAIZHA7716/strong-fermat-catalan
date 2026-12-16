"""Exact algebra and score checks for the (2,3,7)-full and (2,3,8)-full notes.
No floating point is used in the comparisons. Printouts are rounded.
The proof of the comparison at each place is in the accompanying note.
"""
from pathlib import Path
from runpy import run_path
E=run_path(str(Path(__file__).with_name("sixty-check.py")))
x=E["x"]
F,ln,gain,resultant=(E[key] for key in ("F","ln","gain","resultant"))
if not __debug__:
    raise RuntimeError("Assertions must be enabled")
p=x**2+13*x+49
q=x**2+5*x+1
r=x**4+14*x**3+63*x**2+70*x-7
j=p*q**3
assert j-1728*x==r**2
assert j.d()*x-j==7*q**2*r
assert 27*x**2-196*p==-(13*x+98)**2
assert abs(resultant(p,q))==2**6*7
assert abs(resultant(q,q.d()))==3*7
assert abs(resultant(p,p.d()))==3**3
assert abs(resultant(r,r.d()))==2**8*3**6*7**3
D=x**3-8*x**2+5*x+1
L=49*x*(x-1)
f=x**2-x+1
g=x**6+229*x**5+270*x**4-1695*x**3+1430*x**2-235*x+1
assert L**2+13*L*D+49*D**2==49*f**3
assert L**2+5*L*D+D**2==g
assert L.d()*D-L*D.d()==-49*f**2
assert abs(resultant(D,D.d()))==7**4
assert 63*7**3+1728<2**15 and 196*63<2**14
def L1(p):
    return sum(abs(x) for x,y in p.c)
assert all(b==0 for a,b in g.c)
M=L1(f)**3*L1(g)**3+1728*2*L1(D)**7
assert M==2144533492287<2**42
assert 2**40>E["M"]
print("Degree 8, degree 24 and degree 48 data passed.")
def rate(n,d,w,long):
    c=F(n,d)
    return gain(c,c-1,F(w),long)
a=rate(8,2,"2.003",False)
b=rate(8,6,"0.206",True)
assert a>F("1.1979") and b>F("0.0654") and 6*(a+3*b)/8>F("1.0455")
s=rate(7,1,"3.583",False)
l=rate(7,1,"2.549",True)
u=rate(7,2,"1.735",False)
v=rate(7,2,"1.163",True)
assert s>F("2.216") and l>F("0.897") and u>F("1.020") and v>F("0.417")
assert (s+l+4*u)/7>F("1.027")
assert 6*u/7>F("0.874") and 6*v/7>F("0.357")
print("Score lower bounds:",*[round(float(y),8) for y in (s,l,u,v,a,b)])
def logup(x):
    return ln(x)[1]
def cap(n,p):
    c=1
    while p**c<=n:
        c+=1
    return c
def wild(n,d,gs,loss,limits,ps):
    total=0
    for p,l,t in zip(ps,loss,limits,strict=True):
        j=n*F(8,19)*cap(d,p)+gs*l
        if n==480 and p==3:
            j+=18*F("1.183")
        assert j<t,(p,j,t)
        total+=t*logup(p)
    return total
def cost(d):
    return d*(logup(3)/4+logup(2)/2-F("0.382526"))
b8=wild(60,240,F("1.183"),[12,3],[217,130],[2,3])
c8=wild(24,48,F("1.0455"),[12,12],[74,53],[2,3])
kb=(b8+40*logup(2)+cost(60))/F("0.183")
kc=(c8+24*F("0.337")+logup(2)+cost(24))/F("0.0455")
assert kb<4095*ln(2)[0] and kc<4095*ln(2)[0]
b7=wild(480,1920,8*F("1.183"),[24,10,5],[2451,1531,856],[2,3,7])
c7=wild(48,48,F("1.027"),[20]*3,[142,102,61],[2,3,7])
d7=wild(6,12,F("1.24"),[12]*3,[25,23,20],[2,3,7])
bb=(b7+(30+8*(14+40))*logup(2)+cost(480))/F("0.366")
cc=(c7+42*logup(2)+cost(48))/F("0.027")
dd=24*(d7+4*logup(2)+cost(6))/F("0.231")+42*logup(2)
assert max(bb,cc,dd)<23999*ln(2)[0]
print("Upper bounds in bits (238 B,C then 237 B,C,rational):",
      *[round(float(y/ln(2)[0]),6) for y in (kb,kc,bb,cc,dd)])

# The second minimal signature, (2,4,5).
P=x**2+6*x+25
S=P*(x+1)**4
R=x**3+5*x**2+15*x-5
assert S-256*x==R**2 and S.d()*x-S==5*(x+1)**3*R
assert 16*x**2-25*P==-(3*x+25)**2
assert abs(resultant(P,P.d()))==64 and abs(resultant(P,x+1))==20
assert abs(resultant(R,R.d()))==2**9*5**2
L=25*x*(1-x**2)
D=x**4+3*x**3-6*x**2-3*x+1
E4=x**4-22*x**3-6*x**2+22*x+1
assert L**2+6*L*D+25*D**2==25*(x**2+1)**4 and E4==L+D
assert L.d()*D-L*D.d()==25*(x**2+1)**3
assert abs(resultant(D,D.d()))==4*5**6
assert 32*2**4+256<2**10 and 25*32<2**10
M5=16*L1(E4)**4+256*2*L1(D)**5
assert M5==392351744<2**29
s5=rate(5,1,"2.534",False)
l5=rate(5,1,"1.758",True)
a5=rate(5,2,"1.104",False)
b5=rate(5,2,"0.761",True)
assert (3*s5+l5)/5>F("1.05")
assert 6*a5/5>F("0.780") and 6*b5/5>F("0.325")
# The 2-adic coefficient correction in the product of the six s-values.
b5_cost=0
for prime,h,allow in zip([2,3,5],[24,10,6],[1848,1133,801],strict=True):
    t=360*F(8,19)*cap(1440,prime)+6*F("1.183")*h
    if prime==2:
        t+=8*F("1.183")
    assert t<allow
    b5_cost+=allow*logup(prime)
c5_cost=wild(24,24,F("1.05"),[24]*3,[76,56,46],[2,3,5])
d5_cost=wild(6,12,F("1.106"),[12]*3,[24,21,19],[2,3,5])
bb5=(b5_cost+320*logup(2)+cost(360))/F("0.366")
cc5=(c5_cost+29*logup(2)+cost(24))/F("0.05")
dd5=24*(d5_cost+4*logup(2)+cost(6))/F("0.105")+29*logup(2)
assert max(bb5,cc5,dd5)<32767*ln(2)[0]
assert 480*F(8,19)*5+2*F("1.183")*3<1018<3072*F("0.366")
assert 48*F(8,19)*3+6*F("1.05")<67<3072*F("0.027")
assert 6*F(8,19)*2+6*F("1.24")<13<3072*F("0.105")/24
print("Upper bounds in bits (245 B,C,rational):",
      *[round(float(y/ln(2)[0]),6) for y in (bb5,cc5,dd5)])
print("Common exceptional prime terms passed.")
