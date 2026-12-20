from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'2311-ATG-辅助覆盖-20261220'))
from costs import F,Profile,hi,lo,metric,mu,lm
# Pure arithmetic part of the four-point calculation.
m=Profile([(1,F(8,3),2)])
assert m.R==F(5,4) and m.delta==F(1,2)
r=mu(1,F(4,3))/m.R
assert r==F(1,5)
def value(c,e,w,t):
    # Undo the hexagonal fee, use Euclidean log norm.
    w=F(w)
    return m.isolated(c,e,w,0)+w*(metric(0)-t*hi(2)/2)/m.R
a=F('.34868');b=F('.19774');s=2*(a+b)
assert value(4,3,'2.37',0)>4*a and value(4,3,'1.99',1)>4*b
A=3*hi(2)+4*m.phi
def target(i):
    if i==1:return s+4*(F(3,4)-r-F(1,4))
    if i==2:return 2*s
    if i==3:return 3*s-2
    assert i>=4
    return 2*(3*a+2*b)-3+max(0,F(7-i,4))+max(0,F(6-i,4))
def side(i):
    return 4*(max(F(1),2-F(i,4))/2-r)
def fee(i):return F(6,5)+F(max(0,4-i),2)
def three(j):return F(max(0,4-j),2) if j else F(0)
def cutoff(i,j):return (A+fee(i)*hi(2)+three(j)*hi(3))/((s-1)*lo(2))
def bits(i,j):return int(cutoff(i,j))+1
def check():
    print('mass adjacent Phi A',m.R,r,float(m.phi),float(A))
    print('slopes',float(a),float(b),float(s))
    for i in range(1,9):
        assert max(side(i),target(i))<=fee(i)
        print('2',i,'side',float(side(i)),'target',float(target(i)))
    print('i / j',0,1,2,3)
    for i in range(1,5):
        print(i,*[bits(i,j) for j in range(4)],'real',*[round(float(cutoff(i,j)),6) for j in range(4)])
    assert bits(1,1)==61
if __name__=='__main__':check()

