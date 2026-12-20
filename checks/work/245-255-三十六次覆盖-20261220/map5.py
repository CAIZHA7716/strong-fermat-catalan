"""Uniform mark on the (2,5,5) step."""
from pathlib import Path
import sys
base=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(base/'237-ATG-辅助覆盖-20261220'))
from c24 import F,lo,hi,Profile,comb,plus,mul,power,derivative,trim,digits,sub
x=[0,1];z=[1,0,-1]; y=[0,2]
f=[2,1];l=[1,-2];h=[-1,-11,1]
N=mul(z,power(plus(z,mul(2,y)),5));D=mul(y,power(plus(y,mul(-2,z)),5));M=plus(N,D)
k=plus(power(z,2),mul(-11,z,y),mul(-1,y,y))
def check():
    assert M==power(mul([1,0,1],k),2)
    assert plus(mul(f,l),mul(25,x))==mul(-2,h)
    assert plus(power(l,5),mul(x,power(f,5)))==mul([1,0,1],power(h,2))
    g=power(mul(f,[1,2]),5)[::2]
    assert g==[32,2160,12570,12570,2160,32]
    for a in range(1,33):
        for b in range(1,33):
            if 32%a or 32%b:continue
            if not sum(v*F(-a,b)**i for i,v in enumerate(g)):assert a==b
def arch(n):
    d=36
    k=F(d,2)+d*hi(3)/4
    def cdf(t):
        v=[comb(d+1,i)*t**i*(n-t)**(d+1-i) for i in range(d+2)]
        return [sum(v[i+1:]) for i in range(0,d+1,3)]
    a=cdf(0)
    for i in range(n):
        b=cdf(i+1)
        z=[F(y-x,(d+1)*comb(d,3*j)*n**d) for j,(x,y) in enumerate(zip(a,b))]
        k+=hi(max(sum(v*v*w for v,w in zip(row,z)) for row in (N,D,M)))/(2*n)
        a=b
    return k
if __name__=='__main__':
    check()
    print('N D M k',N,D,M,k)
    print(float(arch(48)))
    for p,centers in [(2,[-1,0,1]),(3,[0,1,2]),(5,[0,-2,2])]:
        for u in centers:
            print(p,u,*[digits(w,[-u,1],p) for w in [f,l,h,[1,0,1]]])
