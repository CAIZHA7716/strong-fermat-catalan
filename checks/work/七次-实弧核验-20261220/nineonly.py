"""A54 and C108 only. Rational replay of the A height and both C estimates."""
from pathlib import Path
import sys
root=Path(__file__).resolve().parent.parent
sys.path.insert(0,str(root/'相邻频率-行列式-20261220'))
from pair7 import *
sys.path.insert(1,str(root/'237-ATG-辅助覆盖-20261220'))
# Import the correct compare script by absolute path without a homonymous helper.
import importlib.util
def at(name,src):
    spec=importlib.util.spec_from_file_location(name,src)
    m=importlib.util.module_from_spec(spec)
    spec.loader.exec_module(m)
    return m
cmp=at('nine_comparisons',root/'237-ATG-辅助覆盖-20261220'/'compare.py')
import nine
from classes7 import cases
RAD=(13500,36300,57600,57600,57600,57600,51400)
if not __debug__:raise RuntimeError()
def prove():
    nine.identities()
    nine.rational_test()
    A,K=cmp.a54()
    assert A>1 and (A*hi(2)+K)<2752*(A-1)
    N,D=nine.forms('C')[:2]
    assert min(nine.row(N,2))==18 and min(nine.row(D,2))==16
    assert min(nine.row(list(map(nine.conj,N)),2))==0
    assert min(nine.row(list(map(nine.conj,D)),2))==2
    assert min(nine.row(D,3))==3
    assert nine.arch('C',72)<F('83.016')
    C=C108(prof('1.153',4,'4.24'),'1.539','1.169','83.016')
    x,k=C[:2]
    assert x>F('1.25002') and k<F('119.026')
    assert 4*(k+hi(2))<42*lo(90000)
    assert (x*hi(2)+k)<2752*(x-1)
    assert 2752<42*95*lo(2)
    outputs('absolute C',C)
    Z=C108(prof('1.42',4,'4.86'),'1.412','1.021','83.016')
    outputs('near C',Z)
    y,t,L,V=Z
    assert y>F(11,9) and 9*(t+hi(2))<84*lo(57600)
    for i,r in enumerate(RAD,4):
        J=t
        if i==4:
            assert cases(4,2,2)[0]==[(2,0)]
            J-=lo(2)*(max(L)-L[2])
        if i==5:
            assert cases(5,3,2)[0]==[(0,1),(0,2)]
            J-=lo(3)*(max(V)-max(V[1:]))
        if i==10:
            assert cases(10,2,2)[0]==[(0,1),(0,2)]
            J-=lo(2)*(max(L)-max(L[3:]))
        assert 9*(J+hi(2))<84*lo(r)
        print('model',i,'radius',r,'K upper',round(float(J),7))
    print('PASS H < 2752, C^5 < 90000^42 max(B,C)^4 and C^11 < radius^84 max(B,C)^9.')
if __name__=='__main__':prove()
