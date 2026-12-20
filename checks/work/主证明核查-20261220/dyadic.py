from rows import *
from contextlib import redirect_stdout
from io import StringIO
from math import ceil
def rounded(x):return ceil(x*100000)
def plan(h,k,D,A,t,s):
    L=Q(69314,100000)
    U=Q(69315,100000)
    path=[]
    q=0
    while True:
        J=max(1,2**q-1)
        d=rounded(D+E(J))
        assert d>0
        q1=min(((t-1)*h-Q(d,100000))/t,(t-1)*k*L-Q(d,100000))//U
        if q1<=q: break
        assert len(path)<4 and 0<q1<100
        assert t*q1*U < (t-1)*h-Q(d,100000) and q1*U < (t-1)*k*L-Q(d,100000)
        q=q1
        path.append((q,d))
    assert J>=100
    a=rounded(A+EA(J)-s*lo(1-Q(1,J)))
    assert 0<a<3564*h and t*k*L>h+Q(d,100000)
    return int(h),a,d,path
def entries():
    with redirect_stdout(StringIO()):
        t,s,fs=fees(12)
        data=read_caps(12)
    assert (t,s)==(Q('1.31304'),Q('1.03564'))
    rows={}
    for ij,(D,A) in fs.items():
        h,k,_=data[ij]
        entry=plan(h,k,D,A,t,s)
        if ij[1]==15:
            assert rows[ij[0],12]==entry
        else: rows[ij]=entry
    assert len(rows)==28
    return rows
def display():
    rows=entries()
    print('row, column, h, final square cost, final denominator cost, [(next exponent,current cost)]')
    for (i,j),(h,a,d,path) in rows.items():
        print(i,j,h,a,d,path)
    print('PASS all 35 local cases, 28 schedules, maximum length',max(len(x[3]) for x in rows.values()))
if __name__=='__main__':display()
