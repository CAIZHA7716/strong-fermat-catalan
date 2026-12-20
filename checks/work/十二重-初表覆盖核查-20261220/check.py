"""Check the existing 12-full prefix against Candidate d G via discrete first differences.
No old generator imports. Does not run the descent or any lattice search."""
from pathlib import Path
from math import isqrt
from struct import Struct
from hashlib import sha256
from collections import Counter
if not __debug__:raise RuntimeError("Run without -O")
store=Path(__file__).resolve().parents[1]/'十三重-三次式统一下降-20261220'
X=138250
assert X**13 < 2**222 <= (X+1)**13
word=Struct('<i')
record=Struct('<hhiii')
def is_valid(a,b,c,t,d):
    u=b*b-a*c
    v=a*t-b*c
    w=c*c-b*t
    return (v*v-4*u*w==4*d and 27*a**4<=256*abs(d) and 3*u*u<=4*abs(d)
            and ((a==0 and b>0 and 0<=c<=b) or (a>0 and 0<=2*b<=a)))
def squarefree():
    ok=bytearray([1])*(X+1)
    ok[0]=0
    for i in range(2,isqrt(X)+1):
        for j in range(i*i,X+1,i*i):ok[j]=0
    return ok
def read(ok):
    for name in ['starts.bin','classes.bin']:
        print(name,sha256((store/name).read_bytes()).hexdigest())
    off=[a for a, in word.iter_unpack((store/'starts.bin').read_bytes()[:4*(X+2)])]
    assert len(off)==X+2 and off[0]==off[1]==0
    raw=(store/'classes.bin').read_bytes()[:off[-1]*16]
    assert len(raw)==off[-1]*16
    seen=set()
    for i in range(1,X+1):
        assert off[i]<=off[i+1]
        for j in range(off[i],off[i+1]):
            v=record.unpack_from(raw,16*j)
            assert v[0]>0 and abs(v[4])==i and ok[i] and is_valid(*v)
            seen.add(v)
    assert len(seen)==off[-1]
    print('prefix',X,len(seen),'sha256',sha256(raw).hexdigest())
    return seen
def crossing(f,t):
    if f(0)>=t:return 0
    r=1
    while f(r)<t:r*=2
    l=r//2
    while r-l>1:
        m=(l+r)//2
        if f(m)>=t:r=m
        else:l=m
    assert f(r-1)<t<=f(r)
    return r
def visit(seen,ok):
    total=Counter()
    a=1
    while 27*a**4<=256*X:
        for b in range(a//2+1):
            # start at either side of b^2/a and stop as soon as 3u^2>4X
            for stepC in (-1,1):
                c=b*b//a+int(stepC==1)
                while 3*(b*b-a*c)**2<=4*X:
                    total['triples']+=1
                    if a%2==1 or b*c%2==0:
                        v0=b*c%2 if a%2 else 0
                        step=2 if a%2 else 1
                        u=b*b-a*c
                        need=max(1,(27*a**4+255)//256,(3*u*u+3)//4)
                        def Q(k):
                            t=v0+step*k
                            return ((a*t-b*c)//2)**2-u*(c*c-b*t)
                        inc=Q(2)-2*Q(1)+Q(0)
                        assert inc==2*(a*step//2)**2>0
                        j=-((Q(1)-Q(0))//inc)
                        assert Q(j-1)>Q(j)<=Q(j+1)
                        for j0,move in ((j-1,-1),(j,1)):
                            def value(i):return Q(j0+i*move)
                            for lo,hi in ((-X,-need),(need,X)):
                                s=crossing(value,lo);end=crossing(value,hi+1)
                                assert 0<=s<=end
                                total['admissible intervals']+=int(s<end)
                                for i in range(s,end):
                                    t=v0+step*(j0+i*move)
                                    d=value(i)
                                    assert lo<=d<=hi
                                    if ok[abs(d)]:
                                        assert is_valid(a,b,c,t,d)
                                        seen.remove((a,b,c,t,d))
                                        total['positive' if d>0 else 'negative']+=1
                    c+=stepC
        a+=1
    assert not seen
    print('first excluded A',a,dict(total))
def zero(ok):
    # Match the two formulas hard-coded in both searches. Each d determines the last coefficient.
    passed=0;extra=[]
    for q in range(1,X+1):
        if not ok[q]:continue
        for d in (q,-q):
            for b,c in ((1,0),(2,1)):
                if b==2 and d%8!=5:continue
                t=d if b==1 else (d+3)//8
                if is_valid(0,b,c,t,d):passed+=1
                else:extra.append(d)
    print('A zero',passed,'extras',sorted(extra))
    assert sorted(extra)==[-11,-3,5]
if __name__=='__main__':
    ok=squarefree()
    pool=read(ok)
    visit(pool,ok)
    zero(ok)
    print('PASS: every Candidate over squarefree 0<|d|<=138250 is included, both signs')
