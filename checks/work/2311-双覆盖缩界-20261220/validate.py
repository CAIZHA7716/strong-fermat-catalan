from itertools import product
from pathlib import Path
from math import gcd
if not __debug__:raise RuntimeError("keep assertions")
def test(old):
    table=list(map(int,Path('residue-old.txt' if old else 'residue.txt').read_text().split()))
    assert len(table)==8**4+9**4
    other=table[8**4:]
    for d,c,b,a in product(range(8),repeat=4):
        u=b*b-a*c;v=a*d-b*c;w=c*c-b*d
        candidates=[]
        if v%2==0:
            z=v*v//4-u*w
            for x,y in product(range(8),repeat=2):
                if not (x%2 or y%2):continue
                F=a*x**3+3*b*x*x*y+3*c*x*y*y+d*y**3
                if F%8 not in (z**5%8,-z**5%8):continue
                B=-u*x*x+v*x*y-w*y*y
                if gcd(B,z,2)>1 or (z**11-B**3)%8 not in (0,1,4):continue
                candidates.append((0 if B%2 else 1 if B%4 else 2) if z%2 else (3 if z%4 else 4))
        assert table[a+8*b+64*c+512*d]==min(candidates,default=-1)
    for d,c,b,a in product(range(9),repeat=4):
        z=((a*d-b*c)**2*7-(b*b-a*c)*(c*c-b*d))%9
        candidates=set()
        if z%3==0:
            if a%3==d%3==0 and gcd(b,c,3)==1:candidates.add(4 if z else 5)
        else:
            for x,y in product(range(-1,2),repeat=2):
                A=a*x**3+3*b*x*x*y+3*c*x*y*y+d*y**3
                if (A-z**5)%9:continue
                # Build a second unimodular column, then read 2K, not a Jacobian.
                t,u=(0,x) if x else (-y,0)
                assert x*u-y*t==1
                B=t*(a*x*x+2*b*x*y+c*y*y)+u*(b*x*x+2*c*x*y+d*y*y)
                C=x*(a*t*t+2*b*t*u+c*u*u)+y*(b*t*t+2*c*t*u+d*u*u)
                D=a*t**3+3*b*t*t*u+3*c*t*u*u+d*u**3
                H=B*B-A*C
                k=2*B*H+A*(A*D-B*C)
                candidates.add((1 if H%3==0 else 0) if k%3 else (2 if k%9 else 3))
        row=other[a+9*b+81*c+729*d]
        assert (row<0)==(not candidates)
        if row>=0:
            assert row in candidates
            prices=[4,3,4,(4 if old else 2),1,1]
            assert prices[row]==max(prices[i] for i in candidates)
    print("PASS", "old" if old else "new", len(table), "residue cells")
def rows(path):
    s=Path(path).read_text(encoding='utf-8-sig').splitlines()
    a,x,b,y,c,z=s[0].split()
    assert (a,b,c)==('raw','classes','admitted')
    R=list(map(int,(x,y,z)))
    p=[list(map(int,line.split())) for line in s[1:-1]]
    assert len(p)==30 and R[1]==sum(r[-2] for r in p) and R[2]==sum(r[-1] for r in p)
    return R,p
def check():
    v,data=rows('baseline.txt')
    w,new=rows('counts.txt')
    print('baseline',v,'new',w,'retained fraction',round(w[-1]/v[-1],8))
    history=Path('../2311-无迹三次式-20261220/full11/count.txt').read_text().splitlines()
    if not history[-1].startswith('total '):return
    column=list(map(int,history[-1].split()[1:-1]))
    assert v[0]==column[1] and v[-1]==column[4]
    print("PASS baseline raw and post-cap counts vs original complete sweep",column[1],column[4])
if __name__=='__main__':
    test(False)
    test(True)
    check()

