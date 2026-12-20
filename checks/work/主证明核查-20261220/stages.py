"""Checked C# test of the filters shared by the 11 computations.
Only small bounded samples. Retain no new candidate table.
"""
from random import Random
from math import gcd,isqrt
from collections import Counter
from pathlib import Path
import subprocess,shutil
from cubic18 import row,F,H,invariants
if not __debug__:raise RuntimeError('assertions needed')
here=Path(__file__).resolve().parent
X=here.parent/'2311-双覆盖缩界-20261220'
R=list(map(int,(X/'residue.txt').read_text('utf-8-sig').split()))
prices=[(int(w.split()[3])*10**6,int(w.split()[4])) for w in
        (X/'limits.txt').read_text('utf-8-sig').splitlines()[7:37]]
def index(f):
    a,b,c,d=f
    i=R[a%8+8*(b%8)+64*(c%8)+512*(d%8)]
    j=R[4096+a%9+9*(b%9)+81*(c%9)+729*(d%9)]
    return 6*i+j if min(i,j)>=0 else -1
def sample():
    rng=Random(182311)
    upper=3175000000
    for a in range(1,417):
        n=0
        # The range in D is found from |K|, without reading the saved rows.
        for _ in range(100000 if a>=410 else 2300):
            b=rng.randint(0,a//2)
            c=rng.randint(-((65065-b*b)//a),(65065+b*b)//a)
            if a%2==0 and b*c%2:continue
            U=b*b-a*c
            low=max((27*a**4+255)//256,(3*U*U+3)//4,1)
            v=U**3+a*a*(upper-1)
            if v<0:continue
            h=2*isqrt(v)
            t=2*b*U-a*b*c
            left=-((h+t)//(a*a));right=(h-t)//(a*a)
            if left>right:continue
            d=rng.randint(left,right)
            if (a*d-b*c)%2:continue
            f=(a,b,c,d)
            z=invariants(f)[3]//4
            if abs(z)<low:continue
            r=index(f)
            if r<0 or abs(z)>=prices[r][0]:continue
            yield f,z,r,True
            n+=1
            if n>=27:break
    # Force cases where no primitive local direction can exist, or where
    # the modulus is concentrated at 3, and a few extremal aligned columns.
    for d in [1,2,3,4,6,8,9,12,27,2**29,3**19,5**13,10**9,3174999999]:
        for z in (d,-d):yield (0,1,0,z),z,0,False
    for n in [2,3,4,5,6,7,11,15,35,100,200,400]:
        for k in [-2,2,4,6]:
            f=(n,0,0,k*n)
            z=invariants(f)[3]//4
            if 0<z<upper:yield f,z,0,False
def minOK(f,z):
    a,b,c,d=f
    U,V,W,D=invariants(f)
    if z<0:
        if U<=0:return False
        t=V//(2*U)
        return min(H(f,t,1),H(f,t+1,1))>=U
    # Compare the monotone polynomial with the real bound by rational
    # bracketing. Resolve only endpoint equality by its exact radical.
    E=1<<95
    k=isqrt(12*z*E**2//9)
    def diff(w):return (w-U*E)*(2*w+U*E)**2-2*z*a*a*E**3
    if diff(k)>=0:return True
    if diff(k+1)<0:return False
    assert 27*(2*z*a*a+U**3)**2==4*z*(16*z-9*U**2)**2
    return True
def hcheck(f,z,n,k,s,col):
    # Independent bound Q(col) * 2^(k+1) < |z|*n^10 by the exact cubic.
    x,y=col
    if s&1:
        U=H(f,x,y)
        a=abs(z)*n**10
        b=1<<(k+1)
        assert a>abs(U)*b
        if z>0:assert (a-U*b)*(2*a+U*b)**2>2*z*b**3*F(f,x,y)**2
    assert bool(s&2)==all((F(f,x,y)+j*abs(z)**5)%100003 for j in (-1,1))
def check(test,res,stats):
    f,z,r,admitted=test
    a,b,c,d=f
    u,v,w,disc=invariants(f)
    assert disc==4*z and z
    red,code,x,y,h,t,j,k=map(int,res.split())
    N=abs(z);n=N
    while n%3==0:n//=3
    stats['tested']+=1;stats['via_table']+=admitted
    stats['code'+str(code)]+=1
    if admitted:
        assert minOK(f,z)==bool(red)
        stats['real_drop']+=1-red
    if n==1:
        assert code==4
        return
    if gcd(u,w,n)>1:
        assert code==1
        return
    assert code in (0,2,3)
    if code:return
    M=n**5
    assert abs(x*t-y*h)==M
    g=n
    while (p:=gcd(g,u))>1:g//=p
    e=(1,g if g!=n else 0)
    l,r0,m=row(f,z,M,e,(0,1),5)
    assert m==M
    for col,s in [((x,y),j),((h,t),k)]:
        assert (col[0]*l+col[1]*r0)%M==0
        assert F(f,*col)%M==0
        hcheck(f,z,n,prices[r][1],s,col)
    stats['shortcut']+= j==3 or k==3
    stats['negative']+=z<0
    stats['mixed_3']+=n!=abs(z)
    stats['even']+=n%2==0
def main():
    cases=list(sample())
    data=''.join(' '.join(map(str,(*f,z,r)))+'\n' for f,z,r,_ in cases)
    job=subprocess.run([shutil.which('pwsh'),'-NoProfile','-File',str(here/'stages.ps1')],
           cwd=here,text=True,input=data,capture_output=True,encoding='utf-8',errors='replace')
    if job.returncode:raise RuntimeError(job.stderr[-1200:])
    p,q,*out=job.stdout.splitlines()
    assert list(map(int,(p+','+q).split(',')))==R
    print('checked C# /checked+ residues',len(R),'cells agree with the archived table')
    assert len(cases)==len(out)
    stats=Counter()
    for case,res in zip(cases,out):check(case,res,stats)
    assert {f[0] for f,z,r,ok in cases if ok}==set(range(1,417))
    print('all 416 admitted leading coefficients represented')
    print('PASS sampled C# reduction, five substitutions, exact column bounds, both signs',dict(sorted(stats.items())))
if __name__=='__main__':main()
