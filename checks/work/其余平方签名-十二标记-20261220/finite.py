"""Small integer checks for the square signatures (2,p,q), p>=4, q>=6.
Standard Python integers. Lists of powers with different exponents are sets
of VALUES. Congruence intersections use Python integers as bit sets.
"""
from math import isqrt,gcd
if not __debug__:raise RuntimeError("Keep assertions enabled")
squares=(64,27,25,49,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97)
cubes=(9,7,13,19,31,37,43,61,67,73,79,97,103,109,127,139,151,157,163,181)
def values(i,h):
    A={1}
    for j in range(i,h):
        x=2
        while x**j<1<<h:A.add(x**j);x+=1
    return sorted(A)
def bases(n,h,first=1,step=1,frac=1):
    A=[];x=first
    while x**n<1<<h:
        r,d=divmod(x**n,frac)
        assert d==0
        A.append(r);x+=step
    return A
def power(y,k):
    if y<=0:return False
    if k==2:return isqrt(y)**2==y
    assert k==3
    l=0;r=1<<((y.bit_length()+2)//3)
    while l+1<r:
        m=(l+r)//2
        if m**3<=y:l=m
        else:r=m
    return l**3==y
def small(A,B,k,u,op):
    # Direct reference on small boxes. op=(i,j) for i*a+j*b.
    return {(a,b) for a in A for b in B if a!=b and gcd(a,b)==1 and
            any((z:=i*a+j*b)>0 and not z%u and power(z//u,k) for i,j in op)}
def masks(A,p,k,u,i,j):
    # A[t] is a polynomial with integral coefficients in t.
    L=len(A)
    residues=[z%p for z in A[:p]]
    assert all(v%p==residues[t%p] for t,v in enumerate(A))
    ok={u*pow(r,k,p)%p for r in range(p)}
    pattern=((1<<(p*((L+p-1)//p)))-1)//((1<<p)-1)
    last=(1<<L)-1
    for b in range(p):
        r=sum(1<<t for t,a in enumerate(residues) if gcd(a,b,p)==1 and (i*a+j*b)%p in ok)
        yield (r*pattern)&last
def cross(name,A,B,k,u=1):
    # Test d+e or |d-e| = u*z^k. For a cube, a negative cube residue is a cube.
    assert k in (2,3) and len(A)>0 and len(B)>0
    op={'split':[(1,1),(1,-1),(-1,1)],'reverse':[(1,-1)],'forward':[(-1,1)],'sum':[(1,1)]}[name]
    if k==3:assert len(op)==3
    if len(A)*len(B)<=8192:
        return len(A),len(B),0,len(A)*len(B),small(A,B,k,u,op)
    good=set();checked=0;probes=0
    for i,j in op[:2] if k==3 else op:
        data=[(p,tuple(masks(A,p,k,u,i,j))) for p in (squares if k==2 else cubes)]
        for b in B:
            probes+=1
            p,z=data[0]
            bits=z[b%p]
            for q,s in data[1:]:
                if not bits:break
                bits&=s[b%q]
            while bits:
                v=bits&-bits;bits-=v
                a=A[v.bit_length()-1]
                t=i*a+j*b
                if k==3 and j<0:t=abs(t)
                checked+=1
                if a==b or t<=0 or t%u or gcd(a,b)>1:continue
                if power(t//u,k):good.add((a,b))
        del data
    # Including d=e would allow a zero base. All legitimate inputs satisfy d != e.
    assert small(A[:48],B[:36],k,u,op)=={(a,b) for a,b in good if a in A[:48] and b in B[:36]}
    return len(A),len(B),probes,checked,good
def gauss(first,last,h,k):
    # N(a+i b^k)<2^h; 0<v<u; count base representatives and powers tested.
    M=1<<h;A=B=0;good=set()
    for u in range(2,1<<((h+2*first-1)//(2*first))):
        if (u*u+1)**first>=M:break
        for v in range(1,u):
            n=u*u+v*v
            if n**first>=M:break
            if n%2==0 or gcd(u,v)>1:continue
            A+=1
            x,y=1,0
            for q in range(1,last+1):
                x,y=u*x-v*y,v*x+u*y
                if q<first:continue
                if x*x+y*y>=M:break
                B+=1
                if not x*y:continue
                if power(abs(x),k) or power(abs(y),k):good.add((u,v,q,x,y))
    print('Gaussian',first,last,h,k,A,B,'survivors',sorted(good)[:10],flush=True)
    assert not good
def main():
    Z=values(6,44)
    v=small(Z,Z,2,1,[(1,1),(1,-1),(-1,1)])
    print('both >=6',len(Z),len(Z)**2,sorted(v)[:10],flush=True)
    assert not v and not power(2,2)
    gauss(6,113,114,2)
    gauss(5,5,77,3)
    # x^2 - t^2 = +/- y^n, t=b^2 with n>=6, or t=c^3 with n=5.
    for k in [2,3]:
        for g in [1,2]:
            a=b=m=t=z=0
            for n in (range(6,59) if k==2 else (5,)):
                L=57 if k==2 else 75
                D=bases(n,L+2*(g-1) if k==2 else L,g,2,g*g)
                E=bases(n,L,1,2)
                if not D or not E:continue
                x,y,h,nc,J=cross('split',D,E,k,3-g)
                a+=x;b+=y;m+=h;t+=nc;z+=x*y
                assert not J,J
            print('split power and g',k,g,'D E boxes masks extracted',a,b,z,m,t,flush=True)
    # Only v=0 or a sum/difference of 1 and 1 can occur at equal coprime bases.
    for name,h,l in [('reverse',77,77),('forward',90,91),('sum',90,91)]:
        A=bases(5,h);B=values(7,l)
        x,y,m,t,J=cross(name,A,B,2)
        print(name,'X Y boxes masks extracted',x,y,x*y,m,t,sorted(J)[:10],flush=True)
        assert not J
    print('PASS')
if __name__=='__main__':main()
