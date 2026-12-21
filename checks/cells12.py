"""Independent rational lower sums for the numerical part of Table 3.

Accepts the paper's local order bounds and formulas, including the
two adjacent slots and the third at 2, as mathematical inputs. It checks
the two profiles, all 35 unmerged cases and every height step encoded
in TwelveCosts.lean. No import of a project numerical routine.
"""
from fractions import Fraction as Q
from functools import cache
from pathlib import Path
from ast import literal_eval
import re, argparse
if not __debug__:raise RuntimeError('enable assertions')
p=argparse.ArgumentParser()
p.add_argument('--checks',type=Path,default=Path(__file__).resolve().parent)
args=p.parse_args()
checks=args.checks
paper=(checks/'paper.tex').read_text('utf8')
lean=(checks/'lean/applications/TwelveCosts.lean').read_text('utf8')
unit=10**22
def down(x):return Q((x*unit)//1,unit)
def up(x):return -down(-x)
def scaled_log(x):
    # On [1,2] the omitted series is bounded by a geometric series.
    assert 1<=x<=2
    u=(x-1)/(x+1)
    total=0
    t=u
    for j in range(25):
        total+=2*t/(2*j+1)
        t*=u*u
    return down(total),up(total+2*t/(51*(1-u*u)))
lg2=scaled_log(Q(2))
@cache
def log(x):
    x=Q(x)
    assert x>0
    n=x.numerator.bit_length()-x.denominator.bit_length()
    y=x/(Q(2)**n)
    if y<1:y*=2;n-=1
    l,h=scaled_log(y)
    return l+n*lg2[int(n<0)],h+n*lg2[int(n>=0)]
def plog(c,x,upper=True):
    # Outward bound on c*log(x).
    return c*log(x)[int((c>=0)==upper)]
def root(x,n,upper=True):
    x=Q(x)
    assert x>=0
    v=(x*unit**n)//1
    a,b=0,1<<((v.bit_length()+n-1)//n)
    while b>a+1:
        m=(a+b)//2
        if m**n<=v:a=m
        else:b=m
    assert Q(a,unit)**n<=x<Q(b,unit)**n
    return Q(b if upper else a,unit)
def gamma():
    # pi=16 atan(1/5)-4 atan(1/239), by the tangent addition law.
    piL=16*sum(Q((-1)**i,(2*i+1)*5**(2*i+1)) for i in range(8))-Q(4,239)
    # Trapezoid error gives Euler gamma > H_n-log(n)-1/(2n).
    n=1024
    v=sum(Q(1,i) for i in range(1,n+1))-log(n)[1]-Q(1,2*n)+log(2*piL)[0]
    assert v>Q('2.41509')
    return Q('2.41509')
Gamma=gamma()
S0=plog(Q(1,2),2)+plog(-Q(1,4),3)
S1=plog(Q(1,2),2)+plog(Q(1,4),3)
tau=Q('1.31304')
sigma=Q('1.03564')
def fields(order):
    l,h,r=order
    return [(1/b,1/a,w) for a,b,w in [(Q(1),l,1),(l,h,2),(h,r,1)] if b>a]
def mass(order):return sum(t*(b-a) for a,b,t in fields(order))
def phi(order):
    C=Q(0);R=mass(order)
    def F(x,c):return plog(c*x,x) if x else Q(0)
    for a,b,t in fields(order):
        q=Q(t*t,2)
        C+=F(b,q)+F(a,-q)+F(b-a,-q)-(b-a)*q*Gamma
        for c,d,s in fields(order):
            q=Q(t*s,4)
            if b<=c:
                C+=F(d-a,-2*q)+F(c-a,2*q)+F(d-b,2*q)+F(c-b,-2*q)
            C+=F(b+d,q)+F(b+c,-q)+F(a+d,-q)+F(a+c,q)
            for prime,k in ((2,2),(3,3),(2,4)):
                C+=plog(t*s*max(Q(0),min(b,d/k)-max(a,c/k)),prime)
    return C/(2*R)
L=tuple(map(Q,('1.5',4,'4.75')))
A=tuple(map(Q,('1.15',2,5)))
assert mass(L)==Q(275,228) and mass(A)==Q(269,230)
assert phi(L)<-Q('.30302110') and phi(A)<-Q('.26516925')
def layers(z,profile):
    l,h,r=profile
    return int(1<=z<r)+int(l<=z<h)
def joint(prime,k,j,h,c,e,t,extra):
    # Evaluate the given inequalities at rational points. All operations
    # on a fixed pattern are concave in t, including T0 on t>=0.
    p=prime
    r=p*min(t,c)
    s=min(p*t,c)
    v=p*t+c
    w=p*(t+e)
    u=p*t+e
    a=min(2*r,w)
    g={(0,0):0,(0,1):s,(0,2):min(2*s,u),(1,0):r,(1,1):min(v,r+s+1),
       (2,0):a,(1,2):min(v+s,r+2*s+2,r+u+1),
       (2,1):min(r+v,w+s+1,2*r+s+2),
       (2,2):min(2*v,2*r+2*s+4,r+v+s+1+int(p==2),w+2*s+2,a+u+2)}
    val=Q(g[k,j],p)-(k+j)*t/2
    if h:
        assert p==2 and h==1 and k>=1 and j>=1
        third=max(Q(1),min(c,2+4*t))
        if extra:
            assert (k,j)==(1,2) and 2*t<=c and e<=0 and c>=Q(3,2)+e
            third=min(2+4*t,c+1,c+4*t-2*e)
        val+=(third-2*t)/4
    return val
def secant(a,b,f,depth):
    # Integral of a chord against dz/z^2. Concavity supplies the bound
    # even when a breakpoint has not been located exactly.
    x=f(a);y=f(b);m=(a+b)/2
    diff=2*f(m)-x-y
    assert diff>=0
    if diff and depth>0:
        return secant(a,m,f,depth-1)+secant(m,b,f,depth-1)
    slope=(y-x)/(b-a)
    return (x-slope*a)*(1/a-1/b)+plog(slope,b/a,False)
@cache
def G(profile,p,c,e,w='0',long=False):
    c,e,w=map(Q,(c,e,w))
    stop=Q(p) if p else profile[2]
    points={Q(1),stop}
    for a in profile:
        for scale in ((1,p,p*p) if p else (1,)):
            if 1<a/scale<stop:points.add(a/scale)
    if p==2 and w and 1<c/(2*w)<stop:points.add(c/(2*w))
    grid=sorted(points)
    val=-(S1 if long else S0)*w
    for a,b in zip(grid,grid[1:]):
        mid=(a+b)/2
        k=layers(mid,profile)
        if p:
            j=layers(p*mid,profile);h=layers(p*p*mid,profile)
            extra=p==2 and k==1 and j==2 and h==1 and 2*w*b<=c and e<=0 and c>=Q(3,2)+e
            f=lambda x:joint(p,k,j,h,c,e,w*x,extra)
        else:
            assert k in (1,2)
            f=lambda x:min(w*x/2,c-w*x/2) if k==1 else min(w*x,e,2*c-w*x)
        val+=secant(a,b,f,20)
    return val/mass(profile)
def pair(profile,p,c,e,w,v):
    return G(profile,p,c,e,w)+G(profile,p,c,e,v,True)

def costs():
    inc=6*pair(L,0,'.5','.5','.209','.159')
    assert pair(L,0,6,5,'2.470','1.877')>2*tau and inc>tau
    assert G(L,2,0,'-11/6')==-Q(107,330)
    assert G(L,2,0,'-5/3')==-Q(4,15)
    assert G(L,3,'.5',-1)==-Q(421,1650)
    l2zero=min(24*G(L,2,0,'-11/6')+12*G(L,2,'.5',-1,'.210'),2+36*G(L,2,0,'-5/3'))
    l3zero=36*G(L,3,'.5',-1)
    l2pos=[]
    for n,w,v in [(12,'2.440','1.208'),(13,'2.65','1.35'),(14,'2.88','1.55'),(15,'3.05','1.72'),(16,'3.28','1.91')]:
        l2pos.append(24*G(L,2,0,Q(n+2,12)-3)+6*pair(L,2,Q(n,2),Q(n,2)-2,w,v)-tau*n)
    l2pos.append(24*G(L,2,0,'-17/12')+6*pair(L,0,6,4,'2.362','1.610')+5*inc-17*tau)
    l3pos=6+24*G(L,3,'.5','-.75')+6*(G(L,0,3,2,'1.181')+G(L,0,4,3,'1.208',True))-12*tau
    assert min(l2pos)>-Q('6.351') and l3pos>-Q('5.869')
    assert l2zero>-Q('7.92804') and l3zero>-Q('9.18546')
    assert 3*pair(A,0,2,1,'.741','.563')>2*sigma
    assert 3*pair(A,0,2,2,'1.048','.634')>2*sigma
    core=12*G(A,2,0,'-3/2')
    a2zero=min(core+6*G(A,2,1,0,'.274')-2*sigma,
               core+3*pair(A,2,3,2,'1.372','.317')-4*sigma,
               core+3*pair(A,0,5,4,'2.343','1.584')-6*sigma,
               18*G(A,2,0,'-4/3'),18*G(A,2,0,'-2/3'))
    a3zero=min(3+9*(G(A,3,'1/6','-7/6')+G(A,3,'5/6','-1/2')),
               Q(9,2)+9*(G(A,3,'1/6','-7/6')+G(A,3,'7/6','-1/6'))-2*sigma,
               Q(9,2)+6*(G(A,3,'1/2','-1/2')+G(A,3,'3/2','1/2'))
                   +3*(G(A,0,'3/2','1/2','.473')+G(A,0,'5/2','3/2','.771',True))-4*sigma)
    assert a2zero==-Q(1068,269) and a3zero==-Q(6,269)
    assert min(l2pos)>=l2zero and l3pos>=l3zero
    print('PASS slopes, L36 and A18 local minima and contact terms')
    print('Profile upper bounds at Gamma=2.41509',dec(phi(L)),dec(phi(A)))
    for i in [0,12,13,15,17,19,21]:
        for j in [0,12,13,14,15]:
            a2=6*G(A,2,0,0)+12*G(A,2,0,min(0,Q(i+6,12)-(3 if i%2 else 2))) if i else a2zero
            axis=Q(j-3,12)-Q(3,2) if j in (13,14) else Q(-1,2)
            a3=3+6*G(A,3,'.5','-.5')+12*G(A,3,'.5',axis) if j else a3zero
            l2=min(l2pos) if i else l2zero
            l3=l3pos if j else l3zero
            D=36*(S1+phi(L))+plog(1,4)+plog(-l2,2)+plog(-l3,3)
            K=plog(Q(15,2),3)+18*phi(A)+plog(-a2,2)+plog(-a3,3)
            assert a2>=a2zero and a3>=a3zero
            Dprint=D+36*(-Q('.30302110')-phi(L))
            Kprint=K+18*(-Q('.26516925')-phi(A))
            assert Dprint<Q('28.428244') and Kprint<Q('6.243025')
            yield i,j,D,K

@cache
def E(J):
    # cosh(log(y))=(y+1/y)/2, increasing when y>=1.
    y=root(Q(3,2)+root(Q(27*J,4),2),6)
    assert y>=1
    return plog(12,(y+1/y)/2)+plog(-1,J)
@cache
def EA(J):
    v=Q(1,25*J)
    return plog(3,1+root(v,3))+plog(6,1+root(Q(125,27*J),6))+plog(-3,1-4*v)+plog(-sigma,1-Q(1,J))
def dec(x):
    # Print a strict decimal upper enclosure without floating point.
    t=10**12
    i=(x*t)//1+1
    return ('-' if i<0 else '')+str(abs(i)//t)+'.'+str(abs(i)%t).zfill(12)
def steps(h,k,plan,D,K):
    H,last_a,last_d,path=plan
    assert h==H
    q=0
    ell_min=Q('.69314');ell_max=Q('.69315')
    assert ell_min<lg2[0]<lg2[1]<ell_max
    gaps=[]; margins=[]
    for r,d in path:
        spec=Q(d,100000)
        gaps.append(spec-D-E(max(1,2**q-1)))
        assert gaps[-1]>0,(q,d,float(gaps[-1]))
        assert r>q
        margins.extend([(tau-1)*h-spec-tau*r*ell_max,(tau-1)*k*ell_min-spec-r*ell_max])
        q=r
    J=2**q-1
    a=Q(last_a,100000);d=Q(last_d,100000)
    assert J>=100
    gaps.extend([d-D-E(J),a-K-EA(J)])
    margins.extend([(sigma-1)*h-a,tau*k*ell_min-h-d])
    assert min(margins)>0 and min(gaps)>0,(q,float(min(margins)),float(min(gaps)))
    return min(gaps),min(margins)
def main():
    cells=paper.split(r'\label{tab:twelve}',1)[1].split(r'\bottomrule',1)[0]
    pairs=[(int(h),int(k)) for h,k in re.findall(r'(\d+)\s*/\s*(\d+)',cells)]
    assert len(pairs)==28
    assert '$D<28.428244$ and $K_A<6.243025$' in paper
    assert r'd_q &28.75683&22.35894&22.14093' in paper and r'a_{37}=6.35010' in paper
    plans={int(i):literal_eval('('+data+')') for i,data in re.findall(r'def entry(\d+) : Plan := ⟨(.+?)⟩',lean)}
    assert sorted(plans)==list(range(28))
    used=set();margins=[];gaps=[]
    for i,j,D,K in costs():
        index=4*[0,12,13,15,17,19,21].index(i)+[0,12,13,14].index(12 if j==15 else j)
        used.add(index)
        h,k=pairs[index]
        if not index:
            print('First cell, D and K upper bounds',dec(D),dec(K))
            print('Direct upper enclosures d0, d28, d37, a37',*[dec(D+E(max(1,2**q-1))) for q in (0,28,37)],dec(K+EA(2**37-1)))
            # Even the printed intermediate bounds recover all five decimals.
            steps(179,222,plans[0],Q('28.428244'),Q('6.243025'))
            print('PASS first plan directly from D < 28.428244 and K_A < 6.243025')
            # An alternative with intentionally weaker constants.
            steps(179,222,(179,635100,2214100,[(28,2875700),(37,2235900)]),Q('28.42826'),Q('6.24304'))
            print('PASS from D < 28.42826 and K_A < 6.24304 using 28.757, 22.359, 22.141, 6.351')
        u,v=steps(h,k,plans[index],D,K)
        margins.append(v);gaps.append(u)
        print('case',i,j,'entry',index,'H,k',h,k,'cost upper bounds',dec(D),dec(K))
    assert len(margins)==35 and used==set(range(28))
    print('PASS 35 unmerged cases, 28 implemented plans, all intermediate and final inequalities')
    print('Smallest rounding slack at least', (min(gaps)*10**15)//1,'* 10^-15')
    print('Smallest integer-plan comparison slack at least',(min(margins)*10**12)//1,'* 10^-12')
    print('This checks numerical consequences only. Local hypotheses and packet recovery are separate.')
if __name__=='__main__':main()

