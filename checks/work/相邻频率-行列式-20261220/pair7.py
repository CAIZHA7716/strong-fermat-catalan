"""Apply joint to 96 and 108. Assumes local estimates in 237-ATG-辅助覆盖 and README."""
from joint import *
def p(m,p,c,e,w=0,i=0):
    return joint(m,p,c,e,w,i)
def C108(m,r,s,arch):
    sig=F(6,7)*sum(m.isolated(F(7,2),F(5,2),w,i) for i,w in enumerate((r,s)))
    def pair(a,k,u,v=0):
        a,k=F(a),F(k)
        d=a/2
        e=d-1-k
        g=(p(m,2,d,e,u)+p(m,2,d,e,v,1))/2
        return -6*(p(m,2,0,(a-2)/6-1-k)+g)
    v7=F(7,2)
    g7=(p(m,2,v7,'1.5','1.251')+p(m,2,v7,'1.5','.372',1))/2
    charges2=[
        8*pair('21/4','7/4','.403')-12*p(m,2,'.5',-1,'.12'),
        8*pair('39/8','13/8','.356')+pair(3,1,'.124')-1,
        9*pair('14/3',1,'.286','.08')-1,
        8*pair('49/8','15/8','.263','.097')-6*p(m,2,0,'-7/6')+7*sig-6*g7-1,
        -54*p(m,2,0,'-7/6')-1]
    def t(h):return -p(m,3,'.5',-F(h))
    charges3=[108*t(1),
        6*t('.5')-6*p(m,3,'1.5','.5')+12*t('5/6')+84*t('13/14')+7*sig-3-3,
        96*t('.5')+6*sig-3-3]
    net=F(arch)+108*m.phi+ max(charges2)*hi(2)+max(charges3)*hi(3)+21*m.delta*hi(7)
    assert max(charges2)>0 and max(charges3)>0
    return sig,net,charges2,charges3

def B96(m,r,s,arch):
    g0,g1=m.isolated(3,2,r,0),m.isolated(3,2,s,1)
    sig=g0+g1
    eps=2*m.delta/7
    assert 0<max(g0,g1)<F('10.5')*m.delta
    def l(h,c=1,w='.268'):return -p(m,2,c,-F(h),w)
    charges2=[
        96*l('.75'),96*l('.625')+3*sig,
        96*l(0)+6*sig,72*l(0)+5*sig,
        84*l('6/7')+12*l(1,'.75','.201')-7-7*eps,
        84*l('6/7')+12*l('5/9',0,0)-7-14*eps]
    def t(h):return -p(m,3,'.5',-F(h))
    extra=3*(m.isolated('1.5','.5','.40',0)+m.isolated('2.5','1.5','.68',1))
    charges3=[
        18*t('.5')+54*t('1.5')+24*t(1),
        18*t('.5')+54*t('1.5')+18*t('7/6')+3*sig-extra-F(3,2),
        24*t('.5')+63*t('10/7')+9*t('14/9')-7*eps]
    def avg(d,e,x,y):return (m.isolated(d,e,x,0)+m.isolated(d,e,y,1))/2
    # 24 and 21 have proportional depths 7/4 and 2, the same total.
    charges7=[21*m.delta-24*avg(F(7,4),F(7,8),'.581','.410'),
              21*m.delta-21*avg(F(17,7),F(9,7),'.854','.585')+F(3,2)*sig,
              F(21,2)*m.delta-F(49,8)*sig]
    net=F(arch)+96*m.phi-sum(lm(-max(row),p) for p,row in zip((2,3,7),(charges2,charges3,charges7)))
    return sig,net,charges2,charges3,eps,charges7

def outputs(name,c):
    print(name,'sigma K',*(round(float(v),8) for v in c[:2]))
    for i in [2,3]:print('at',i,*(round(float(v),7) for v in c[i]))
    if len(c)>5:print('at 7',*(round(float(v),7) for v in c[5]))
def total(C,B):
    x,A=C[:2]
    y,K=B[:2];eps=B[4]
    assert y-1-eps/x>0 and x>1
    return (K+eps*A/x+y*F('.001'))/(y-1-eps/x)
mC=prof('1.166',4,'4.258')
mB=prof('1.40','3.5','4.91')
def run(ac='83.016',ab='93.435'):
    C=C108(mC,'1.533','1.165',ac)
    B=B96(mB,'1.232','.811',ab)
    outputs('C',C)
    outputs('B',B)
    print('threshold',float(total(C,B)))
    return C,B
if __name__=='__main__':
    run('80.575','90.223')
