"""Pure 11 only. The 12-point comparison plus elementary square residues."""
from spectral import Q,Step,metric,hi,lo,show
from math import gcd
from collections import Counter
if not __debug__:raise RuntimeError('enable assertions')
def height():
    q=Step('1.372','3.886','4.26')
    s=Q("1.32255")
    K=Q(729,125)
    assert K>3 and (K-3)**2>8
    A=12*(metric(1)+q.phi)+hi(K)**2/12
    slope=6*q.shortlong('5.5','4.5','2.39','1.816')/11
    inc=6*q.shortlong('.5','.5','.221','.168')
    assert min(slope,inc)>s>1
    d2=[-12*q.at(2,0,-1),-12*q.at(2,0,'-11/6')-2,
        3*s-6*q.shortlong('1.5','-.5','.704',0,2),
        11*s-6*q.shortlong('5.5','3.5','2.264','1.533')]
    d3=[-12*q.at(3,0,-1),
        4*s-3-6*(q.at(0,'.5','-.5','.379')+q.at(0,'1.5','.5','.24',1))]
    show('arch, slope, increment',A,slope,inc)
    show('2: both units, V, U3, U11+',*d2)
    show('3: U unit, U4+',*d3)
    bits=(A+max(d2)*hi(2)+max(d3)*hi(3))/((s-1)*lo(2))
    show('bits',bits)
    assert bits<44
def finish():
    T=1<<44
    assert 15**11<T==16**11
    cnt=Counter()
    targets=[]
    for k,eta in [(1,8),(4,1)]:
        for h,D,E in [(1,1,1),(3,81,1),(3,1,6561)]:
            assert k**3*h**3*eta**2*D**2*E==64*h**11
            for x in range(1,16):
                for y in range(1,16):
                    I,J=eta*D*x**11,E*y**11
                    if not max(I,J)<T:continue
                    cnt['positive magnitudes']+=1
                    if gcd(I,J)!=1 or (k==1 and J%2==0) or (k==4 and I%2==0):continue
                    cnt['coprime parity']+=1
                    for W in [I+J,abs(I-J)]:
                        if W and h*W%3==0:
                            targets.append((h*W//3,k,h,D,x,y))
    print(dict(cnt),'positive integral candidates for R^2',len(targets))
    assert len(targets)==383
    for modulus in [16,9,5,7,11,13,17,29]:
        squares={x*x%modulus for x in range(modulus)}
        targets=[z for z in targets if z[0]%modulus in squares]
        print('mod',modulus,'left',len(targets),targets if len(targets)==1 else '')
    assert not targets
    print('PASS 11 rational-root elimination under stated local inputs')
if __name__=='__main__':
    height()
    finish()
