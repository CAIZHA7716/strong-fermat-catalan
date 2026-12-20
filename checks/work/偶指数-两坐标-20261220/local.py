from powers import *
def necessary(t,p,b=0):
    # p base prime, mod p^b, applicable to the quadratic cases.
    q=p**max(b,1)
    T={s*t.factor()*pow(x,t.k,q)%q for x in range(q) for s in (-1,1)}
    def ok(x,y):
        if x%p==0 and y%p==0:return False
        a,c=t.image((x,y))
        if t.D=='R':
            if p==2 and (a-c)%2==0:return False
            if p==3 and (a%3==0)!=bool(t.h):return False
            return a%q in T
        if p==2 and (a*c)%2==0:return False
        if p==3 and ((a+c)%3==0)!=bool(t.h):return False
        return (a+c)%q in T
    if b>1:return tuple(''.join('1' if ok(x,y) else '0' for x in range(q)) for y in range(q))
    return tuple(x for x in range(q) if ok(x,1)),ok(1,0)
def frequency(a):
    if len(a)==2 and type(a[1])==bool:return len(a[0])+a[1]
    return sum(s.count('1') for s in a)/len(a)
if __name__=='__main__':
    for t in models():
        if t.D=='C':continue
        print(t.name(),*[round(frequency(necessary(t,p,b))/p**b,4) for p,b in [(2,5),(3,3),(5,2),(7,2)]],*[round(frequency(necessary(t,p))/p,3) for p in primes(60) if (p-1)%t.k==0])
