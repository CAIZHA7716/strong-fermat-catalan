"""Output allowed rows indexed by v, with one bit per residue u.
The native search does not know number fields, exponents or target solutions."""
from local import *
from planes import *
from struct import pack
from hashlib import sha256
from time import perf_counter
def roll(x):return int(x[::-1],2)
def binary(q,d):
    L,inf=d
    # Oriented primitive projection. The (0,0) residue is excluded only after taking out the gcd.
    row=[(2**q-2) if inf else 0]
    row.extend(sum(1<<(x*v%q) for x in L) for v in range(1,q))
    return row
def small_plane(t,p,q):
    # Actual pair is d times our projection. Its gcd divides the leading coefficient.
    lead=abs(t.scalar(coords(t,0,0,1)))
    assert lead and lead<=4
    scales=[d for d in range(1,lead+1) if lead%d==0]
    def ok(u,v):
        if u%p==v%p==0:return False
        for d in scales:
            for x in range(q):
                if x%p==d%p==0:continue
                if evaluate(t,u*d,v*d,x)%q:continue
                r,s,_=t.image(coords(t,u*d,v*d,x))
                if p==2 and r%2==0:continue
                if p==3 and (r**3+2*s**3)%3==0:continue
                return True
        return False
    return [sum(1<<u for u in range(q) if ok(u,v)) for v in range(q)]
def patterns(t):
    if t.D=='C':
        yield small_plane(t,2,32)
        yield small_plane(t,3,9)
        for p in primes(359 if t.k==4 else 293):yield binary(p,valid_plane(t,p))
    else:
        for p,j in [(2,5),(3,3),(5,2)]:
            yield [roll(row) for row in necessary(t,p,j)]
        for p in primes(401 if t.k==4 else 241):
            if p>5 and (p-1)%t.k==0:yield binary(p,necessary(t,p))
def packjob(t):
    box=list(t.box())
    if t.D=='C':box.pop(pivot(t))
    u,v=box
    layers=list(patterns(t))
    layers.sort(key=lambda b:sum(x.bit_count() for x in b)/len(b)**2)
    if all(x==0 for x in layers[0]):layers=layers[:1]
    name=t.name().encode('ascii')
    data=pack('<i',len(name))+name+pack('<iii',u,v,len(layers))
    rates=[]
    for row in layers:
        p=len(row)
        rates.append((p,sum(x.bit_count() for x in row)))
        assert p>=3 and all(0<=x<1<<p for x in row)
        data+=pack('<i',p)+b''.join(x.to_bytes((p+7)//8,'little') for x in row)
    print(t.name(),u,v,len(layers),rates[:4],flush=True)
    return data
def generate():
    start=perf_counter()
    ts=list(models())
    data=pack('<i',len(ts))+b''.join(packjob(t) for t in ts)
    Path('tables.bin').write_bytes(data)
    print('tables',len(data),'digest',sha256(data).hexdigest(),'time',round(perf_counter()-start,3),flush=True)
if __name__=='__main__':generate()
