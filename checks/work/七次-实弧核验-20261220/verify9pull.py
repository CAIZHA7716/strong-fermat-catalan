"""Same exhaustiveness tests with only the degree-nine base and a looser absolute cap."""
from verify7 import *
def merged(i):
    A=(ROOT/f'arc{i}.jsonl').read_text(encoding='ascii').splitlines()
    edits={}
    for line in (ROOT/f'relaxed{i}.jsonl').read_text(encoding='ascii').splitlines():
        j,ls=json.loads(line)
        assert j not in edits
        edits[j]=ls
    yield json.loads(A[0])
    for line in A[1:]:
        j,ls=json.loads(line)
        yield j,edits.pop(j,ls)
    assert not edits
def main(tags=range(4,11)):
    G=parse()
    t0=perf_counter();total=Counter();Z=set()
    for i,tag,_,_,_,_,_,_,f,C,d,n in gen():
        if i not in tags:continue
        assert f==G[i][0]
        cnt,sol,met=audit(i,f,C,d,n,G[i][1],merged(i),True,95)
        total.update(cnt);total['centers']+=len(met);total['valid']+=len(sol);Z.update(sol)
    print('total',dict(sorted(total.items())))
    print('results',sorted(Z))
    if set(tags)==set(range(4,11)):
        assert Z=={(3,-2,1),(71,-17,2),(2213459,1414,65),(15312283,9262,113),(21063928,-76271,17)}
        print('PASS 7 models, nine-base bounded recovery, five signed rows. Seconds',round(perf_counter()-t0,2))
    return total,Z
if __name__=='__main__':main(list(map(int,sys.argv[1:])) if len(sys.argv)>1 else range(4,11))
