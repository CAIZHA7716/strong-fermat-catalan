"""Check that the printed tables, the inputs, and the reported outputs match.
Only bookkeeping and direct substitutions. No large search is performed here.
"""
from ast import literal_eval as literal
from collections import Counter
from fractions import Fraction as Q
from hashlib import sha256
from math import gcd
from pathlib import Path
import json,re
if not __debug__:raise RuntimeError('assertions must be enabled')
ROOT=Path(__file__).resolve().parent
def load(p):return p.read_text(encoding='utf-8-sig')
paths={k:ROOT/v for k,v in json.loads(load(ROOT/'paths.json')).items()}
paper=load(ROOT/'paper.tex')
def get(k,p):return load(paths[k]/p)
def unique(s,prefix):
    result,=[x[len(prefix):] for x in s.splitlines() if x.startswith(prefix)]
    return result
def table(name,count):
    raw=paper.split(r'\label{tab:'+name+'}')[1].split(r'\midrule')[1].split(r'\bottomrule')[0]
    result=[]
    for r in raw.strip().split(r'\\'):
        if not r.strip():continue
        v=[t.strip() for t in r.split('&')]
        row=[tuple(map(Q,t.replace(r'\,','').split('/'))) for t in v[1:]]
        assert all(len(c)==count for c in row)
        result.append((v[0],row))
    return result
def bounds():
    rr=table('twelve',2)
    assert [y for y,_ in rr]==['0','positive even','13','15','17','19',r'odd $\ge21$']
    b12={}
    for i,(_,row) in zip((0,12,13,15,17,19,21),rr,strict=True):
        for j,x in zip((0,12,13,14,15),row+[row[1]],strict=True):
            b12[i,j]=x
    rr=table('eleven',3)
    b11={}
    for i,(key,row) in enumerate(rr):
        assert key==str(i)
        for j,x in enumerate(row[:2]+row[:1]+row[2:]):b11[i,j]=x
    assert len(b12)==35 and len(b11)==30
    for table_,data in [(b12,get('twelve','height.txt')),(b11,get('eleven','limits.txt'))]:
        actual={}
        for x in data.splitlines()[7:7+len(table_)]:
            i,j,*v=x.split()
            ind=(int(i),int(j))
            assert ind not in actual
            actual[ind]=tuple(map(Q,v[:-2]))
        assert actual==table_
    limits=json.loads(get('twelve','height.json'))
    for (i,j),(h,k) in b12.items():
        b,k2=limits[str(i)][str(j)]
        # Rational enclosure for log(2), proved by the positive series in the paper.
        L=2*sum(Q(1,(2*t+1)*3**(2*t+1)) for t in range(31))
        H=L+Q(9,4*63*3**63)
        assert k2==k and (b-1)*H<h<b*L
    # Match both Lean tables to the exact arithmetic run and printed source.
    apps=ROOT/'lean'/'applications'
    assembly=load(apps/'TwelveAssembly.lean').split('def cutoffOf')[1].split('theorem cutoff_max')[0]
    caps=[tuple(map(int,z)) for z in re.findall(r'\((\d+),(\d+)\)',assembly)]
    plans=load(apps/'TwelveCosts.lean')
    entries=re.findall(r'def entry(\d+) : Plan := ⟨(\d+),(\d+),(\d+),(\[.*?\])⟩',plans)
    instructions=plans.split('def planOf')[1].split('set_option')[0]
    assert list(map(int,re.findall(r'entry(\d+)',instructions)))==list(range(28))
    assert instructions.split('=>')[1].split('\n')[1]==assembly.split('=>')[1].split('\n')[1]
    assert len(caps)==len(entries)==28
    plantext=get('audit','dyadic.txt').splitlines()[1:-1]
    for ix,(entry,log,cap) in enumerate(zip(entries,plantext,caps,strict=True)):
        a,h,f,d,p=entry
        i,j,H,F,D,Qsteps=log.split(' ',5)
        assert int(a)==ix and (h,f,d)==(H,F,D) and literal(p)==literal(Qsteps)
        row,col=(0,12,13,15,17,19,21)[ix//4],(0,12,13,14)[ix%4]
        assert (row,col)==(int(i),int(j))
        z,k=limits[i][j]
        assert b12[row,col]==(int(H),k) and cap==(k,(z+2)//3)
    print('PASS 28 Lean cost schedules, both strict cutoff tables and all rounded steps')
    counts=get('eleven','counts.txt').splitlines()
    cap={}
    for s in counts[1:-1]:
        i,j,x,_,n=map(int,s.split())
        assert x==b11[i,j][1]
        cap[i,j]=n
    assert len(cap)==30 and sum(cap.values())==2588643386
    print('PASS 65 printed height rows, integer cutoffs and 30 first-stage counts')
    return cap
def ledger(cap):
    data=get('eleven','s11/counts.txt').splitlines()
    assert data[0].split()[:4]==['cap','3175000000','maxA','416']
    raw={};pieces=set()
    for s in data[2:-1]:
        if not s.strip():continue
        a,*vs=map(int,s.split()[:-1])
        assert a not in raw and len(vs)==37
        assert vs[0]==sum(vs[7:]) and vs[1]==vs[2]+vs[3]+vs[6]
        raw[a]=vs
        pieces.update((a,i,min(i+3000,vs[6])) for i in range(0,vs[6],3000))
    assert set(raw)==set(range(1,417))
    v=[sum(a) for a in zip(*raw.values())]
    assert v==list(map(int,data[-1].split()[1:-1]))
    assert v[7:]==[cap[k] for k in sorted(cap)]
    seen={};stats=Counter();ans=set();witness=[]
    for s in get('eleven','s11/saved.jsonl').splitlines():
        idx,w,hits,evidence,h=json.loads(s)
        key=tuple(idx)
        assert key in pieces and key not in seen and re.fullmatch('[0-9a-f]{64}',h)
        assert w['forms']==idx[2]-idx[1] and w.get('matches',0)==len(evidence)
        seen[key]=h
        stats['maxX']=max(stats['maxX'],w.pop('maxX',0));stats.update(w)
        ans.update(map(tuple,hits));witness+=evidence
    expected=sha256(''.join(str(k)+seen[k] for k in sorted(seen)).encode()).hexdigest()
    vout=get('eleven','verified.txt')
    assert seen.keys()==pieces and expected==unique(vout,'digest ')
    assert literal(unique(vout,'stats '))==dict(stats)
    assert (len(pieces),stats['forms'],stats['lattices'],stats['matches'])==(10326,30041889,29996565,2)
    assert ans=={(3,-2,1)} and len(witness)==2
    assert {tuple(x[0]) for x in witness}=={(1,0,0,-2),(1,0,0,2)}
    assert 'mod 29 left 0' in get('audit','rational11.txt')
    print('PASS 416 leading coefficients, 10326 block indices and saved digest')
    print('     Block identities use stored hashes. Use the separate data file to rehash all 21-byte rows.')
    return ans
def twelve():
    a=literal(unique(get('twelve','search.txt'),'totals '))
    b=literal(unique(get('twelve','alternative.txt'),'counts '))
    assert (a['C'],a['pairs'],a['local'],a['lattices'],a['match'])==(
        b['N'],b['pairs'],b['local'],b['lattices'],b['matches'])==(4043640,25670829,18350492,37794395,2)
    assert b['fractions']==4036264
    assert sum(literal(unique(get('twelve','shells.txt'),'counts ')).values())==a['C']
    for p in ['search.txt','alternative.txt']:
        assert unique(get('twelve',p),'answers ').startswith('[(3, -2, 1)] ')
    print('PASS both signed twelve-full records and the corrected fraction count')
    return {(3,-2,1)}
def orientation(a,b,z,n):
    N=(1 if z>0 else -1)*abs(z)**n
    assert a>0 and b and z and gcd(b,z)==1 and a*a+b**3==N
    return tuple(sorted([a*a,abs(b)**3,abs(N)]))
def classification():
    # The zero projections in section 8 and the two fifth-power signs
    # use the algebra in the paper. No inference from an empty log is made.
    rows={11:ledger(bounds()),12:twelve()}
    s=get('arcs','just11.txt')
    vals=literal(unique(s,'total '))
    assert (vals['charts'],vals['cubic'],vals['centers'],vals['valid'])==(3142,17982,20,6)
    rows[7]=set(literal(unique(s,'results ')))
    assert len(rows[7])==5 and str(sorted(rows[7])) in get('seven','planes.txt')
    for i in [8,10]:rows[i]=set(literal(unique(get('even','end.txt'),str(i)+' ')))
    assert 'A exact [(1, 1, 0), (4, 1, 1)]' in get('nine','bounded.txt')
    rows[9]={(3,-2,1),(13,7,2)}
    assert set(map(len,rows.values()))=={1,2,3,5}
    got={orientation(*t,n) for n in rows for t in rows[n]}
    assert len(got)==8
    assert '[(3, -1, 122, 11, 3)]' in get('five','rational.txt')
    for a,b,z in [(122,11,3),(7,3,-2)]:
        assert a*a-b**4==z**5 and gcd(b,z)==1
        got.add(tuple(sorted([a*a,b**4,abs(z)**5])))
    for p in ['finite.txt','columns.txt']:
        assert get('mixed',p).strip().splitlines()[-1].startswith('PASS')
    title=paper.split(r'\label{thm:strong}')[1].split(r'\bottomrule')[0]
    rules=re.findall(r'\$(\d+)\^(\d+)\+(\d+)\^(\d+)\$\s*&\s*\$(\d+)\^(\d+)\$',title)
    tuples={(int(x),int(y),int(z),int(i),int(j),int(k)) for x,i,y,j,z,k in rules}
    known=load(ROOT/'lean'/'assembly'/'Classification.lean').split('def known :')[1].split('def ten :')[0]
    formal={tuple(map(int,a.split(','))) for a in re.findall(r'⟨([0-9, ]+)⟩',known)}
    assert tuples==formal and len(tuples)==len(rules)==10
    values=set()
    for x,y,z,i,j,k in tuples:
        assert min(i,j,k)>=2 and min(x,y,z)>0 and gcd(x,y,z)==1
        assert j*k+i*k+i*j<i*j*k and x**i+y**j==z**k
        values.add(tuple(sorted([x**i,y**j,z**k])))
    assert values==got and len(values)==len({x[-1] for x in values})==10
    print('PASS signed recovery with stated analytic rows, 10 distinct equalities, identical to Lean input')
def lean_reports():
    # Check provenance of the saved reports only. This does not invoke Lean.
    root=ROOT/'lean'
    for group,size,ns in [('assembly',54,15),('cubic',105,606),('applications',10,30)]:
        logs=root/'verified'/group
        rows=load(logs/'build.txt').splitlines()
        assert rows[0].startswith('Lean (version 4.36.0,')
        assert rows[-1]==f'PASS {group} {size} modules and diagnostic files'
        listed=set()
        for line in rows[1:-1]:
            h,file,ok=line.split()
            p=root/file
            assert p not in listed and ok=='OK'
            assert h==sha256(p.read_bytes()).hexdigest()
            listed.add(p)
        assert len(listed)==size and listed==set((root/group).rglob('*.lean'))
        found=[]
        for p in logs.glob('*.log'):
            t=load(p)
            assert not any(s in t for s in ('sorryAx',': error:',': warning:'))
            for s in t.splitlines():
                if 'depends on axioms:' not in s:continue
                tag,axioms=s.split(' depends on axioms: ')
                assert axioms.startswith('[') and axioms.endswith(']')
                assert set(axioms[1:-1].split(', ')) <= {'propext','Classical.choice','Quot.sound'}
                found.append(tag)
        assert len(found)==ns
    final=load(root/'verified'/'assembly'/'SieveDone.log')
    signature=final.split('SFC5.Sieve.strong ',1)[1].split(' : FC.Strong',1)[0]
    params=re.findall(r'\(\w+ : ([^)]+)\)',signature)
    assert params==['SFC5.CubicRows','SFC3.Route.Tail','SFC3.Route.Mixed',
                   'SFC3.Route.NoSquare','SFC5.Spectral 1','SFC5.Spectral 2',
                   'SFC5.Joint.Both','SFC5.QuinticLift']
    assert 'SFC5.Sieve.finite : SFC5.Joint.Finite' in final
    for decl in ['finite','bruin','strong']:
        assert "'SFC5.Sieve."+decl+"' depends on axioms: [propext, Classical.choice, Quot.sound]" in final
    apps=root/'verified'/'applications'
    cost=load(apps/'TwelveCosts.log')
    assert "'SFC12.plans' does not depend on any axioms" in cost
    assert 'SFC12.tail_of_costs (est : SFC12.Costs12) (pack : SFC12.Packets12) : SFC3.Route.Tail' in cost
    for file,decl in [('TwelveCosts','strong_of_costs'),('MordellTail','tail_iff_mordell'),
                       ('MinimalTail','tail_iff_reduced'),('OrbitTwelve','Orbit.unbounded'),
                       ('MordellComparisons','Denom.exponent'),('MinusTwo','Denom.MinusTwo.simple')]:
        assert "'SFC12."+decl+"' depends on axioms: [propext, Classical.choice, Quot.sound]" in load(apps/(file+'.log'))
    print('PASS saved Lean indexes (54 + 105 + 10 files), 651 axiom lines, 8 arguments of strong')
    print('PASS conditional tail, equivalences, local order implication and denominator reports')
    print('     For a new Lean compilation use lean/compile.py, not this record check.')
if __name__=='__main__':
    classification()
    lean_reports()
