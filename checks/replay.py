"""Replay named checks on a temporary copy. The default is only a consistency audit."""
import argparse, ast, hashlib, json, os, re, shutil, subprocess, sys, tempfile, zipfile
from pathlib import Path
if not __debug__:raise RuntimeError('use Python with assertions')
base=Path(__file__).resolve().parent
def read(p):return p.read_text(encoding='utf-8-sig')
def digest(p):
    with p.open('rb') as f: return hashlib.file_digest(f,'sha256').hexdigest()
def integrity():
    listing=base/'SHA256SUMS'
    if not listing.is_file():raise FileNotFoundError(listing)
    seen=set()
    for line in read(listing).splitlines():
        h,name=line.split('  ',1)
        p=(base/name).resolve()
        if p in seen or not p.is_relative_to(base) or digest(p)!=h:
            raise ValueError('file mismatch: '+name)
        seen.add(p)
    print('PASS',len(seen),'listed files',flush=True)
def data11(target,zpath):
    if not zpath:raise ValueError('supply --data11 and the separate block ZIP')
    expect=json.loads(read(base/'blocks11.json'))
    assert sorted(map(lambda n:int(n[:-4]),expect))==list(range(1,417))
    assert all(re.fullmatch(r'[1-9]\d{0,2}\.bin',s) for s in expect)
    with zipfile.ZipFile(zpath) as z:
        assert len(z.namelist())==416 and set(z.namelist())==set(expect)
        assert sum(i.file_size for i in z.infolist())==630879669
        for n,h in expect.items():
            p=target/n
            with z.open(n) as src,p.open('xb') as dst:shutil.copyfileobj(src,dst)
            assert digest(p)==h
    print('PASS 416 saved binary tables verified',flush=True)
def lines(s):
    return [r.strip() for r in s.splitlines() if r.strip()]
def normalize(s,tag):
    rows=lines(s)
    if tag in {'arcs/certify','even/build','twelve/sizes','even/repeat','even/sieve','twelve/shells','twelve/cross','eleven/count','eleven/verify_rows','even/end'}:
        keep=[]
        for r in rows:
            if r.startswith(('time ','elapsed ','seconds ')):continue
            if tag=='even/end' and r.startswith('data hashes '):continue # CRLF or LF
            r=re.sub(r' (time|seconds) [0-9.]+$','',r)
            if tag in {'even/repeat','even/sieve'} and not r.startswith(('FINAL','completed')):
                r=re.sub(r' [0-9.]+$','',r)
            keep.append(r)
        return keep
    if tag=='twelve/search':return [r for r in rows if r.startswith(('totals ','answers ','PASS '))]
    if tag=='twelve/alternative':
        return [r.split(' seconds ')[0] for r in rows if r.startswith(('counts ','answers ','PASS ','sha256 '))]
    if tag=='general/audit':
        assert rows[-1]=='All four done' and len(rows)==6
        # Retain the rational data and the first 32 fractional digits.
        return [re.sub(r'(\.\d{32})\d+',r'\1',r) for r in rows]
    return rows
def build(opts,out):
    pmap=json.loads(read(base/'paths.json'))
    if opts.results:opts.results.mkdir(exist_ok=False,parents=True)
    shutil.copytree(base/'work',out/'work')
    for f in ('sixty-check.py','equal-fifths.py','thirteen-sieve-bands.py'):
        shutil.copyfile(base/f,out/f)
    if 'heights' in opts.groups:
        for name in ('cells12.py','paper.tex','lean/applications/TwelveCosts.lean'):
            (out/name).parent.mkdir(exist_ok=True,parents=True)
            shutil.copyfile(base/name,out/name)
    completed=0
    records={}
    def test(k,command,expected=None):
        nonlocal completed
        d=out/pmap[k]
        args=command.split()
        name=Path(args[0])
        tag=k+'/'+name.stem
        if name.suffix=='.py':start=[sys.executable,'-B','-X','utf8']
        elif name.suffix=='.gp':start=[opts.gp,'-fq']
        elif name.suffix=='.ps1':start=[opts.pwsh,'-NoProfile','-File']
        else:raise ValueError(command)
        print('Checking',k,command,flush=True)
        proc=subprocess.run(start+args,cwd=d,stdin=subprocess.DEVNULL,capture_output=True,
            encoding='utf-8',errors='replace',env={**os.environ,'PYTHONUTF8':'1','PYTHONHASHSEED':'0'})
        stdout=proc.stdout
        if opts.results:
            rec=k+'-'+name.stem
            records[rec]=records.get(rec,0)+1
            suffix='' if records[rec]==1 else '-'+str(records[rec])
            (opts.results/(rec+suffix+'.txt')).write_bytes(stdout.encode('utf-8'))
        if proc.returncode or proc.stderr.strip() or '***   ' in stdout:
            raise RuntimeError(stdout[-400:]+'\n'+proc.stderr[-2400:])
        if expected is None:expected=name.stem+'.txt'
        if expected:
            a=normalize(stdout,tag);b=normalize(read(base/pmap[k]/expected),tag)
            if a!=b:
                from difflib import unified_diff
                raise AssertionError(tag+'\n'+'\n'.join(unified_diff(b,a,n=1,lineterm=''))[:1450])
        elif not stdout.strip():raise RuntimeError('no output: '+command)
        completed+=1
        return stdout
    for group in opts.groups:
        if group=='heights':
            test('support','cells12.py')
            test('affine','check.py','checked.txt')
            for f in ('algebra','newton','six','rows','dyadic','rational11','ranges11'):test('audit',f+'.py')
            test('orbit','orbit.py')
            test('twelve','height.py')
            assert json.loads(read(out/pmap['twelve']/'height.json'))==json.loads(read(base/pmap['twelve']/'height.json'))
            test('twelve','check_local.py','local.txt')
            test('eleven','limits.py')
            test('eleven','local.py')
            test('mixed','height.py')
            test('general','uniform.py')
            test('general','endpoints.py')
            test('general','mordell.py')
            test('general','minus_two.py')
            test('general','primitive.py')
        elif group=='small':
            test('four','four27.py')
            test('nine','bounded.py')
            for f in ('bound','rational'):test('five',f+'.py')
            for f in ('rounding','small_local','univariate'):test('quintic',f+'.py')
            test('even','end.py')
            test('mixed','finite.py')
            test('mixed','columns.py')
        elif group=='seven':
            test('seven','curves.py','cross.txt')
            for f in ('t5','planes','radii','syzygy'):test('seven',f+'.py')
            test('charts','faces.py')
            test('arcs','single.py')
            test('arcs','example.py')
            test('arcs','certify.py B just11 0 1000000','just11.txt')
        elif group=='gp':
            test('seven','curves.gp')
            test('seven','quotient.gp')
            test('general','audit.gp')
        elif group in ('project','even'):
            for f in ('planes.py','build.py','sieve.ps1','end.py'):
                test('even',f)
            assert lines(read(out/pmap['even']/'pairs.txt'))==lines(read(base/pmap['even']/'pairs.txt'))
            assert digest(out/pmap['even']/'tables.bin')==digest(base/pmap['even']/'tables.bin')
            if group=='even':test('even','repeat.py')
        elif group=='pre11':
            test('eleven','count.ps1','counts.txt')
            test('eleven','validate.py')
            test('audit','stages.py')
        elif group=='blocks11':
            data11(out/pmap['eleven']/'s11',opts.data11)
            test('eleven','verify_rows.py s11 --verify','verified.txt')
            test('audit','blocks.py')
            test('audit','directions.py')
        elif group=='catalogue':
            test('prefix','check.py','checked.txt')
            test('catalogue','audit.py')
        elif group=='pre12':
            for f in ('sum12','sizes','roots','shells','cross','farey'):test('twelve',f+'.py')
            test('audit','count12.py')
        elif group=='sample':
            # Small prefixes exercise the optional large-search code paths.
            test('eleven','shorter.ps1 -Label example11 -Jobs 2 -Cap 2000',False)
            test('eleven','verify_rows.py example11 --jobs 2',False)
            x=test('eleven','verify_rows.py example11 --verify',False)
            assert 'PASS 2000 ' in x and 'answers a,b,c^11 [(3, -2, 1)] ' in x
            def stats(text,prefix):
                row,=[s[len(prefix):] for s in lines(text) if s.startswith(prefix)]
                return ast.literal_eval(row)
            xi=stats(x,'stats ')
            assert (xi['forms'],xi['lattices'],xi['matches'])==(3278,3221,2)
            for prog,expected_lattices,prefix,key,hits in [('search',66844,'totals ','seeds','match'),
                                                        ('alternative',3451,'counts ','N','matches')]:
                r=test('twelve',prog+'.py --jobs 2 --limit 100',False)
                assert 'answers [(3, -2, 1)] ' in r
                t=stats(r,prefix)
                assert (t[key],t['lattices'],t[hits])==(100,expected_lattices,2), (prog,t)
            print('PASS small prefixes only, no exhaustion claim',flush=True)
        elif group=='full12':
            test('twelve','search.py --jobs 2')
            test('twelve','alternative.py --jobs 2')
        elif group=='full11':
            # New label prevents use of the supplied recorded ledger.
            test('eleven','shorter.ps1 -Label fresh11 -Jobs 2',False)
            def counts(folder):
                lines_=(out/pmap['eleven']/folder/'counts.txt').read_text().splitlines()
                assert len(lines_)==419 and lines_[-1].startswith('total ')
                return sorted(t.split()[:-1] for t in lines_[2:])
            assert counts('fresh11')==counts('s11')
            test('eleven','verify_rows.py fresh11 --jobs 2',False)
            test('eleven','verify_rows.py fresh11 --verify','verified.txt')
        else:raise ValueError(group)
    print('PASS',completed,'programs with the requested scope',flush=True)
def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('groups',nargs='*',metavar='GROUP',help='heights small seven gp pre11 pre12 catalogue blocks11 sample project even full11 full12')
    ap.add_argument('--gp',default='gp')
    ap.add_argument('--pwsh',default='pwsh')
    ap.add_argument('--data11',type=Path)
    ap.add_argument('--results',type=Path,help='new directory for the console outputs')
    args=ap.parse_args()
    integrity()
    subprocess.run([sys.executable,'-B','-X','utf8',str(base/'audit_links.py')],check=True)
    subprocess.run([sys.executable,'-B','-X','utf8',str(base/'examples.py')],check=True)
    if args.groups:
        with tempfile.TemporaryDirectory(prefix='sfc-') as td:build(args,Path(td))
if __name__=='__main__':main()
