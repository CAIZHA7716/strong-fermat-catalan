"""Compile just the included Lean sources, from scratch. No network operations.
Supply a Lean executable, an already built .lake/packages directory and a fresh output path.
Two modules named Audit in different source directories are separate print/check scripts.
"""
import argparse, hashlib, os, re, subprocess, sys
from pathlib import Path
BASE=Path(__file__).resolve().parent
def groups(which,external=()):
    root=BASE/which
    fs=sorted(root.rglob('*.lean'))
    scripts=[p for p in fs if p.name=='Audit.lean']
    sources={}
    for p in fs:
        if p not in scripts:
            if p.stem in sources or p.stem in external:raise ValueError(p)
            sources[p.stem]=p
    seen=set(); order=[]
    def add(p,stack=()):
        if p in seen:return
        if p in stack:raise ValueError(str(p))
        s=p.read_text('utf-8-sig')
        if re.search(r'\b(?:sorry|admit|native_decide|implemented_by|unsafe)\b|^axiom ',s,re.M):
            raise ValueError('review source: '+str(p))
        for name in re.findall(r'^(?:public )?import +([a-zA-Z0-9_.]+)',s,re.M):
            if name in sources:add(sources[name],stack+(p,))
            elif name not in external and name.split('.')[0] not in ('Std','Lean','Init','Mathlib','Batteries','Aesop','Qq'):
                raise ValueError('missing '+name+' from '+p.name)
        seen.add(p)
        order.append(p)
    for p in list(sources.values())+scripts:add(p)
    if len(seen)!=len(fs):raise ArithmeticError
    return [(p,p in scripts) for p in order]
def call(cmd,**kw):
    return subprocess.run(cmd,stdin=subprocess.DEVNULL,stdout=subprocess.PIPE,
                          stderr=subprocess.STDOUT,encoding='utf-8',errors='replace',**kw)
def compile_group(opts,part,libs,version):
    external=set()
    if part=='applications':
        deps=[]
        for group in ('assembly','cubic'):
            source=opts.output.resolve()/group
            deps.append(source)
            prev=groups(group)
            wanted=[version]
            for p,audit in prev:
                name=p.relative_to(BASE).as_posix()
                wanted.append(hashlib.sha256(p.read_bytes()).hexdigest()+' '+name+' OK')
                if not audit:
                    if not (source/(p.stem+'.olean')).is_file():sys.exit('missing build for '+name)
                    external.add(p.stem)
            wanted.append(f'PASS {group} {len(prev)} modules and diagnostic files')
            if (source/'build.txt').read_text(encoding='utf-8').splitlines()!=wanted:
                sys.exit('need matching '+group+' build')
        libs=deps+libs
    order=groups(part,external)
    print(part,len(order),'files',flush=True)
    out=opts.output.resolve()/part
    out.mkdir(parents=True,exist_ok=False)
    env=os.environ.copy()
    env.update({'LEAN_PATH':os.pathsep.join(map(str,[out]+libs)),'TMP':str(out),'TEMP':str(out)})
    index=out/'build.txt'
    with index.open('w',encoding='utf8',newline='\n',buffering=1) as idx:
        print(version,file=idx)
        for i,(p,audit) in enumerate(order,1):
            name=p.relative_to(BASE).as_posix()
            dest=out/(p.stem if not audit else 'Check_'+p.parent.name)
            cmd=[opts.lean,'-j','2']
            if not audit:cmd+=['-o',str(dest.with_suffix('.olean'))]
            cmd+=[p.name]
            print(f'{i:3}/{len(order)} {name}',flush=True)
            r=call(cmd,cwd=p.parent,env=env)
            msg=r.stdout
            dest.with_suffix('.log').write_bytes(msg.encode('utf-8'))
            if r.returncode or re.search('sorryAx|declaration uses .sorry.|^.*: error:',msg,re.M):
                sys.exit(msg[-5000:] or 'lean exit '+str(r.returncode))
            if p.stem=='SieveDone':
                for decl in ('finite','bruin','strong'):
                    line="'SFC5.Sieve."+decl+"' depends on axioms: [propext, Classical.choice, Quot.sound]"
                    if line not in msg:sys.exit('unexpected axiom report for '+decl)
            print(hashlib.sha256(p.read_bytes()).hexdigest(),name,'OK',file=idx)
        print('PASS',part,len(order),'modules and diagnostic files',file=idx)
    print('PASS',part,len(order),flush=True)
def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--lean',default='lean')
    ap.add_argument('--packages',required=True,type=Path)
    ap.add_argument('--output',required=True,type=Path)
    ap.add_argument('--part',choices=['assembly','cubic','applications','all'],default='all')
    opts=ap.parse_args()
    if os.path.dirname(opts.lean):opts.lean=str(Path(opts.lean).resolve())
    version=call([opts.lean,'--version']).stdout.strip()
    if 'version 4.36.0,' not in version:sys.exit('Use Lean 4.36.0')
    libs=sorted(p.resolve() for p in opts.packages.glob('*/.lake/build/lib/lean') if p.is_dir())
    if not any((p/'Mathlib').is_dir() for p in libs):sys.exit('Build mathlib first')
    print(version,flush=True)
    for part in (['assembly','cubic','applications'] if opts.part=='all' else [opts.part]):
        compile_group(opts,part,libs,version)
if __name__=='__main__':main()
