"""Replay the pinned openai/math number theory modules and FC adapters offline.

Pass the 'lean' subdirectory of the pinned openai/math tree as --upstream.
The input checkout remains untouched. --local is formal/verify.py's separate
build directory. --out must be empty on the first run. Use --resume only
on your own checkpoint. The SHA-256 checks are not a sandbox for Lean code.
By default build the imports of the named bridge. --all verifies every pinned
module first. A changed source or imported object invalidates dependent cache
entries. Modules outside a run's scope are not certified by that run.
"""
from pathlib import Path
import argparse, graphlib, hashlib, json, os, re, shutil, subprocess, sys, time

HERE = Path(__file__).resolve().parent
FORMAL = HERE.parent / "formal"
sys.path.insert(0, str(FORMAL))
import verify

MANIFEST = HERE / "number-theory-4.36.json"
PIN = "d8a83e95f2784780115951f4e26343f0de305676"
DEFAULT = "OpenAIWinNeutral"

def sha(s):
    return hashlib.sha256(s.encode("utf8")).hexdigest()

def rel(name):
    if not re.fullmatch(r"[A-Za-z0-9_]+(?:[.][A-Za-z0-9_]+)*", name):
        raise ValueError("Module path " + name)
    return Path(*name.split(".")).with_suffix(".lean")

def adapt(path, spec):
    original = path.read_text(encoding="utf8")
    if sha(original) != spec["original"]:
        raise ValueError("Expected openai/math " + PIN + " source at " + str(path))
    rows = original.splitlines(True)
    for first, last, replacement in reversed(spec["changes"]):
        rows[first:last] = [replacement]
    result = "".join(rows)
    if sha(result) != spec["adapted"]:
        raise ValueError("Adaptation mismatch at " + str(path))
    if re.search(r"(?m)^\s*(?:axiom|constant|unsafe)\b|\b(?:sorryAx|sorry|native_decide)\b",result):
        raise ValueError("Check this module manually " + str(path))
    return result

def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--upstream",type=Path,required=True)
    ap.add_argument("--out",type=Path,required=True)
    ap.add_argument("--local",type=Path,required=True)
    ap.add_argument("--lean",default="lean")
    ap.add_argument("--packages",type=Path,default=FORMAL/".lake/packages")
    ap.add_argument("--resume",action="store_true")
    ap.add_argument("--target",default=DEFAULT)
    ap.add_argument("--all",action="store_true")
    ap.add_argument("--upstream-only",action="store_true")
    args=ap.parse_args()
    paths,info=verify.packages_info(args.packages.resolve())
    lean=shutil.which(args.lean)
    if not lean: ap.error("Need Lean 4.36.0")
    out,local,up=[p.resolve() for p in (args.out,args.local,args.upstream)]
    if out in (local,HERE,FORMAL,up) or up in out.parents or local in out.parents:
        ap.error("Use a separate empty directory as --out")
    manifest=json.loads(MANIFEST.read_text(encoding="utf8"))
    if manifest["commit"]!=PIN: ap.error("Mismatched pin")
    specs=manifest["modules"]
    state=out/"port-replay.json"
    info.update(lean=subprocess.check_output([lean,"--version"],encoding="utf8").strip(),
                revision=PIN,
                script_sha256=verify.digest(Path(__file__)))
    if "version 4.36.0," not in info["lean"]: ap.error(info["lean"])
    if out.exists() and any(out.iterdir()) and not (args.resume and state.exists()):
        ap.error("Use an empty --out, or --resume for a previous run")
    out.mkdir(parents=True,exist_ok=True)
    logs=out/"logs"
    logs.mkdir(exist_ok=True)
    record=(json.loads(state.read_text(encoding="utf8")) if state.exists() else
            {"toolchain":info,"modules":{},"runs":[]})
    if info!=record["toolchain"]: ap.error("Changed toolchain or script")
    run={"started":verify.now(),"source_map":verify.digest(MANIFEST),"all":bool(args.all or args.upstream_only),"target":None if args.upstream_only else args.target,
         "reused":0,"compiled":0,"status":"running"}
    record["runs"].append(run)
    verify.save(state,record)
    env=os.environ.copy()
    env["LEAN_PATH"]=os.pathsep.join(map(str,[out]+paths))
    keys={}
    def compile_one(name,src,needs,bridge=False):
        p=out/rel(name)
        p.parent.mkdir(parents=True,exist_ok=True)
        sig={"input":sha(src),"deps":{n:keys[n] for n in needs}}
        old=record["modules"].get(name,{})
        log=logs/(name+".log")
        def products():
            return {e:verify.digest(o) for e in [".olean",".olean.private",".olean.server",".ir"]
                    if (o:=p.with_suffix(e)).is_file()}
        if (p.is_file() and verify.digest(p)==sig["input"] and log.is_file()
                and old.get("log")==verify.digest(log) and old.get("spec")==sig
                and old.get("artifacts")==products() and ".olean" in old["artifacts"]):
            run["reused"]+=1
        else:
            p.write_text(src,encoding="utf8",newline="\n")
            start=time.monotonic()
            r=subprocess.run([lean,"-j1","-DautoImplicit=false","-o",
                              str(rel(name).with_suffix(".olean")),str(rel(name))],
                              cwd=out,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
            text=r.stdout.decode("utf8",errors="replace").replace("\r\n","\n")
            log.write_text(text,encoding="utf8",newline="\n")
            ax=verify.axioms(text)
            bad={a for aa in ax.values() for a in aa if a not in verify.ALLOW}
            prods=products()
            if (r.returncode or bad or ".olean" not in prods or "sorryAx" in text or
                "declaration uses 'sorry'" in text or sig["input"]!=verify.digest(p) or
                (bridge and (not ax or len(ax)!=src.count("#print axioms")))):
                print(text[-1700:],flush=True)
                raise RuntimeError("Check "+str(log)+" unexpected axioms "+repr(bad))
            record["modules"][name]={"spec":sig,"artifacts":prods,"log":verify.digest(log),
                "axioms":ax,"seconds":round(time.monotonic()-start,2),"warnings":text.count("warning:")}
            run["compiled"]+=1
            if bridge or run["compiled"]%10==1:
                print(run["compiled"],"compiled",name,ax if bridge else "",flush=True)
            verify.save(state,record)
        obj=record["modules"][name]
        keys[name]=sha(json.dumps([sig,obj["artifacts"]],sort_keys=True))
    try:
        sources={n:adapt(up/rel(n),s) for n,s in specs.items()}
        def upstream(n):
            if n not in keys:
                for d in specs[n]["needs"]: upstream(d)
                compile_one(n,sources[n],specs[n]["needs"])
        order=graphlib.TopologicalSorter({n:s["needs"] for n,s in specs.items()})
        topo=list(order.static_order())
        if args.all or args.upstream_only:
            for n in topo: upstream(n)
        if not args.upstream_only:
            local_record=json.loads((local/"replay.json").read_text(encoding="utf8"))
            for k in ("lean","mathlib_git","manifest_sha256"):
                if local_record["toolchain"][k]!=info[k]: raise ValueError("Local build mismatch "+k)
            env["LEAN_PATH"]=os.pathsep.join(map(str,[out,local]+paths))
            def join(n):
                if n in keys:return
                if n in specs: return upstream(n)
                q=rel(n)
                if (FORMAL/q).is_file():
                    mod=local_record["modules"][n]
                    if (verify.digest(FORMAL/q)!=mod["source_sha256"] or
                        verify.digest(local/q.with_suffix(".olean"))!=mod["olean_sha256"]):
                        raise ValueError("Rebuild local module "+n)
                    for d in verify.imported(FORMAL/q): join(d)
                    keys[n]=mod["olean_sha256"]
                    return
                src=(HERE/q).read_text(encoding="utf8")
                if not n.startswith("OpenAI") or re.search(r"\b(?:sorry|admit|axiom|unsafe|native_decide)\b",src):
                    raise ValueError(n)
                ns=sorted(re.findall(r"(?m)^(?:public )?import (?:all )?([\w.]+)",src))
                ns=[d for d in ns if d!="Std" and not d.startswith("Mathlib.")]
                for d in ns:join(d)
                compile_one(n,src,ns,True)
            join(args.target)
            run["result"]=record["modules"][args.target]["axioms"]
        run["checked"]=len(set(record["modules"]).intersection(keys))
        run["upstream_count"]=len(set(specs).intersection(keys))
        run["status"]="passed"
    except BaseException:
        run["status"]="failed"
        raise
    finally:
        run["finished"]=verify.now()
        verify.save(state,record)
        print(json.dumps(run),flush=True)

if __name__=="__main__":main()
