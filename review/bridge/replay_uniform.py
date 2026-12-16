"""Build the FC bridge in a separate directory. Both source trees stay read-only.

Inputs are the output directories of formal/verify.py and replay_bundle.py.
No object files found beside the source files are used. 'module' style
descent files are checked via their aggregate theorems in OpenAIDenseFinal.
The only permitted nonstandard assumptions in the final arithmetic reduction
are the named local native decisions. The common route uses 27 of the 28 in
native-uniform.json, the two-branch route all 28, and the descent route the
common set together with the ramified tenth-power scan in FC.Tenth.runs.
This checks a conditional result. Its parameters are not Lean axioms.
"""
import argparse, json, os, re, shutil, subprocess, time
from pathlib import Path
from replay_bundle import FORMAL, HERE, MANIFEST, PIN, rel, sha, verify

MODULES={"OpenAIDense"+s for s in ["Spec","Descent","Search","Verify","Sound"]}
ARITH={"OpenAIUniform"}
ALLOW=HERE/"native-uniform.json"

def imports(src):
    found=[]
    for line in re.findall(r"(?m)^(?:(?:public|meta|private)\s+)*import\s+(?:all )?([^\n]+)",src):
        for n in line.split("--",1)[0].split():
            if n not in ("Std","Init","Mathlib") and not n.startswith(("Mathlib.","Std.","Lean.")):
                found.append(n)
    return sorted(set(found))

def products(p):
    return {ext:verify.digest(obj) for ext in [".olean",".olean.private",".olean.server",".ir"]
            if (obj:=p.with_suffix(ext)).is_file()}

def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--local",type=Path,required=True)
    ap.add_argument("--port",type=Path,required=True)
    ap.add_argument("--out",type=Path,required=True)
    ap.add_argument("--lean",default="lean")
    ap.add_argument("--packages",type=Path,default=FORMAL/".lake/packages")
    ap.add_argument("--resume",action="store_true")
    ap.add_argument("--plan",action="store_true",help="List missing dependencies without building")
    ap.add_argument("--targets",nargs="+",default=["OpenAIUniform"])
    args=ap.parse_args()
    local,port,out=(x.resolve() for x in [args.local,args.port,args.out])
    if any(x==out or x in out.parents or out in x.parents for x in (local,port,HERE,FORMAL)):
        ap.error("Use independent local, external and bridge output directories")
    def read(p):return json.loads(p.read_text(encoding="utf8"))
    sources=read(MANIFEST)
    if sources['commit']!=PIN:ap.error("Changed upstream revision")
    ext=sources["modules"]
    orig=read(local/"replay.json")
    bundle=read(port/"port-replay.json")
    if bundle["toolchain"]["revision"]!=PIN:ap.error("Wrong port revision")
    lean=shutil.which(args.lean)
    if not lean:ap.error("Lean required")
    paths,info=verify.packages_info(args.packages.resolve())
    info.update(lean=subprocess.check_output([lean,"--version"],encoding="utf8").strip())
    if "version 4.36.0," not in info["lean"]:ap.error(info["lean"])
    for key in ["lean","mathlib_git","manifest_sha256"]:
        if info[key]!=orig["toolchain"][key] or info[key]!=bundle["toolchain"][key]:
            ap.error("Incompatible "+key)
    native=set(read(ALLOW))
    if len(native)!=28 or any("._native.native_decide.ax_" not in a for a in native):
        ap.error("Unexpected native whitelist")
    info.update(allow=verify.digest(ALLOW),pin=PIN,script=verify.digest(Path(__file__)),
                adapter=verify.digest(HERE/"replay_bundle.py"),verifier=verify.digest(FORMAL/"verify.py"))
    todo={}
    order=[]
    form=set()
    oai=set()
    seen=set()
    def scan(n):
        if n in seen:return
        seen.add(n)
        p=rel(n)
        if n in ext:
            deps=ext[n]["needs"]
            oai.add(n)
        elif (FORMAL/p).is_file():
            deps=verify.imported(FORMAL/p)
            form.add(n)
        else:
            if not n.startswith("OpenAI"):raise ValueError("Unexpected module "+n)
            src=(HERE/p).read_text(encoding="utf8")
            if re.search(r"(?m)^\s*(?:axiom|constant|unsafe|opaque)\b|\b(?:admit|sorry|sorryAx|native_decide)\b",src):
                raise ValueError("Review "+n)
            deps=imports(src)
            todo[n]=(src,deps)
        for dep in deps:scan(dep)
        order.append(n)
    for n in args.targets:scan(n)
    if any(t not in todo or t in MODULES for t in args.targets):
        ap.error("Select a bridge theorem file with explicit axiom output")
    missing1=sorted(form-set(orig["modules"]))
    missing2=sorted(oai-set(bundle["modules"]))
    print(json.dumps(dict(local=len(form),upstream=len(oai),bridge=len(todo),
        missing_local=missing1,missing_upstream=len(missing2),first_missing=missing2[:6])),flush=True)
    if args.plan:return
    if missing1 or missing2:ap.error("Complete the prerequisite builds first")
    state=out/"bridge-replay.json"
    if out.exists() and any(out.iterdir()) and not (args.resume and state.is_file()):
        ap.error("Use an empty output directory or --resume with your own prior build")
    logs=out/"logs"
    logs.mkdir(parents=True,exist_ok=True)
    record=read(state) if state.exists() else dict(toolchain=info,modules={},runs=[])
    if record["toolchain"]!=info:ap.error("Changed toolchain or script")
    run=dict(start=verify.now(),targets=args.targets,local=len(form),upstream=len(oai),bridge=len(todo),
        source_map=verify.digest(MANIFEST),compiled=0,reused=0,status="running")
    record["runs"].append(run)
    verify.save(state,record)
    env=os.environ.copy()
    env["LEAN_PATH"]=os.pathsep.join(map(str,[out,local,port]+paths))
    keys={}
    def sign(o):return sha(json.dumps(o,sort_keys=True))
    def check(n):
        p=rel(n)
        if n in form:
            f=orig["modules"][n]
            deps=verify.imported(FORMAL/p)
            if (f["source_sha256"]!=verify.digest(FORMAL/p) or f["returncode"]!=0 or
                f["imports"]!={x:orig["modules"][x]["olean_sha256"] for x in deps} or
                f["olean_sha256"]!=verify.digest((local/p).with_suffix(".olean")) or
                f["log_sha256"]!=verify.digest(local/"logs"/(n+".log"))):
                raise ValueError("Refresh local module "+n)
            keys[n]=sign([f["source_sha256"],f["olean_sha256"],{x:keys[x] for x in deps}])
        elif n in oai:
            f=bundle["modules"][n]
            deps=ext[n]["needs"]
            sig=dict(input=ext[n]["adapted"],deps={x:keys[x] for x in deps})
            if (f["spec"]!=sig or verify.digest(port/p)!=sig["input"] or
                    f["artifacts"]!=products(port/p) or ".olean" not in f["artifacts"] or
                    f["log"]!=verify.digest(port/"logs"/(n+".log"))):
                raise ValueError("Refresh port module "+n)
            keys[n]=sign([sig,f["artifacts"]])
        else:
            src,deps=todo[n]
            f=record["modules"].get(n,{})
            sig=dict(input=sha(src),deps={x:keys[x] for x in deps})
            obj=out/p
            log=logs/(n+".log")
            if (f.get("spec")==sig and obj.is_file() and verify.digest(obj)==sig['input'] and
                f.get("artifacts")==products(obj) and ".olean" in f["artifacts"] and
                log.is_file() and f.get("log")==verify.digest(log)):
                run["reused"]+=1
            else:
                start=time.monotonic()
                obj.write_text(src,encoding="utf8",newline="\n")
                r=subprocess.run([lean,"-j2","-o",str(p.with_suffix(".olean")),str(p)],env=env,cwd=out,
                    stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
                text=r.stdout.decode("utf8",errors="replace").replace("\r\n","\n")
                log.write_text(text,encoding="utf8",newline="\n")
                axes=verify.axioms(text)
                bad={a for vals in axes.values() for a in vals}-verify.ALLOW
                if n in ARITH:
                    bad-=native
                    std=verify.ALLOW
                    red="FC.Thirteen.Red.complete._native.native_decide.ax_1_1"
                    for name in ("FC.strong_common","FC.strong_literature"):
                        if set(axes.get(name,[]))-std != native-{red}:
                            raise ValueError("Unexpected common-route dependency for "+name)
                    for name in ("FC.strong_signed","FC.strong_restricted"):
                        if set(axes.get(name,[]))-std != native:
                            raise ValueError("Unexpected two-branch dependency for "+name)
                    if (set(axes["FC.UniformReduction.family"])|set(axes["FC.UniformReduction.mixed_fifth"]))-std:
                        raise ValueError("Unexpected extra dependency in the composite family")
                if n == "OpenAIReview":
                    red = "FC.Thirteen.Red.complete._native.native_decide.ax_1_1"
                    ram = "FC.Tenth.runs._native.native_decide.ax_1_1"
                    allowed = (native - {red}) | {ram}
                    top = "FC.strong_via_descent"
                    if set(axes.get(top,[])) - verify.ALLOW != allowed:
                        raise ValueError("Unexpected dependency for "+top)
                    for th, vals in axes.items():
                        if th != top and set(vals) - verify.ALLOW:
                            raise ValueError("Unexpected dependency for "+th)
                    bad -= allowed
                for th,vals in axes.items():
                    if th.startswith("FC.CalibratedFamilies.") and set(vals)-verify.ALLOW:
                        bad.update(set(vals)-verify.ALLOW)
                if (r.returncode or bad or "sorryAx" in text or "declaration uses 'sorry'" in text
                    or (not axes and n not in MODULES) or len(axes)!=src.count("#print axioms")
                    or "error:" in text or verify.digest(obj)!=sig["input"]
                    or not obj.with_suffix(".olean").is_file()):
                    print(text[-1600:],flush=True)
                    raise ValueError("Check "+n+" "+repr(bad))
                f=dict(spec=sig,artifacts=products(obj),log=verify.digest(log),axioms=axes,
                       seconds=round(time.monotonic()-start,2),warnings=text.count("warning:"))
                record["modules"][n]=f
                run["compiled"]+=1
                verify.save(state,record)
                print(run['compiled'],n,"elapsed",f["seconds"],"warnings",f["warnings"],flush=True)
            keys[n]=sign([sig,f["artifacts"]])
    try:
        for n in order:check(n)
        for n,(s,_) in todo.items():
            if sha((HERE/rel(n)).read_text(encoding="utf8"))!=sha(s):
                raise ValueError("Bridge source changed during run: "+n)
        run.update(status="passed",keys={n:keys[n] for n in args.targets},
                   final_axioms={n:record["modules"][n]["axioms"] for n in args.targets})
    except BaseException:
        run["status"]="failed"
        raise
    finally:
        run["finished"]=verify.now()
        verify.save(state,record)
        print(json.dumps({k:v for k,v in run.items() if k!="final_axioms"}),flush=True)

if __name__=="__main__":main()
