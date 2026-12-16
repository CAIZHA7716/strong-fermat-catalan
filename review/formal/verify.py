"""Rebuild the local Lean files. No Lake downloads, stale local .olean, or shell.
By default the output must be empty. --resume checks source, imported module
and output digests from a previous local run before reusing a checkpoint.
Use an empty destination for independent verification.
"""
from __future__ import annotations
import argparse
import concurrent.futures as cf
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import time

HERE = Path(__file__).resolve().parent
MATHLIB = "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"
ALLOW = {"propext", "Classical.choice", "Quot.sound"}
def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def now():
    return datetime.now(timezone.utc).isoformat(timespec="seconds")

def save(path, value):
    temp = path.with_suffix(".part")
    temp.write_text(json.dumps(value, ensure_ascii=False, indent=2, sort_keys=True)+"\n", encoding="utf8")
    temp.replace(path)

def imported(path):
    src = path.read_text(encoding="utf8")
    if re.search(r"(?m)^\s*(?:axiom|constant|unsafe|opaque)\b|\b(?:admit|sorry|sorryAx)\b", src):
        raise ValueError(f"Review unproved or unsafe declaration in {path.name}")
    ans = set()
    for row in re.findall(r"(?m)^import[ \t]+([^\r\n]+)$", src):
        for name in row.split("--", 1)[0].split():
            if not name.startswith("Mathlib.") and name != "Std":
                ans.add(name)
    return sorted(ans)

def packages_info(directory):
    math = directory/"mathlib"
    paths = [p/".lake/build/lib/lean" for p in sorted(directory.iterdir()) if p.is_dir()]
    paths = [p for p in paths if p.is_dir()]
    if not (math/".lake/build/lib/lean/Mathlib/Data/Nat/Prime/Basic.olean").is_file():
        raise ValueError("Need Mathlib and its dependencies built for Lean 4.36.0")
    rev = ""
    if (math/".git").exists() and shutil.which("git"):
        rev = subprocess.check_output(["git", "-C", str(math), "rev-parse", "HEAD"],
                                      encoding="utf8").strip()
        if rev != MATHLIB:
            raise ValueError("Unexpected Mathlib revision " + rev)
    else:
        print("Mathlib git metadata unavailable. Verify revision manually:", MATHLIB)
    return paths, {"mathlib_git": rev or "unchecked", "mathlib_expected": MATHLIB,
                   "packages": [p.parents[3].name for p in paths],
                   "manifest_sha256": digest(math/"lake-manifest.json")}

def axioms(log):
    found = {}
    for th, items in re.findall(r"'([^'\n]+)' depends on axioms:\s*\[([^\]]*)\]", log):
        found[th] = [s.strip() for s in items.split(",") if s.strip()]
    return found

def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--packages",type=Path,default=HERE/".lake/packages")
    ap.add_argument("--lean",default="lean")
    ap.add_argument("--out",type=Path,default=HERE/".rebuild")
    ap.add_argument("--jobs",type=int,default=1)
    ap.add_argument("--resume",action="store_true")
    ap.add_argument("--targets",nargs="+",help="Default: every .lean in this directory")
    args=ap.parse_args()
    if args.jobs<1: ap.error("--jobs must be positive")
    lean = shutil.which(args.lean)
    if not lean: ap.error("Set --lean to a Lean 4.36.0 binary")
    version = subprocess.check_output([lean,"--version"],cwd=HERE,encoding="utf8").strip()
    if "version 4.36.0," not in version: ap.error(version)
    paths,info=packages_info(args.packages.resolve())
    info.update(lean=version, runner_sha256=digest(Path(__file__)))
    out=args.out.resolve()
    if out == HERE: ap.error("Use an empty output directory, separate from the sources")
    status=out/"replay.json"
    if out.exists() and any(out.iterdir()) and not (args.resume and status.exists()):
        ap.error("Select an empty --out, or use --resume with your own partial run")
    out.mkdir(parents=True, exist_ok=True)
    logs=out/"logs"
    logs.mkdir(exist_ok=True)
    env=os.environ.copy()
    env["LEAN_PATH"]=os.pathsep.join(map(str,[out]+paths))
    paths_src = {p.stem:p for p in sorted(HERE.glob("*.lean"))}
    graph={}
    def add(name):
        if name not in paths_src: raise ValueError(f"Unknown dependency: {name}")
        if name in graph: return
        graph[name]=imported(paths_src[name])
        for d in graph[name]: add(d)
    for name in (args.targets or paths_src): add(name)
    hashes={name:digest(paths_src[name]) for name in graph}
    if args.resume and status.exists():
        record=json.loads(status.read_text(encoding="utf8"))
        if record["toolchain"] != info: ap.error("Changed toolchain or runner. Use a new empty --out")
    else:
        record={"toolchain":info,"started":now(),"modules":{},"runs":[]}
    mods=record["modules"]
    run={"started":now(),"targets":args.targets or ["all"],"jobs":args.jobs,
         "reused":0,"compiled":0,"status":"running"}
    record["runs"].append(run)
    save(status,record)
    def do(name, spec):
        obj=out/f"{name}.olean"
        start=time.monotonic()
        result=subprocess.run([lean,"-j2","-o",str(obj),name+".lean"],cwd=HERE,env=env,
                              stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        output=result.stdout.decode("utf8",errors="replace").replace("\r\n","\n")
        log=logs/(name+".log")
        log.write_text(output,encoding="utf8")
        ax=axioms(output)
        unknown={a for deps in ax.values() for a in deps
                 if a not in ALLOW and "._native.native_decide.ax_" not in a}
        ok=not (result.returncode or "sorryAx" in output or unknown or not obj.is_file()
                or spec["source_sha256"]!=digest(paths_src[name]))
        if not ok:
            print(output[-1800:],"\nUnexpected assumptions:",unknown,flush=True)
            raise RuntimeError("Failed " +name+", see "+str(log))
        return {**spec,"olean_sha256":digest(obj),"log_sha256":digest(log),
                "seconds":round(time.monotonic()-start,2),"axioms":ax,
                "warnings":output.count("warning:"),"returncode":result.returncode}
    ready=set()
    todo=set(graph)
    active={}
    start=time.monotonic()
    def update(name,mod,reused=False):
        ready.add(name)
        mods[name]=mod
        run["reused" if reused else "compiled"]+=1
        if not reused:
            save(status,record)
            print(f"[{len(ready):2d}/{len(graph)}] {name}  {mod['seconds']:.2f}s  warnings={mod['warnings']}",flush=True)
    try:
        with cf.ThreadPoolExecutor(max_workers=args.jobs) as pool:
            while todo or active:
                batch=[n for n in sorted(todo) if ready.issuperset(graph[n])]
                for n in batch:
                    if len(active)>=args.jobs: break
                    spec={"source_sha256":hashes[n],
                          "imports":{d:mods[d]["olean_sha256"] for d in graph[n]}}
                    todo.remove(n)
                    old=mods.get(n,{})
                    obj=out/f"{n}.olean"
                    log=logs/(n+".log")
                    if (args.resume and all(old.get(k)==v for k,v in spec.items()) and
                        obj.is_file() and old.get("olean_sha256")==digest(obj) and
                        log.is_file() and old.get("log_sha256")==digest(log) and old.get("returncode")==0):
                        update(n,old,True)
                    else:
                        active[pool.submit(do,n,spec)]=n
                if active:
                    done,_=cf.wait(active,return_when=cf.FIRST_COMPLETED)
                    for fut in done: update(active.pop(fut),fut.result())
                elif not batch and todo:
                    raise ValueError("Cyclic imports "+str(todo))
        for n in graph:
            if digest(paths_src[n])!=hashes[n]: raise ValueError(f"Source changed during run: {n}")
        run["status"]="passed"
    finally:
        if run["status"]!="passed": run["status"]="failed"
        run.update(finished=now(), wall_seconds=round(time.monotonic()-start,2))
        save(status,record)
    print(json.dumps(run,ensure_ascii=False))
    return 0

if __name__=="__main__":
    sys.exit(main())
