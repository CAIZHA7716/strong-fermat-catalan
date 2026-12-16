"""Verify an extracted paper archive, optionally rebuilding its exact Lean closure.
Only the rebuild needs Lean and compiled Mathlib. No dependencies are downloaded.
"""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT / "bridge"))


def check_files():
    listed = json.loads((ROOT / "SHA256.json").read_text(encoding="utf-8"))
    for name, expected in listed.items():
        path = (ROOT / name).resolve()
        if ROOT not in path.parents or not path.is_file():
            raise ValueError("Missing file " + name)
        if hashlib.sha256(path.read_bytes()).hexdigest() != expected:
            raise ValueError("Changed file " + name)
    print("Files matching the included SHA-256 inventory:", len(listed), flush=True)
    # This checks consistency with the included inventory, not its authenticity.
    from replay_uniform import FORMAL, HERE, MANIFEST, PIN, imports, rel, verify
    from replay_bundle import adapt as adapt_source
    cfg = json.loads((ROOT / "edition.json").read_text(encoding="utf8"))
    upstream = json.loads(MANIFEST.read_text(encoding="utf8"))
    if upstream["commit"] != PIN:
        raise ValueError("Revision mismatch")
    ext = upstream["modules"]
    seen, local, other, bridge = set(), set(), set(), set()

    def scan(n):
        if n in seen:
            return
        seen.add(n)
        path = rel(n)
        if n in ext:
            other.add(n)
            adapt_source(ROOT / "upstream" / path, ext[n])
            deps = ext[n]["needs"]
        elif (FORMAL / path).is_file():
            local.add(n)
            deps = verify.imported(FORMAL / path)
        else:
            bridge.add(n)
            deps = imports((HERE / path).read_text(encoding="utf-8"))
        for x in deps:
            scan(x)
    for n in cfg["targets"]:
        scan(n)
    counts = [len(local), len(other), len(bridge)]
    if counts != cfg["counts"] or other != set(ext):
        raise ValueError("Source closure changed")
    if {p.stem for p in FORMAL.glob("*.lean")} != local:
        raise ValueError("Unexpected local source set")
    print("Lean source closure (local, port, bridge):", *counts, flush=True)
    print("Entry modules:", ", ".join(cfg["targets"]), flush=True)
    evidence = ROOT / "evidence"
    recorded = json.loads((evidence/"theorems.json").read_text(encoding="utf8"))
    for module, report in recorded.items():
        actual = verify.axioms((evidence/(module+".log")).read_text(encoding="utf8"))
        if report != actual:
            raise ValueError("Recorded output changed for "+module)
    std = verify.ALLOW
    native = set(json.loads((HERE/"native-uniform.json").read_text(encoding="utf8")))
    red = "FC.Thirteen.Red.complete._native.native_decide.ax_1_1"
    ram = "FC.Tenth.runs._native.native_decide.ax_1_1"
    common = native - {red}
    checks = [
        ("OpenAIFifth","FCBridge.Dense.mixed", set()),
        ("OpenAIDenseFinal","FCBridge.Dense.short", set()),
        ("OpenAIUniform","FC.strong_common",common),
        ("OpenAIUniform","FC.strong_literature",common),
        ("OpenAIReview","FC.strong_via_descent",common|{ram}),
        ("OpenAIReview","FC.Campana.Inputs.uniform",set()),
        ("OpenAIReview","FC.Campana.Inputs.signed",set())]
    if len(native)!=28 or len(common)!=27 or ram in native:
        raise ValueError("Unexpected native-decision list")
    for module, th, want in checks:
        got = set(recorded[module][th]) - std
        if want != got:
            raise ValueError("Unexpected extra assumptions at "+th)
        print(f"Recorded {th} -- {len(got)} native decisions", flush=True)
    inventory = json.loads((evidence/"module_reports.json").read_text(encoding="utf8"))
    for k, group in (("local",local),("upstream",other),("bridge",bridge)):
        if set(inventory[k]) != group:
            raise ValueError("Wrong evidence closure for "+k)
        for name, entry in inventory[k].items():
            if name in local:
                src = verify.digest(FORMAL / rel(name))
            elif name in other:
                src = ext[name]["adapted"]
            else:
                src = hashlib.sha256((HERE / rel(name)).read_text(encoding="utf8").encode()).hexdigest()
            if src != entry["source"]:
                raise ValueError("Digest mismatch for "+name)
    return cfg


def main():
    a = argparse.ArgumentParser(description=__doc__)
    a.add_argument("--rebuild", action="store_true", help="Run all three Lean stages")
    a.add_argument("--calculations", action="store_true", help="Repeat all arithmetic cross-checks and searches")
    a.add_argument("--check-forms", action="store_true", help="Repeat the independent exact search")
    a.add_argument("--out", type=Path, default=ROOT/"replay")
    a.add_argument("--jobs", type=int, default=1)
    a.add_argument("--resume", action="store_true")
    a.add_argument("--packages", type=Path, default=ROOT/".lake"/"packages")
    a.add_argument("--lean", default="lean")
    args = a.parse_args()
    cfg = check_files()
    if args.calculations:
        subprocess.run([sys.executable, "-B", "-X", "utf8","review_checks.py"], cwd=ROOT, check=True)
    elif args.check_forms:
        import check_powerful_fifth
        import os
        os.chdir(ROOT)
        data = check_powerful_fifth.run()
        prior = json.loads((ROOT / "powerful-fifth.json").read_text(encoding="utf8"))
        if json.loads(json.dumps(data)) != prior:
            raise ValueError("Independent check differs from the included report")
        print("Model check passed:", data["summary"], flush=True)
    if not args.rebuild:
        print("No Lean rebuild requested. Use --rebuild to check the actual proofs.")
        return
    if args.jobs < 1:
        a.error("Use at least one job")
    out = args.out.resolve()
    if out in [ROOT, ROOT/"formal", ROOT/"bridge", ROOT/"upstream"]:
        a.error("Choose a new build directory")
    if out.exists() and any(out.iterdir()) and not args.resume:
        a.error("Use an empty output directory or --resume on your own checkpoint")
    local, port, result = out/"local", out/"port", out/"result"
    opt = ["--lean",args.lean,"--packages",str(args.packages.resolve())]
    if args.resume:
        opt.append("--resume")
    def run(script,*tail):
        cmd = [sys.executable, "-B", "-X", "utf8", script, *opt, *map(str,tail)]
        subprocess.run(cmd, check=True, cwd=ROOT)
    run("formal/verify.py","--out",local,"--jobs",args.jobs)
    run("bridge/replay_bundle.py","--out",port,"--local",local,
        "--upstream","upstream","--upstream-only")
    run("bridge/replay_uniform.py","--out",result,"--local",local,"--port",port,
        "--targets",*cfg["targets"])
    report=json.loads((result/"bridge-replay.json").read_text(encoding="utf8"))
    previous=json.loads((ROOT/"evidence"/"theorems.json").read_text(encoding="utf8"))
    if report["runs"][-1]["status"]!="passed":
        raise ValueError("Unfinished replay")
    for name, wanted in previous.items():
        got=report["modules"][name]["axioms"]
        if {t:sorted(x) for t,x in got.items()} != {t:sorted(x) for t,x in wanted.items()}:
            raise ValueError("Dependency mismatch for "+name)
    inode = json.loads((ROOT/"evidence"/"module_reports.json").read_text(encoding="utf8"))
    def canonical(d):
        return {k:sorted(v) for k,v in d.items()}
    for kind, path in (("local",local/"replay.json"),("upstream",port/"port-replay.json"),
                       ("bridge",result/"bridge-replay.json")):
        rebuilt = json.loads(path.read_text(encoding="utf8"))["modules"]
        for n, entry in inode[kind].items():
            if canonical(entry["axioms"]) != canonical(rebuilt[n]["axioms"]):
                raise ValueError("Reported axiom sets changed at "+n)
    print("Lean replay passed. Inspect the hypotheses in the theorem types at",result/"logs")


if __name__=="__main__":
    main()
