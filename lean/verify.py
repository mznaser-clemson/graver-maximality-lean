"""Clean local build using existing compiled mathlib binaries. No downloads."""
import concurrent.futures, hashlib, os, re, subprocess, sys, tempfile
from pathlib import Path
root = Path(__file__).resolve().parent
cache = Path(os.environ.get("LOCALAPPDATA", Path.home())) / "GraverLean"
lean = os.getenv("GRAVER_LEAN", str(cache / "lean-4.19.0-windows/bin/lean.exe") if os.name == "nt" else "lean")
lib = Path(os.getenv("GRAVER_MATHLIB", cache / "mathlib")).resolve()
deps = [p / ".lake/build/lib/lean" for p in [lib, *sorted((lib / ".lake/packages").glob("*"))]]
if not (deps[0] / "Mathlib").is_dir():
    sys.exit("Set GRAVER_MATHLIB to a built mathlib 4.19.0 checkout. See README.md.")
if hasattr(sys.stdout, "reconfigure"): sys.stdout.reconfigure(encoding="utf-8")
def run(*args):
    p = subprocess.run([lean,*args], cwd=root, env=env, stdout=subprocess.PIPE,
                       stderr=subprocess.STDOUT,encoding="utf-8",errors="replace")
    if p.returncode or "uses 'sorry'" in p.stdout or 'PANIC at' in p.stdout: raise RuntimeError(p.stdout)
    return p.stdout.strip()
def build(m):
    out = builddir / (m.replace(".","/")+".olean")
    out.parent.mkdir(exist_ok=True,parents=True)
    return run("-o",out,str(modules[m].relative_to(root)))
def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()
modules = {'.'.join(p.relative_to(root).with_suffix('').parts):p for p in
           [root/"Graver.lean",*sorted((root/"Graver").rglob("*.lean"))]}
files = [*modules.values(), root/"Audit.lean", root/"Replay.lean"]
snapshot = {p:sha(p) for p in files}
imports = {}
for m,f in modules.items():
    source=f.read_text(encoding="utf-8")
    if re.search(r"\b(sorry|admit|unsafe|axiom|native_decide)\b",source):
        sys.exit("Unexpected keyword in "+m)
    imports[m] = set(re.findall(r"^import (Graver\.[\w.]+)",source,re.M))
if imports["Graver"] != set(modules)-{"Graver"}:
    sys.exit("Every module must be explicitly imported in Graver.lean")
tmp=Path(tempfile.gettempdir())/"CodexTaskScratch"
tmp.mkdir(exist_ok=True)
builddir = Path(tempfile.mkdtemp(prefix="graver-check-",dir=tmp))
env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str,[builddir,*deps])))
version=run("--version")
print(version,flush=True)
if "version 4.19.0" not in version: sys.exit("Expected Lean 4.19.0")
head=(lib/".git/HEAD").read_text().strip()
if head.startswith("ref: "):
    head=subprocess.check_output(["git","-C",str(lib),"rev-parse","HEAD"],text=True).strip()
if head!="c44e0c8ee63ca166450922a373c7409c5d26b00b":sys.exit("Unexpected mathlib commit "+head)
print("mathlib",head,flush=True)
print("Build folder",builddir,flush=True)
workers = max(1,int(os.getenv("GRAVER_JOBS","4")))
done=set()
pending=set(modules)
running={}
with concurrent.futures.ThreadPoolExecutor(max_workers=workers) as pool:
    while pending or running:
        ready=sorted(m for m in pending if imports[m]<=done)
        for m in ready[:workers-len(running)]:
            pending.remove(m)
            running[pool.submit(build,m)] = m
        if not running: sys.exit("Import cycle or missing module: "+str(sorted(pending)))
        finished,_ = concurrent.futures.wait(running,return_when=concurrent.futures.FIRST_COMPLETED)
        for future in finished:
            m=running.pop(future)
            output=future.result()
            print("PASS",m,snapshot[modules[m]],flush=True)
            if output: print(output)
            done.add(m)
print(run("Audit.lean"),flush=True)
if "--replay" in sys.argv[1:]:
    print(run("--run","Replay.lean"),flush=True)
    print("PASS Replay.lean",snapshot[root/"Replay.lean"])
if any(sha(p)!=h for p,h in snapshot.items()):sys.exit("Sources changed during build. Retry.")
print("PASS Audit.lean",snapshot[root/"Audit.lean"])
print("Checked Graver.graver, Graver.theorem_2_1 and their dependency axioms.")

