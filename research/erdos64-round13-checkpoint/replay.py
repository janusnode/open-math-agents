"""Rebuild the proof modules using a local Lean executable and Mathlib project.

Example: python3 replay.py --formal /path/to/formal-conjectures --lean /path/to/lean
Build the dependencies in that project first. The replay uses only its libraries.
If no project is specified, run inside an appropriate 'lake env' with LEAN_PATH set.
Outputs go into a separate build directory. Clean by default. The incremental
option trusts previously generated local files after checking their hashes.
"""
from pathlib import Path
import argparse, concurrent.futures, hashlib, json, os, re, subprocess, sys, time

here=Path(__file__).resolve().parent
src=here/'lean'
p=argparse.ArgumentParser(description=__doc__)
p.add_argument('--formal',type=Path)
p.add_argument('--lean',default='lean')
p.add_argument('--out',type=Path,default=here/'build')
p.add_argument('--jobs',type=int,default=1)
p.add_argument('--memory',type=int,default=8000)
p.add_argument('--incremental',action='store_true')
p.add_argument('targets',nargs='*')
a=p.parse_args()
assert a.jobs>=1
build=a.out.resolve()
build.mkdir(exist_ok=True,parents=True)
version=subprocess.check_output([a.lean,'--version'],text=True).strip()
print(version,flush=True)
assert '4.33.1' in version,version
env=os.environ.copy()
if a.formal:
    formal=a.formal.resolve()
    paths=sorted((formal/'.lake/packages').glob('*/.lake/build/lib/lean'))
    paths.append(formal/'.lake/build/lib/lean')
    assert any((path/'Mathlib').is_dir() for path in paths)
else:
    paths=env['LEAN_PATH'].split(os.pathsep)
env['LEAN_PATH']=os.pathsep.join(map(str,[build,*paths]))
sha=lambda f:hashlib.sha256(f.read_bytes()).hexdigest()
sources={f.stem:f for f in sorted(src.glob('*.lean'))}
deps={}
def visit(n):
    if n in deps:return
    s=sources[n].read_text()
    assert not re.search(r'\b(sorry|axiom|admit|native_decide|unsafe|sorryAx)\b',s),n
    children=[x for x in re.findall(r'^import (\S+)',s,re.M) if x.split('.')[0]!='Mathlib']
    for c in children:visit(c)
    deps[n]=children
for n in a.targets or sources: visit(n)
keys={}
for n,ds in deps.items():
    key=[version,sha(sources[n]),[keys[d] for d in ds]]
    keys[n]=hashlib.sha256(json.dumps(key).encode()).hexdigest()

def check(n):
    obj=build/(n+'.olean'); log=build/(n+'.log'); meta=build/(n+'.json')
    if a.incremental and all(f.exists() for f in [obj,log,meta]):
        old=json.loads(meta.read_text())
        if old['key']==keys[n] and old['object']==sha(obj) and old['log']==sha(log):return 'cached'
    st=time.monotonic()
    original=sha(sources[n])
    cmd=[a.lean,'-j1','-M'+str(a.memory),'-DwarningAsError=true','-R',str(src),'-o',str(obj),str(sources[n])]
    with log.open('w') as f:
        proc=subprocess.Popen(cmd,env=env,stdout=f,stderr=subprocess.STDOUT)
        _,status,usage=os.wait4(proc.pid,0)
        proc.returncode=os.waitstatus_to_exitcode(status)
    elapsed=round(time.monotonic()-st,2)
    text=log.read_text()
    if proc.returncode or 'sorryAx' in text or original!=sha(sources[n]):
        print('FAILED',n,text[-2048:],flush=True)
        return 'failed'
    data=dict(module=n,key=keys[n],source=original,object=sha(obj),log=sha(log),seconds=elapsed,
              peak_bytes=int(usage.ru_maxrss)*(1 if sys.platform=='darwin' else 1024),lean=version)
    meta.write_text(json.dumps(data,indent=2)+'\n')
    print(n,'passed',elapsed,'s',data['peak_bytes']//1048576,'MiB',flush=True)
    return 'passed'
running={}
todo=set(deps)
ok=set()
failed=set()
priority={n:0 for n in todo}
for n in reversed(list(deps)):
    for d in deps[n]:priority[d]=max(priority[d],priority[n]+1)
with concurrent.futures.ThreadPoolExecutor(a.jobs) as pool:
    while todo or running:
        ready=[n for n in todo if all(d in ok for d in deps[n])]
        for n in sorted(ready,key=lambda n:(-priority[n],n))[:a.jobs-len(running)]:
            todo.remove(n)
            running[pool.submit(check,n)]=n
        if not running:break
        for f in concurrent.futures.wait(running,return_when=concurrent.futures.FIRST_COMPLETED)[0]:
            n=running.pop(f)
            (failed if f.result()=='failed' else ok).add(n)
print(len(ok),'of',len(deps),'passed, failures',sorted(failed),'blocked',len(todo))
sys.exit(int(bool(failed or todo)))
