"""Rebuild the source-only native checkpoint against the recorded pins.

Existing Lean/Mathlib dependency builds must already be available. No network,
publication, account access, or installation is performed by this script.
"""
from pathlib import Path
import argparse,hashlib,json,os,subprocess,time

root=Path(__file__).resolve().parent
p=argparse.ArgumentParser()
p.add_argument('--formal',required=True,type=Path,help='Pinned Formal Conjectures checkout with built Mathlib dependencies')
p.add_argument('--lean',required=True,type=Path,help='Lean 4.33.1 binary')
p.add_argument('--timeout',type=int,default=3600,help='Per-module bound in seconds')
a=p.parse_args();formal=a.formal.resolve();lean=a.lean.resolve()
assert 'version 4.33.1,' in subprocess.check_output([str(lean),'--version'],text=True)
pin_fc='9097e2f90e66d2f6244209cb1c07f7120d17ec53'
pin_mathlib='0df444a360eaa60ab8c11dca51a86af692955474'
assert subprocess.check_output(['git','-C',str(formal),'rev-parse','HEAD'],text=True).strip()==pin_fc
assert subprocess.check_output(['git','-C',str(formal/'.lake/packages/mathlib'),'rev-parse','HEAD'],text=True).strip()==pin_mathlib
manifest=json.loads((root/'SOURCE-MANIFEST.json').read_text())
build=root/'rebuild';build.mkdir(exist_ok=True)
libraries=sorted((formal/'.lake/packages').glob('*/.lake/build/lib/lean'))
assert (formal/'.lake/packages/mathlib/.lake/build/lib/lean') in libraries
env=dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,[build,*libraries,formal/'.lake/build/lib/lean',lean.parent.parent/'lib/lean'])))
records=[]
for item in manifest['ordered_modules']:
    name=item['module'];source=root/'lean'/(name+'.lean');out=build/(name+'.olean')
    assert hashlib.sha256(source.read_bytes()).hexdigest()==item['sha256']
    out.unlink(missing_ok=True);started=time.monotonic()
    try:
        run=subprocess.run([str(lean),'-DwarningAsError=true','-R',str(root/'lean'),'-o',str(out),str(source)],cwd=formal,env=env,text=True,capture_output=True,timeout=a.timeout)
        log=run.stdout+run.stderr;code=run.returncode;status='passed' if code==0 else 'failed'
    except subprocess.TimeoutExpired as e:
        log=''.join(x.decode(errors='replace') if isinstance(x,bytes) else x or '' for x in [e.stdout,e.stderr]);code=None;status='timeout'
    (build/(name+'.log')).write_text(log)
    record=dict(module=name,status=status,exit_code=code,seconds=time.monotonic()-started,source_sha256=item['sha256'],log_sha256=hashlib.sha256(log.encode()).hexdigest(),output_sha256=hashlib.sha256(out.read_bytes()).hexdigest() if code==0 else None)
    records.append(record)
    (build/'RESULTS.json').write_text(json.dumps(records,indent=2)+'\n')
    print(json.dumps(record),flush=True)
    if code!=0:raise SystemExit(1)
print('All source modules passed strict Lean checks.',flush=True)
