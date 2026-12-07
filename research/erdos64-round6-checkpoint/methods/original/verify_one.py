"""Fresh official verdict bound to exact immutable source bytes."""
from pathlib import Path
import datetime,hashlib,json,os,subprocess,sys
R=Path(__file__).resolve().parent;S=R/'submission';C=R/'client-snapshot'
name,label=sys.argv[1:3]
assert name.startswith(('reductions/','proofs/')) and name.endswith('.lean') and '/' not in label
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
frozen=json.loads((S/'check-source-manifest.json').read_text());wanted=frozen[name]
assert sha(S/name)==sha(C/name)==wanted
dependencies={p.relative_to(C).as_posix():sha(p) for p in (C/'reductions').glob('*.lean')}
out=S/(label+'-verdict.json');out.unlink(missing_ok=True)
env=os.environ.copy();env['OMA_FC']=str(R.parent/'erdos64-round4/client-snapshot/.oma/formal-conjectures')
started=datetime.datetime.now(datetime.timezone.utc).isoformat()
p=subprocess.run(['bash','tools/check.sh',name,str(out)],cwd=C,env=env,capture_output=True,text=True,timeout=2400)
log=S/(label+'-checker.log');log.write_text(p.stdout+p.stderr)
if p.returncode or not out.exists():print((p.stdout+p.stderr)[-5500:]);raise SystemExit(p.returncode or 1)
v=json.loads(out.read_text())
if v.get('verdict')!='accepted' or v.get('file')!=name or v.get('ok') is not True:
    print(json.dumps(v,indent=2));raise SystemExit(1)
assert sha(S/name)==sha(C/name)==wanted,'Source changed during verification'
assert dependencies=={p.relative_to(C).as_posix():sha(p) for p in (C/'reductions').glob('*.lean')},'Reduction source closure changed during verification'
bp=S/'acceptance-bindings.json';bindings=json.loads(bp.read_text()) if bp.exists() else {}
bindings[name]={'source_sha256':wanted,'verdict':out.name,'verdict_sha256':sha(out),'log_sha256':sha(log),
 'checker_sha256':sha(C/'tools/check.sh'),'checker_manifest_sha256':sha(R/'checker-manifest.json'),
 'checker_returncode':p.returncode,'fresh_output':True,'post_source_hash_verified':True,
 'dependency_source_hashes':dependencies,'prerequisite':v.get('prerequisite'),
 'started_at':started,'finished_at':datetime.datetime.now(datetime.timezone.utc).isoformat()}
bp.write_text(json.dumps(bindings,indent=2)+'\n')
print(json.dumps({'label':label,'verdict':'accepted','source_sha256':wanted,'fresh_output':True}),flush=True)
