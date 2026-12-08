from pathlib import Path
import hashlib,json,os,resource,subprocess,sys,time
HERE=Path(__file__).resolve().parent;REPO=HERE.parents[2]
ROUND=REPO/'.oma/erdos64-round7';FAST=REPO/'.oma/erdos64-round6/full-turns/checkpoint-fast-20261207-123750'
LEAN=REPO.parent/'.oma-tools/elan-home/toolchains/leanprover--lean4---v4.33.1/bin/lean'
base=json.loads((FAST/'REPLAY.json').read_text())['LEAN_PATH'].split(os.pathsep)[1:]
paths=[str(HERE/'build'),str(REPO/'.oma/erdos64-round8/packed/build'),str(ROUND/'encoding/checkpoint-pooled-20261207-200739/build'),str(ROUND/'initial/chunked/build'),str(ROUND/'timeout/hybrid-api-freeze/build'),str(ROUND/'timeout/build'),str(ROUND/'distance'),str(ROUND/'timeout/frozen-build'),*base]
env=dict(os.environ,LEAN_PATH=os.pathsep.join(paths))
digest=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
(HERE/'build').mkdir(exist_ok=True)
for name in sys.argv[1:]:
 src=HERE/f'{name}.lean';out=HERE/'build'/f'{name}.olean';out.unlink(missing_ok=True)
 command=[str(LEAN),'-DwarningAsError=true','-R',str(HERE),'-o',str(out),str(src)]
 start=time.monotonic();limit=int(os.environ.get('OMA_COMPACT_TIMEOUT','300'))
 try:
  p=subprocess.run(command,cwd=REPO/'.oma/formal-conjectures',env=env,text=True,capture_output=True,timeout=limit)
  log=p.stdout+p.stderr;rc=p.returncode;status='passed' if rc==0 else 'failed'
 except subprocess.TimeoutExpired as e:
  log=''.join(x.decode(errors='replace') if isinstance(x,bytes) else x or '' for x in [e.stdout,e.stderr]);rc=None;status='timeout'
 (HERE/'build'/f'{name}.log').write_text(log)
 rec={'module':name,'status':status,'exit_code':rc,'seconds':time.monotonic()-start,'limit':limit,'source_sha256':digest(src),'log_sha256':hashlib.sha256(log.encode()).hexdigest(),'output_sha256':digest(out) if out.exists() and rc==0 else None,'maxrss_raw':resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss,'command':command,'cwd':str(REPO/'.oma/formal-conjectures'),'LEAN_PATH':paths}
 (HERE/'build'/f'{name}.json').write_text(json.dumps(rec,indent=2)+'\n')
 print(json.dumps({k:v for k,v in rec.items() if k not in ('LEAN_PATH','command')}),flush=True)
 if rc:print(log[-12000:],flush=True)
 if rc!=0:raise SystemExit(rc or 124)
