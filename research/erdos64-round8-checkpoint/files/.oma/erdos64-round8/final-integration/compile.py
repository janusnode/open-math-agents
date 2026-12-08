from pathlib import Path
import hashlib,json,os,resource,subprocess,sys,time

HERE=Path(__file__).resolve().parent
REPO=HERE.parents[2]
FAST=REPO/'.oma/erdos64-round6/full-turns/checkpoint-fast-20261207-123750'
LEAN=REPO.parent/'.oma-tools/elan-home/toolchains/leanprover--lean4---v4.33.1/bin/lean'
BASE=json.loads((FAST/'REPLAY.json').read_text())['LEAN_PATH'].split(os.pathsep)[1:]
PATHS=[str(HERE/'build'),str(REPO/'.oma/erdos64-round8/packed/build'),str(REPO/'.oma/erdos64-round8/theory/optimization/build'),str(REPO/'.oma/erdos64-round7/encoding/build'),str(REPO/'.oma/erdos64-round7/timeout/build'),str(FAST/'build'),*BASE]
ENV=dict(os.environ,LEAN_PATH=os.pathsep.join(PATHS))
(HERE/'build').mkdir(exist_ok=True)
NAME=sys.argv[1];LIMIT=int(sys.argv[2]) if len(sys.argv)>2 else 120
SRC=HERE/(NAME+'.lean');OUT=HERE/'build'/(NAME+'.olean');OUT.unlink(missing_ok=True)
COMMAND=[str(LEAN),'-DwarningAsError=true','-R',str(HERE),'-o',str(OUT),str(SRC)]
start=time.monotonic()
try:
 p=subprocess.run(COMMAND,cwd=REPO/'.oma/formal-conjectures',env=ENV,text=True,capture_output=True,timeout=LIMIT)
 log=p.stdout+p.stderr;code=p.returncode;status='passed' if code==0 else 'failed'
except subprocess.TimeoutExpired as e:
 log=''.join(v.decode(errors='replace') if isinstance(v,bytes) else v or '' for v in [e.stdout,e.stderr]);code=None;status='timeout'
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
LOG=HERE/'build'/(NAME+'.log');LOG.write_text(log)
rec={'module':NAME,'status':status,'exit_code':code,'seconds':time.monotonic()-start,'limit':LIMIT,
 'source_sha256':sha(SRC),'log_sha256':sha(LOG),'olean_sha256':sha(OUT) if OUT.exists() else None,
 'command':COMMAND,'cwd':str(REPO/'.oma/formal-conjectures'),'LEAN_PATH':ENV['LEAN_PATH'],'output':log[-12000:]}
rec['peak_rss_bytes']=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss*(1 if sys.platform=='darwin' else 1024)
(HERE/'build'/(NAME+'.json')).write_text(json.dumps(rec,indent=2)+'\n')
print(json.dumps({k:rec[k] for k in ['module','status','exit_code','seconds','source_sha256','output']}),flush=True)
raise SystemExit(code if code is not None else 124)
