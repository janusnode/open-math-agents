from pathlib import Path
import hashlib,json,os,subprocess,time,sys
HERE=Path(__file__).resolve().parent;WORK=Path('$WORKSPACE');REPO=WORK/'open-math-agents';FORMAL=REPO/'.oma/formal-conjectures';R8=REPO/'.oma/erdos64-round8'
LEAN=WORK/'.oma-tools/elan-home/toolchains/leanprover--lean4---v4.33.1/bin/lean';sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
build=HERE/'build';build.mkdir(exist_ok=True);libraries=sorted((FORMAL/'.lake/packages').glob('*/.lake/build/lib/lean'))
paths=[build,HERE.parent/'build',R8/'packed/build',R8/'assembly/build',REPO/'.oma/erdos64-round7/encoding/build',REPO/'.oma/erdos64-round7/closure',REPO/'.oma/erdos64-round7/timeout',REPO/'.oma/erdos64-round7/initial/lean',REPO/'.oma/erdos64-round6/full-turns/checkpoint-fast-20261207-123750/build',*libraries,FORMAL/'.lake/build/lib/lean',LEAN.parent.parent/'lib/lean']
env=dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,paths)))
records=[]
for n in sys.argv[1:] or ['ArcPrune']:
 source=HERE/(n+'.lean');source_start_sha=sha(source);out=build/(n+'.olean');logpath=build/(n+'.log');out.unlink(missing_ok=True);start=time.monotonic()
 usage=None
 with logpath.open('w') as handle:
  proc=subprocess.Popen([str(LEAN),'-DwarningAsError=true','-R',str(HERE),'-o',str(out),str(source)],cwd=FORMAL,env=env,text=True,stdout=handle,stderr=subprocess.STDOUT)
  (build/(n+'.pid')).write_text(str(proc.pid)+'\n')
  timed_out=False
  while True:
   pid,waitstatus,used=os.wait4(proc.pid,os.WNOHANG)
   if pid:
    usage=used;code=os.waitstatus_to_exitcode(waitstatus);proc.returncode=code;break
   if time.monotonic()-start>1200 and not timed_out:proc.kill();timed_out=True
   time.sleep(.1)
 log=logpath.read_text();status='timeout' if timed_out else ('passed' if code==0 else 'failed')
 if timed_out:code=None
 logpath.write_text(log)
 assert sha(source)==source_start_sha, 'Source changed during compilation'
 rec=dict(module=n,status=status,exit_code=code,seconds=time.monotonic()-start,peak_rss_bytes=int(usage.ru_maxrss)*(1 if sys.platform=='darwin' else 1024),user_seconds=usage.ru_utime,system_seconds=usage.ru_stime,source_bytes=source.stat().st_size,source_sha256=sha(source),log_sha256=sha(logpath),output_sha256=sha(out) if code==0 else None)
 records.append(rec);(build/(n+'.receipt.json')).write_text(json.dumps(rec,indent=2)+'\n');print(json.dumps(rec),flush=True)
 if code!=0:print(log,flush=True);sys.exit(1)
