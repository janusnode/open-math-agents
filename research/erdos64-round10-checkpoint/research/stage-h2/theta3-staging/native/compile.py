"""Strict bounded native checks; unchanged source, 600seconds and13.5GB RSS guard."""
from pathlib import Path
import hashlib,json,os,signal,subprocess,sys,time
R=Path(__file__).resolve().parent;REPO=R.parents[4];WORK=REPO.parent
FC=REPO/'.oma/formal-conjectures';LEAN=WORK/'.oma-tools/elan-home/toolchains/leanprover--lean4---v4.33.1/bin/lean'
B=R/'build';B.mkdir(exist_ok=True);sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
libs=sorted((FC/'.lake/packages').glob('*/.lake/build/lib/lean'))
paths=[B,REPO/'.oma/erdos64-round10/stage-h2/bridge-research/first-turn/build',REPO/'.oma/erdos64-round10/stage-h2/bridge-research/build',REPO/'.oma/erdos64-round10/stage-h2/build',R.parent/'build',R.parent.parent/'build',REPO/'.oma/erdos64-round10/covered-theta3/build',REPO/'.oma/erdos64-round9/theta3/build',REPO/'.oma/erdos64-round10/local-audit/implementation/build',REPO/'.oma/erdos64-round9/theta3/odd-contacts/build',REPO/'.oma/erdos64-round9/old-or-fresh/build',REPO/'.oma/erdos64-round9/theta5-missing/build',REPO/'.oma/erdos64-round9/odd-witness/leaf/build',REPO/'.oma/erdos64-round9/odd-witness/build',REPO/'.oma/erdos64-round9/turn-bridge/incidence/build',REPO/'.oma/erdos64-round6/theta3/fresh-triple-replay-20261207-112729',*libs,FC/'.lake/build/lib/lean',LEAN.parent.parent/'lib/lean']
env=dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,paths)))
limit=7_500_000_000
for name in sys.argv[1:] or ['StageH2Common']:
    src=R/(name+'.lean');before=sha(src);olean=B/(name+'.olean');log=B/(name+'.log');recfile=B/(name+'.receipt.json')
    if log.exists():
        hist=B/'history';hist.mkdir(exist_ok=True);stamp=str(time.time_ns());(hist/(name+'-'+stamp+'.log')).write_bytes(log.read_bytes())
        if recfile.exists():(hist/(name+'-'+stamp+'.receipt.json')).write_bytes(recfile.read_bytes())
    olean.unlink(missing_ok=True);start=time.monotonic();reason=None;sampled=0;lastsample=-1
    with log.open('w') as handle:
        proc=subprocess.Popen([str(LEAN),'-DwarningAsError=true','-R',str(R),'-o',str(olean),str(src)],cwd=FC,env=env,stdout=handle,stderr=subprocess.STDOUT,start_new_session=True)
        (B/(name+'.pid')).write_text(str(proc.pid)+'\n')
        while True:
            pid,status,usage=os.wait4(proc.pid,os.WNOHANG)
            if pid:code=os.waitstatus_to_exitcode(status);proc.returncode=code;break
            elapsed=time.monotonic()-start
            if elapsed-lastsample>=.5:
                sample=subprocess.run(['/bin/ps','-o','rss=','-p',str(proc.pid)],capture_output=True,text=True,timeout=3)
                if sample.returncode==0 and sample.stdout.strip():
                    sampled=max(sampled,int(sample.stdout.strip())*1024)
                    if sampled>limit and reason is None:reason='rss_guard';os.killpg(proc.pid,signal.SIGKILL)
                elif 'not permitted' in sample.stderr.lower() and reason is None:
                    reason='resource_monitor_permission';os.killpg(proc.pid,signal.SIGKILL)
                lastsample=elapsed
            if elapsed>600 and reason is None:reason='timeout';os.killpg(proc.pid,signal.SIGKILL)
            time.sleep(.1)
    assert sha(src)==before,'Source changed during compilation'
    peak_rss=int(usage.ru_maxrss)*(1 if sys.platform=='darwin' else 1024)
    if peak_rss>limit and reason is None:reason='rss_guard_observed_at_exit'
    rec=dict(module=name,status=reason or ('passed' if code==0 else 'failed'),exit_code=code,seconds=time.monotonic()-start,source_bytes=src.stat().st_size,source_sha256=before,peak_rss_bytes=peak_rss,max_sampled_rss_bytes=sampled,rss_guard_bytes=limit,output_sha256=sha(olean) if code==0 else None,log_sha256=sha(log),LEAN_PATH=env['LEAN_PATH'])
    recfile.write_text(json.dumps(rec,indent=2)+'\n');print(json.dumps({k:v for k,v in rec.items() if k!='LEAN_PATH'}),flush=True)
    if code or reason:print(log.read_text(),flush=True);raise SystemExit(1)
