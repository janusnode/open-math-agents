# Adapted from the round9 turn-bridge bounded strict compiler driver.
from pathlib import Path
import hashlib,json,os,subprocess,time,sys
HERE=Path(__file__).resolve().parent
WORK=Path('<WORKSPACE>')
REPO=WORK/'open-math-agents'; FORMAL=REPO/'.oma/formal-conjectures'
LEAN=WORK/'.oma-tools/elan-home/toolchains/leanprover--lean4---v4.33.1/bin/lean'
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
build=HERE/'build'; build.mkdir(exist_ok=True)
libs=sorted((FORMAL/'.lake/packages').glob('*/.lake/build/lib/lean'))
paths=[build,REPO/'.oma/erdos64-round10/covered-theta3/build',REPO/'.oma/erdos64-round10/local-audit/c3-prefix-fallback/row01/build',REPO/'.oma/erdos64-round10/local-audit/c3-prefix-fallback/row02/build',REPO/'.oma/erdos64-round10/local-audit/c3-prefix-fallback/row03/build',REPO/'.oma/erdos64-round10/local-audit/c3-prefix-fallback/row04/build',REPO/'.oma/erdos64-round10/local-audit/c3-prefix-fallback/row06/build',REPO/'.oma/erdos64-round10/local-audit/c3-prefix-fallback/row07/build',REPO/'.oma/erdos64-round10/local-audit/c3-prefix-fallback/row08/build',REPO/'.oma/erdos64-round10/local-audit/c3-prefix-fallback/row09/build',REPO/'.oma/erdos64-round10/local-audit/c3-prefix-fallback/build',REPO/'.oma/erdos64-round10/local-audit/implementation/build',REPO/'.oma/erdos64-round9/theta3/build',REPO/'.oma/erdos64-round9/theta3/odd-contacts/build',REPO/'.oma/erdos64-round9/old-or-fresh/build',REPO/'.oma/erdos64-round9/theta5-missing/build',REPO/'.oma/erdos64-round9/odd-witness/leaf/build',REPO/'.oma/erdos64-round9/odd-witness/build',REPO/'.oma/erdos64-round9/turn-bridge/incidence/build',REPO/'.oma/erdos64-round6/theta3/fresh-triple-replay-20261207-112729',*libs,FORMAL/'.lake/build/lib/lean',LEAN.parent.parent/'lib/lean']
env=dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,paths)))
for n in sys.argv[1:] or ['OddPatchBridge']:
    if (HERE/'STOP_SUFFIX_QUEUE').exists():
        print(json.dumps(dict(status='stopped_between_modules',next_module=n)),flush=True);sys.exit(125)
    source=HERE/(n+'.lean'); oldsha=sha(source); out=build/(n+'.olean'); log=build/(n+'.log')
    if log.exists():
        history=build/'history';history.mkdir(exist_ok=True)
        stamp=str(time.time_ns())
        (history/(n+'-'+stamp+'.log')).write_bytes(log.read_bytes())
        previous=build/(n+'.receipt.json')
        if previous.exists(): (history/(n+'-'+stamp+'.receipt.json')).write_bytes(previous.read_bytes())
    out.unlink(missing_ok=True); start=time.monotonic(); timed_out=False; memory_limited=False; monitor_fault=False; last_sample=0.0; sampled_peak=0
    with log.open('w') as handle:
        proc=subprocess.Popen([str(LEAN),'-DwarningAsError=true','-R',str(HERE),'-o',str(out),str(source)],cwd=FORMAL,env=env,stdout=handle,stderr=subprocess.STDOUT,text=True)
        (build/(n+'.pid')).write_text(str(proc.pid)+'\n')
        while True:
            pid,status,usage=os.wait4(proc.pid,os.WNOHANG)
            if pid: code=os.waitstatus_to_exitcode(status); proc.returncode=code; break
            now=time.monotonic()
            if now-last_sample>=1.0 and not memory_limited and not timed_out and not monitor_fault:
                probe=subprocess.run(['ps','-p',str(proc.pid),'-o','rss='],capture_output=True,text=True,timeout=5)
                if probe.returncode==0 and probe.stdout.strip():
                    resident=int(probe.stdout.strip())*1024; sampled_peak=max(sampled_peak,resident)
                    if resident>13500000000: proc.terminate(); memory_limited=True
                elif 'not permitted' in probe.stderr.lower():
                    proc.terminate();monitor_fault=True
                last_sample=now
            if now-start>600 and not timed_out: proc.kill(); timed_out=True
            if (memory_limited or monitor_fault) and now-last_sample>10:proc.kill()
            time.sleep(.1)
    assert sha(source)==oldsha,'source changed during check'
    rec=dict(module=n,status='memory_limit' if memory_limited else ('monitor_fault' if monitor_fault else ('timeout' if timed_out else ('passed' if code==0 else 'failed'))),exit_code=None if timed_out else code,seconds=time.monotonic()-start,peak_rss_bytes=max(sampled_peak,int(usage.ru_maxrss)*(1 if sys.platform=='darwin' else 1024)),rss_limit_bytes=13500000000,source_bytes=source.stat().st_size,source_sha256=oldsha,output_sha256=sha(out) if code==0 else None,log_sha256=sha(log),LEAN_PATH=env['LEAN_PATH'])
    (build/(n+'.receipt.json')).write_text(json.dumps(rec,indent=2)+'\n')
    print(json.dumps({k:v for k,v in rec.items() if k!='LEAN_PATH'}),flush=True)
    if code or timed_out or memory_limited or monitor_fault: print(log.read_text()[-6000:],flush=True);sys.exit(1)
