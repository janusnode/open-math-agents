"""Run the unchanged current official checker serially on isolated stage files."""
from pathlib import Path
import datetime,hashlib,json,os,signal,subprocess,sys,time
R=Path(__file__).resolve().parent;REPO=R.parents[1];WORK=REPO.parent;C=R/'staged-submission'
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
env=json.loads(subprocess.check_output(['bash','-c','source "$1"\nexec python3 -c \'import os,json; print(json.dumps(dict(os.environ)))\'','bash',str(WORK/'.oma-tools/activate.sh')],text=True))
env['PATH']=str(R/'bin')+os.pathsep+env['PATH'];env['OMA_FC']=str(REPO/'.oma/erdos64-round4/client-snapshot/.oma/formal-conjectures')
assert env.get('OMA_NO_LOCAL_CHECKS','0')=='0'
records=[]
for name in sys.argv[1:]:
    src=C/name;before=sha(src);base=src.stem;log=C/'logs'/(base+'.log');out=C/'receipts'/(base+'.verdict.json');state=C/'receipts/STATE.json';start=time.monotonic();timed=False;memory_limited=False;sampled_peak=0;last_sample=0
    with log.open('wb') as handle:
        p=subprocess.Popen(['bash','tools/check.sh',name,str(out.resolve())],cwd=C,env=env,stdout=handle,stderr=subprocess.STDOUT,start_new_session=True)
        state.write_text(json.dumps({'status':'running','active_pid':p.pid,'active_file':name,'records':records},indent=2)+'\n')
        while True:
            pid,status,usage=os.wait4(p.pid,os.WNOHANG)
            if pid:code=os.waitstatus_to_exitcode(status);p.returncode=code;break
            now=time.monotonic()
            if now-last_sample>1 and not memory_limited:
                q=subprocess.run(['ps','-A','-o','pid=,ppid=,pgid=,rss='],capture_output=True,text=True,timeout=5)
                if q.returncode:
                    os.killpg(p.pid,signal.SIGTERM)
                    raise RuntimeError('Resource monitor unavailable; owned process stopped')
                table=[tuple(map(int,line.split())) for line in q.stdout.splitlines() if len(line.split())==4]
                owned={p.pid}
                while True:
                    more={pid for pid,parent,group,ram in table if parent in owned}
                    if more<=owned:break
                    owned|=more
                own_groups={group for pid,parent,group,ram in table if pid in owned}
                rss=sum(ram*1024 for pid,parent,group,ram in table if pid in owned)
                sampled_peak=max(sampled_peak,rss)
                if rss>13500000000:
                    memory_limited=True
                    for group in sorted(own_groups,reverse=True):
                        try:os.killpg(group,signal.SIGTERM)
                        except ProcessLookupError:pass
                last_sample=now
            if memory_limited and now-last_sample>10:os.killpg(p.pid,signal.SIGKILL)
            if time.monotonic()-start>2400 and not timed:
                os.killpg(p.pid,signal.SIGTERM);timed=True
            time.sleep(.2)
    assert sha(src)==before,'source changed during checking'
    verdict=json.loads(out.read_text()) if out.exists() else {}
    row=dict(file=name,source_sha256=before,source_bytes=src.stat().st_size,exit_code=code,seconds=time.monotonic()-start,peak_rss_bytes=int(usage.ru_maxrss)*(1 if sys.platform=='darwin' else 1024),verdict=verdict.get('verdict'),reason=verdict.get('reason'),guard_ok='OMA guard: ok' in verdict.get('log',''),log_sha256=sha(log),verdict_sha256=sha(out) if out.exists() else None,timeout=timed,memory_limited=memory_limited,sampled_tree_peak_rss_bytes=sampled_peak,rss_guard_bytes=13500000000)
    records.append(row);(C/'receipts'/(base+'.receipt.json')).write_text(json.dumps(row,indent=2)+'\n');state.write_text(json.dumps({'status':'checked' if row['verdict']=='accepted' and code==0 else 'stopped','active_pid':None,'records':records},indent=2)+'\n');print(json.dumps(row),flush=True)
    if code or row['verdict']!='accepted' or memory_limited:raise SystemExit(1)
