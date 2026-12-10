"""Run the unchanged current official checker serially; no site/GitHub writes."""
from pathlib import Path
import datetime,hashlib,json,os,re,signal,subprocess,time

R=Path(__file__).resolve().parent;REPO=R.parents[2];WORK=REPO.parent
FC=REPO/'.oma/erdos64-round4/client-snapshot/.oma/formal-conjectures'
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
bindings=json.loads((R/'receipts/INITIAL-SOURCE-BINDINGS.json').read_text())
tool_bindings=json.loads((R/'receipts/CHECKER-BINDINGS.json').read_text())
assert tool_bindings['all_match']
inputs=json.loads((R/'receipts/ANCESTOR-BINDINGS.json').read_text())
assert inputs['freshness_status'] in ['all_current_main_verified','provisional_exact_previous_sources_parent_authorized']
env=json.loads(subprocess.check_output(['bash','-c','source "$1"\nexec python3 -c \'import json,os; print(json.dumps(dict(os.environ)))\'','bash',str(WORK/'.oma-tools/activate.sh')],text=True))
assert env.get('OMA_NO_LOCAL_CHECKS') in [None,'','0'],'Do not override a runner constraint'
assert not env.get('OMA_FC_TEMPLATE'),'Unexpected project-copy mode; stop rather than changing it'
assert env.get('OMA_CHECK_GIT_SOURCE') in [None,'','0'],'Unexpected Git staging mode'
env['PATH']=str(R.parent/'bin')+os.pathsep+env['PATH'];env['OMA_FC']=str(FC)
state={'status':'running','started_at':datetime.datetime.now(datetime.timezone.utc).isoformat(),'checker_pin':tool_bindings['pin'],'ancestor_freshness':inputs['freshness_status'],'records':[],'active_pid':None,'all_sources_unchanged':True}
statefile=R/'receipts/FRESH-CHECK-STATE.json'
def save():statefile.write_text(json.dumps(state,indent=2)+'\n')
save()
for index,row in enumerate(bindings['sources']):
    path=row['path'];src=R/path;assert sha(src)==row['sha256']
    assert all(sha(R/'tools'/name)==value for name,value in bindings['checker_tools'].items())
    key=Path(path).stem;verdict=R/'receipts'/(key+'.verdict.json');log=R/'logs'/(key+'.official.log')
    assert not verdict.exists(),'Preserve an existing official result; do not silently overwrite it'
    started=time.monotonic();timed_out=False
    with log.open('wb') as handle:
        proc=subprocess.Popen(['/usr/bin/time','-lp','bash','tools/check.sh',path,str(verdict)],cwd=R,env=env,stdout=handle,stderr=subprocess.STDOUT,start_new_session=True)
        state['active_pid']=proc.pid;state['active_file']=path;save()
        try:code=proc.wait(timeout=3300)
        except subprocess.TimeoutExpired:
            timed_out=True
            os.killpg(proc.pid,signal.SIGTERM)
            try:proc.wait(timeout=30)
            except subprocess.TimeoutExpired:os.killpg(proc.pid,signal.SIGKILL);proc.wait(timeout=10)
            code=124
    assert sha(src)==row['sha256'],'Proof source changed during its official check'
    assert all(sha(R/'tools'/name)==value for name,value in bindings['checker_tools'].items()),'Checker source changed'
    v=json.loads(verdict.read_text()) if verdict.exists() else {'verdict':'missing','reason':'checker returned no verdict'}
    text=log.read_text(errors='replace');rss=re.search(r'(\d+)\s+maximum resident set size',text)
    record=dict(file=path,exit_code=code,seconds=time.monotonic()-started,source_bytes=src.stat().st_size,source_sha256=sha(src),log_sha256=sha(log),verdict_sha256=sha(verdict) if verdict.exists() else None,verdict=v.get('verdict'),reason=v.get('reason'),target=v.get('target'),prerequisite=v.get('prerequisite'),guard_ok='OMA guard: ok' in v.get('log',''),standard_axioms_only=v.get('verdict')=='accepted' and 'axioms within propext, Classical.choice, Quot.sound' in v.get('reason',''),peak_rss_bytes=int(rss.group(1)) if rss else None,outer_timeout=timed_out)
    (R/'receipts'/(key+'.check-receipt.json')).write_text(json.dumps(record,indent=2)+'\n')
    state['records'].append(record);state['active_pid']=None;save();print(json.dumps(record),flush=True)
    if code or timed_out or v.get('verdict')!='accepted' or not record['guard_ok'] or not record['standard_axioms_only']:
        state['status']='stopped_at_failure';save();raise SystemExit(1)
state['status']='all_three_passed';state['finished_at']=datetime.datetime.now(datetime.timezone.utc).isoformat();save()
print('Three unchanged proofs passed the current official checker and rooted target guard.',flush=True)
