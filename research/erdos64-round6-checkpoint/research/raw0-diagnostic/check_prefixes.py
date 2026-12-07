"""Bounded verification-stage localization of the already frozen Raw0 source.

No new proof or algorithm is generated: copy exact complete theorem prefixes,
then run strict Lean against the single coherently rebuilt FAST dependency root.
No result is claimed for the full finite certificate or local transition.
"""
from pathlib import Path
import argparse,datetime,hashlib,json,os,re,subprocess,time

r=Path(__file__).resolve().parent;repo=r.parents[2]
p=argparse.ArgumentParser();p.add_argument('--fast-build',type=Path,required=True);a=p.parse_args()
fast=a.fast_build.resolve();assert fast.parent.parent==r.parent/'full-turns'
assert fast.parent.name.startswith('checkpoint-fast-') and fast.name=='build'
for name in ['FullTurnRawCertificate','FullTurnRawCatalog','FullTurnHintInputs']:
    assert (fast/(name+'.olean')).is_file(), 'Fresh FAST dependency not ready: '+name
original=r.parent/'full-turns/Raw0Certificate.lean';raw=original.read_text()
starts=[m.start() for m in re.finditer(r'set_option maxRecDepth 1000000 in',raw)]
assert len(starts)==3
sha=lambda b:hashlib.sha256(b).hexdigest()
b=json.loads((r.parent/'initial-patch/DEPENDENCY-REPLAY.json').read_text())
env=dict(os.environ,LEAN_PATH=os.pathsep.join([str(r),str(fast),*b['LEAN_PATH'].split(os.pathsep)[1:]]))
lean=repo.parent/'.oma-tools/elan-home/toolchains/leanprover--lean4---v4.33.1/bin/lean'
report={'status':'Bounded exact-prefix diagnostics only; full Raw0 certificate and transition remain UNVERIFIED',
        'original_source_sha256':sha(raw.encode()),'fast_build':str(fast),'checks':[]}
for name,cut,limit,decls in [('Raw0NeighborsPrefix',starts[1],60,['raw0_neighbors_valid']),
                            ('Raw0OraclePrefix',starts[2],120,['raw0_neighbors_valid','raw0_oracle_valid'])]:
    src=r/(name+'.lean');text=raw[:cut]+''.join('#print axioms '+d+'\n' for d in decls)+'end FullTurnCertificate\n'
    src.write_text(text);before=sha(src.read_bytes());t=time.monotonic();log=src.with_suffix('.txt')
    try:
        proc=subprocess.run([str(lean),'-DwarningAsError=true','-R',str(r),'-o',str(src.with_suffix('.olean')),str(src)],
            cwd=repo/'.oma/formal-conjectures',env=env,text=True,capture_output=True,timeout=limit)
        out=proc.stdout+proc.stderr;code=proc.returncode;status='passed' if code==0 else 'failed'
    except subprocess.TimeoutExpired as e:
        def string(s):return s.decode(errors='replace') if isinstance(s,bytes) else s or ''
        out=string(e.stdout)+string(e.stderr);code=None;status='timeout'
    log.write_text(out);assert before==sha(src.read_bytes()) and sha(original.read_bytes())==report['original_source_sha256']
    rec={'module':name,'status':status,'exit_code':code,'limit_seconds':limit,'seconds':time.monotonic()-t,
         'source_sha256':before,'log_sha256':sha(log.read_bytes()),'declarations':decls}
    report['checks'].append(rec);(r/'RESULT.json').write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(rec),flush=True)
    if status!='passed':break
print('Diagnostics complete; no full Raw0 theorem claimed.',flush=True)
