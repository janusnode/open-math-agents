"""Strict fresh Mathlib-only kernel replay plus expanded public-type audit."""
from pathlib import Path
import os,subprocess,json,time,hashlib
here=Path(__file__).resolve().parent
formal=here.parents[1]/'formal-conjectures'
fresh=here/('fresh-inline-replay-'+time.strftime('%Y%m%d-%H%M%S'))
fresh.mkdir()
base=subprocess.check_output(['lake','env','printenv','LEAN_PATH'],cwd=formal,text=True).strip()
env=dict(os.environ,LEAN_PATH=str(fresh)+os.pathsep+base)
report={'fresh_directory':str(fresh),'strict':True,
        'lean_version':subprocess.check_output(['lean','--version'],cwd=formal,env=env,text=True).strip(),
        'formal_conjectures':subprocess.check_output(['git','rev-parse','HEAD'],cwd=formal,text=True).strip(),
        'mathlib':subprocess.check_output(['git','rev-parse','HEAD'],cwd=formal/'.lake/packages/mathlib',text=True).strip(),
        'LEAN_PATH':env['LEAN_PATH'],'checks':[]}
for name in ['ThetaTwoInline','ThetaTwoInlineStatementAudit']:
    src=here/(name+'.lean');log=fresh/(name+'.log');start=time.monotonic()
    cmd=['lean','-DwarningAsError=true','-R',str(here),'-o',str(fresh/(name+'.olean')),str(src)]
    with log.open('w') as handle:
        proc=subprocess.run(cmd,cwd=formal,env=env,stdout=handle,stderr=subprocess.STDOUT,timeout=240)
    item={'module':name,'exit_code':proc.returncode,'seconds':round(time.monotonic()-start,3),
          'sha256':hashlib.sha256(src.read_bytes()).hexdigest(),'log':str(log)}
    report['checks'].append(item)
    print(json.dumps(item),flush=True)
    if proc.returncode:break
report['success']=len(report['checks'])==2 and all(c['exit_code']==0 for c in report['checks'])
(here/'THETA-TWO-INLINE-REPLAY.json').write_text(json.dumps(report,indent=2)+'\n')
if not report['success']:raise SystemExit(1)
