"""Strict fresh Mathlib-only rebuild and exact expanded-type audit."""
from pathlib import Path
import hashlib, json, os, subprocess, time

here = Path(__file__).resolve().parent
repo = here.parents[2]
formal = repo/'.oma/formal-conjectures'
fresh = here/('fresh-triple-replay-'+time.strftime('%Y%m%d-%H%M%S'))
fresh.mkdir()
base = subprocess.check_output(['lake','env','printenv','LEAN_PATH'],cwd=formal,text=True).strip()
env = dict(os.environ,LEAN_PATH=str(fresh)+os.pathsep+base)
report = {'freshDirectory':str(fresh),'strict':True,'leanVersion':subprocess.check_output(['lean','--version'],cwd=formal,env=env,text=True).strip(),
          'formalConjectures':subprocess.check_output(['git','rev-parse','HEAD'],cwd=formal,text=True).strip(),
          'mathlib':subprocess.check_output(['git','rev-parse','HEAD'],cwd=formal/'.lake/packages/mathlib',text=True).strip(),
          'LEAN_PATH':env['LEAN_PATH'],'checks':[]}
for name in ['ThetaTripleMissingPublic','ThetaTripleMissingPublicStatementAudit','ThetaTripleMissingInline','ThetaTripleMissingInlineStatementAudit']:
    source=here/(name+'.lean'); log=fresh/(name+'.log'); start=time.monotonic()
    with log.open('w') as handle:
        result = subprocess.run(['lean','-DwarningAsError=true','-R',str(here),'-o',str(fresh/(name+'.olean')),str(source)],cwd=formal,env=env,stdout=handle,stderr=subprocess.STDOUT,timeout=900)
    item={'module':name,'exitCode':result.returncode,'seconds':round(time.monotonic()-start,3),'sha256':hashlib.sha256(source.read_bytes()).hexdigest(),'log':str(log)}
    report['checks'].append(item)
    print(json.dumps(item),flush=True)
    if result.returncode:
        print(log.read_text()[-24000:],flush=True)
        break
report['success']=len(report['checks'])==4 and all(x['exitCode']==0 for x in report['checks'])
here.joinpath('TRIPLE-REPLAY.json').write_text(json.dumps(report,indent=2)+'\n')
if not report['success']:
    raise SystemExit(1)
