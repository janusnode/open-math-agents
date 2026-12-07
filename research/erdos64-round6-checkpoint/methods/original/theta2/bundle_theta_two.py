"""Bundle exact verified helpers and the theta2 foundation with only Mathlib."""
from pathlib import Path
import hashlib,json
here=Path(__file__).resolve().parent
old=here.parents[1]/'erdos64-round5'/'overlap'
public=(old/'ThetaPublic.lean').read_text()
reparam=public[public.index('def reindex ('):public.index('private theorem align_edge {')]
clean=public[public.index('def CleanTheta {'):public.index('/-- A repeated ordered two-edge path')]
chord=(old/'ThetaSixNoFourth.lean').read_text()
chord=chord[chord.index('namespace ThetaSixNoFourth'):chord.index('def interval (')]
parts=['import Mathlib\n\n/-! Standalone theta2 coverage and four-support foundation. No dyadic-cycle closure is asserted. -/\n',
       'namespace DodecagonTheta\nopen SimpleGraph Function\nopen Fin.NatCast\n',
       reparam,clean,'end DodecagonTheta\n',chord,'end ThetaSixNoFourth\n']
for name in ['ThetaTwoCoverage.lean','ThetaTwoFourSupports.lean']:
    body='\n'.join(line for line in (here/name).read_text().splitlines()
                   if not line.startswith(('import ','#print ')))
    parts.append('\n/-! Exact source module: '+name+' -/\n'+body+'\n')
out=here/'ThetaTwoPublic.lean'
out.write_text('\n'.join(parts))
manifest={
 'bundle':str(out),'sha256':hashlib.sha256(out.read_bytes()).hexdigest(),
 'reused_sources':{name:hashlib.sha256((old/name).read_bytes()).hexdigest()
                   for name in ['ThetaPublic.lean','ThetaSixNoFourth.lean']},
 'helper_recipe':[
   'Exact ThetaPublic slice def reindex to before private theorem align_edge.',
   'Exact ThetaPublic CleanTheta definition to before the repeated-two-path theorem.',
   'Exact ThetaSixNoFourth namespace start to before def interval, then close namespace.'],
 'modules':{name:hashlib.sha256((here/name).read_bytes()).hexdigest()
            for name in ['ThetaTwoCoverage.lean','ThetaTwoFourSupports.lean']},
 'module_recipe':'Delete only import and #print lines; prepend module comment; preserve all other source bytes linewise.'}
(here/'BUNDLE-MANIFEST.json').write_text(json.dumps(manifest,indent=2)+'\n')
print(json.dumps({'bundle':str(out),'sha256':manifest['sha256'],'lines':len(out.read_text().splitlines())}))
