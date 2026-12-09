from pathlib import Path
import hashlib,json
HERE=Path(__file__).resolve().parent
names=['ThetaThreeCore','FirstLastModel','SaturatedK4Extension','FirstLastTransition',
       'K4ModelCertificates','K4FourTransition','K4CoveredTransition','K4StatementAudit']
parts=[];inputs=[]
for name in names:
 p=HERE/(name+'.lean');text=p.read_text();receipt=HERE/'build'/(name+'.receipt.json')
 r=json.loads(receipt.read_text());assert r['status']=='passed'
 assert r['source_sha256']==hashlib.sha256(p.read_bytes()).hexdigest()
 body='\n'.join(line for line in text.splitlines() if not line.startswith('import ') and not line.startswith('#print axioms '))
 parts.append('-- Source: '+name+'.lean\n'+body)
 inputs.append({'module':name,'source_sha256':r['source_sha256'],'output_sha256':r['output_sha256'],'source_bytes':p.stat().st_size})
header='''import Mathlib
/-!
Standalone checked source for the saturated theta3 K4 four-model transition.
This proves an intermediate graph transition, not the remaining Erdős64 case.
The four next models are not claimed excluded, and an arbitrary clean theta3
has not yet been classified into the saturated K4 in this work.

Graph/path and first/last-contact proof bodies originate in Cameron-Lyons,
https://github.com/lefttosolve2/open-math-agents/pull/228811,
source SHA256 ead6c11f2fa984da0000e0daf663c69e37be253d09db364b33a789827ad50c68.
This derivative independently checks weaker graph hypotheses, guarded theta
rejections, single-old-contact/one-edge endpoint cases, explicit continuation
outputs, the positive finite certificates, and all actual-graph transitions.
-/
'''
public=HERE/'K4FourTransitionPublic.lean'
public.write_text(header+'\n\n'.join(parts)+'\n\n#print axioms ThetaThreeCore.k4_covered_four_transition\n#print axioms ThetaThreeCore.resolve_model_transition\n')
manifest={'status':'Generated from strictly checked modular inputs; standalone check separate','inputs':inputs,'public':{'path':str(public.resolve()),'bytes':public.stat().st_size,'sha256':hashlib.sha256(public.read_bytes()).hexdigest()}}
(HERE/'PUBLIC-BUNDLE-MANIFEST.json').write_text(json.dumps(manifest,indent=2)+'\n')
print(json.dumps(manifest['public']))
