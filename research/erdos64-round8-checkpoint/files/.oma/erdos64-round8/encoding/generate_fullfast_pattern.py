from pathlib import Path
import hashlib,json,re,sys
HERE=Path(__file__).resolve().parent;sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
text=(HERE/'PackedHybridFastCore.lean').read_text().replace('import FastCompatible','import FastCompatible\nimport FastRefinementChildren')
text=text.replace('  checkRefinementChildren ctx.stage.prune','  checkFastRefinementChildren ctx.stage.prune')
text=text.replace('refinementEvidence_node _ _ _ _ ctx.face ctx.faces (ctx.node children) hnode hchildren','refinementEvidence_node _ _ _ _ ctx.face ctx.faces (ctx.node children)\n    (by simpa only [PatternContext.c,PatternContext.node,AssignmentTree.assignment,\n      AssignmentTree.children,checkFastRefinementChildren_eq] using hnode) hchildren')
(HERE/'PackedHybridFullFastCore.lean').write_text(text)
for name in sys.argv[1:]or['Raw18LightFast24Whole','Raw18LightPrefixOnly']:
 source=HERE/(name+'.lean');text=source.read_text().replace('PackedHybridFastCore','PackedHybridFullFastCore')
 target=HERE/(name.replace('Fast24','FullFast24').replace('LightPrefixOnly','LightFastPrefixOnly')+'.lean');assert target!=source
 target.write_text(text)
 record={'status':'UNTRUSTED until strict bound receipt','source':source.name,'source_sha256':sha(source),'output':target.name,'output_sha256':sha(target),'bytes':target.stat().st_size,'generic_sha256':sha(HERE/'PackedHybridFullFastCore.lean'),'transformation':'only generic import switched; generic prefix checker is proved equal to native checkRefinementChildren'}
 (HERE/(target.stem+'-GENERATION.json')).write_text(json.dumps(record,indent=2)+'\n');print(json.dumps(record))
