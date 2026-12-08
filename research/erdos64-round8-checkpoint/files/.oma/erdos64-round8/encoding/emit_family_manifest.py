from pathlib import Path
import hashlib,json,re
HERE=Path(__file__).resolve().parent;REPO=HERE.parents[2];sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
bound=json.loads((HERE/'Raw18CachedFast24Whole-DEPENDENCIES.json').read_text())
known={r['module']:Path(r['source'])for r in bound['ordered_dependencies']if'source'in r}
core_manifest=HERE/'PackedHybridFastCore-DEPENDENCIES.json'
native=json.loads((REPO/'.oma/erdos64-round7/closure/NATIVE-SOURCE-INVENTORY.json').read_text());nativepaths={r['module']:REPO/r['path']for r in native['ordered_modules']}
ordered=[];seen=set()
def visit(module):
 if module in seen:return
 seen.add(module)
 if module=='Mathlib':return
 candidates=[known[module]]if module in known else[]
 candidates += [HERE/(module+'.lean'),REPO/'.oma/erdos64-round8/packed'/(module+'.lean'),REPO/'.oma/erdos64-round8/theory/optimization'/(module+'.lean')]
 if module in nativepaths:candidates.append(nativepaths[module])
 path=next((p for p in candidates if p.exists()),None);assert path,module
 text=path.read_text();imports=re.findall(r'^import (\S+)',text,re.M)
 for dependency in imports:visit(dependency)
 ordered.append({'module':module,'path':str(path),'bytes':path.stat().st_size,'sha256':sha(path),'imports':imports})
stages=[]
for s in(14,18,19,20,21):
 name=f'Raw{s}CachedFast24Whole';visit(name)
 source=HERE/(name+'.lean');p=HERE/'build'/(name+'.json');receipt=json.loads(p.read_text())if p.exists()else None
 checked=bool(receipt and receipt['status']=='passed'and receipt['source_sha256']==sha(source))
 data=json.loads((HERE/f'RAW{s}-WORD24-PATTERN-GENERATION.json').read_text())
 stages.append({'stage':s,'module':name,'path':str(source),'bytes':source.stat().st_size,'sha256':sha(source),'strict_checked':checked,'receipt':str(p)if checked else None,'ground_suffix_checks':data['check_groups'],'prefix_checks':data['retained_prefix_nodes'],'boundary_jobs':data['boundary_jobs'],'leaves':data['leaves'],'max_group_leaves':data['max_group_leaves'],'missing_root_integration_aliases':[f'raw{s}NextTargets := raw{s}ChunkTargets',f'raw{s}_transition := raw{s}_chunked_transition']})
rec={'status':'Assembly-ready source family; only stage18 has fresh strict proof credit. Entire final artifact requires fresh strict checking.','family':'CachedWordCore callback; leaf-parametric HybridStage; foldFastCompatible; literalArcPrune; original native cuts with24leaf group budget','generic_core':{'module':'PackedHybridFastCore','path':str(HERE/'PackedHybridFastCore.lean'),'sha256':sha(HERE/'PackedHybridFastCore.lean'),'strict_receipt':str(HERE/'build/PackedHybridFastCore.json'),'actual_dependency_closure':str(core_manifest),'dependency_closure_sha256':sha(core_manifest)},'stage_order':[r['module']for r in stages],'stages':stages,'ordered_sources':ordered,'ordered_source_bytes':sum(r['bytes']for r in ordered),'Mathlib_external_pin':native['pins'],'root_integration':'Use root minimized generic core/catalog/input sources where their binding is already established; ordered_sources records actual current modular source dependencies, not a size-minimized final artifact.'}
target=HERE/'CACHED-FAST24-FAMILY.json';target.write_text(json.dumps(rec,indent=2)+'\n');print(json.dumps({'manifest':str(target),'sha256':sha(target),'generic_source_sha256':rec['generic_core']['sha256'],'stage_sources_bytes':sum(r['bytes']for r in stages),'ordered_modules':len(ordered),'fresh_checked_stages':[r['stage']for r in stages if r['strict_checked']]}))
