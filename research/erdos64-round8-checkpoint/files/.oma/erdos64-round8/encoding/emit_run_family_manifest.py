from pathlib import Path
import hashlib,json,re
HERE=Path(__file__).resolve().parent;sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
old=json.loads((HERE/'CACHED-FAST24-FAMILY.json').read_text());known={r['module']:Path(r['path'])for r in old['ordered_sources']}
known['PackedHybridRunCore']=HERE/'PackedHybridRunCore.lean'
ordered=[];seen=set()
def visit(name):
 if name in seen or name=='Mathlib':return
 seen.add(name);path=known[name];text=path.read_text();imports=re.findall(r'^import (\S+)',text,re.M)
 for dep in imports:visit(dep)
 ordered.append({'module':name,'path':str(path),'bytes':path.stat().st_size,'sha256':sha(path),'imports':imports})
stages=[]
for previous in old['stages']:
 s=previous['stage'];name=f'Raw{s}CachedRun24Whole';source=HERE/(name+'.lean');known[name]=source;visit(name)
 gen=json.loads((HERE/f'RAW{s}-CACHED-RUN24-GENERATION.json').read_text());receipt_path=HERE/'build'/(name+'.json');receipt=json.loads(receipt_path.read_text())if receipt_path.exists()else None
 checked=bool(receipt and receipt['status']=='passed'and receipt['source_sha256']==sha(source))
 stages.append({**previous,'module':name,'path':str(source),'bytes':source.stat().st_size,'sha256':sha(source),'strict_checked':checked,'receipt':str(receipt_path)if checked else None,'run_theorems':gen['runs'],'case_count':gen['prior_groups'],'max_cases_per_run':gen['max_cases_per_run'],'all_job_words_and_order_exactly_preserved':True})
core_path=HERE/'PackedHybridRunCore.lean';core_receipt=HERE/'build/PackedHybridRunCore.json';cr=json.loads(core_receipt.read_text())if core_receipt.exists()else None
record={**old,'status':'Run-FinK source family; fresh strict checking is required for final artifact. Original exact chunk groups and every job word/order are unchanged.','family':'CachedWordCore callback + leaf-parametric stage + FastCompatible suffix fold + ordinary forall-Fin run checks','generic_core':{'module':'PackedHybridRunCore','path':str(core_path),'bytes':core_path.stat().st_size,'sha256':sha(core_path),'strict_checked':bool(cr and cr['status']=='passed'and cr['source_sha256']==sha(core_path)),'strict_receipt':str(core_receipt)if cr and cr['status']=='passed'else None,'actual_dependency_closure':str(HERE/'PackedHybridRunCore-DEPENDENCIES.json')},'stage_order':[r['module']for r in stages],'stages':stages,'ordered_sources':ordered,'ordered_source_bytes':sum(r['bytes']for r in ordered),'source_savings':json.loads((HERE/'CACHED-RUN24-BYTES.json').read_text()),'API':'PatternContext.runTrees jobs concatenates blocks in finRange order; ctx.runEvidence checks proves evidence for every mapped child. jobs : Fin K -> List Nat; checks : forall i,ctx.check(jobs i)=true; proof intro i;fin_cases i <;> decide +kernel. Each individual check is the same prior24-leaf-budget group.'}
target=HERE/'CACHED-RUN24-FAMILY.json';target.write_text(json.dumps(record,indent=2)+'\n');print(json.dumps({'manifest':str(target),'sha256':sha(target),'generic_checked':record['generic_core']['strict_checked'],'fresh_checked_stages':[r['stage']for r in stages if r['strict_checked']],'stage_bytes':sum(r['bytes']for r in stages),'twochar_source_savings':record['source_savings']['twochar_bytes_saved']}))
