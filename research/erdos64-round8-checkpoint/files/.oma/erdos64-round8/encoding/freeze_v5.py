from pathlib import Path
import hashlib,json,re
HERE=Path(__file__).resolve().parent;REPO=HERE.parents[2]
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
files=[HERE/'PackedSixHybrid.lean',*(HERE/f'Raw{s}SixWhole.lean'for s in (14,18,19,20,21)),HERE/'generate_six_pattern.py',HERE/'generate_arc_pattern.py',HERE/'compile.py']
sources=[]
for p in files:
 text=p.read_text();sources.append({'path':str(p.relative_to(REPO)),'bytes':p.stat().st_size,'sha256':sha(p),'imports':re.findall(r'^import (\S+)',text,re.M),'double_quote_count':text.count(chr(34))if p.suffix=='.lean'else None,'single_quote_count':text.count(chr(39))if p.suffix=='.lean'else None,'forbidden_source_tokens':re.findall(r'\b(?:sorry|admit|axiom|native_decide|unsafe)\b',text)if p.suffix=='.lean'else None})
stages=[]
for s in (14,18,19,20,21):
 d=json.loads((HERE/f'RAW{s}-SIX-PATTERN-GENERATION.json').read_text());stages.append({k:d[k]for k in ('stage','original_nodes','retained_prefix_nodes','boundary_jobs','check_groups','leaves','pool_entries','IDbits','group_leaf_limit','max_group_leaves','pool_literal_bytes','job_entry_literal_bytes','whole_bytes','whole_sha256','tree_source_sha256')})
core=REPO/'.oma/erdos64-round8/packed/PooledSixCore.lean'
rec={'status':'V5 immutable source binding; generated ground facts require individual strict receipts. This is not an all-five checked claim.','source_files':sources,'stages':stages,'pool_core':{'path':str(core.relative_to(REPO)),'bytes':core.stat().st_size,'sha256':sha(core)},'pins':json.loads((REPO/'.oma/erdos64-round7/closure/NATIVE-SOURCE-INVENTORY.json').read_text())['pins'],'job_layout':{'bits_0_to_9':'overlap pattern index, zero means none; other indices decode t,s,flip,k modulo finite bounds','bits_10_to_15':'number of witness IDs, maximum 48 in this data','bits_16_up':'little-endian witness IDs using per-stage IDbits'},'soundness':'Every mapped child assignment and exact child order is independently checked by checkRefinementChildren. Every suffix independently checks exhaustive foldEnumeration with sixFoldLeaf against actual extension edges. Partial none remains unknown. SupportPlanValid and Fits are unchanged.'}
(HERE/'V5-SOURCE-FREEZE.json').write_text(json.dumps(rec,indent=2)+'\n')
print(json.dumps({'files':len(sources),'lean_bytes':sum(p.stat().st_size for p in files if p.suffix=='.lean'),'source_freeze_sha256':sha(HERE/'V5-SOURCE-FREEZE.json'),'all_lean_quote_free':all(x['double_quote_count']==x['single_quote_count']==0 for x in sources if x['double_quote_count']is not None),'all_lean_forbidden_free':all(not x['forbidden_source_tokens']for x in sources)}))
