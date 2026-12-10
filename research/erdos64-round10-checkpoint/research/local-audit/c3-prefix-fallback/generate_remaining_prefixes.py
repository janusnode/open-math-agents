"""Generate exact two-stage prefix proofs for the retained original C3 subtree.

No owner sources are written. Each original data-only module is supplied by the
crowd owner. Diagnostics choose a cut; all equations require kernel checking.
"""
from pathlib import Path
import hashlib,importlib.util,json,re,sys
sys.dont_write_bytecode=True
HERE=Path(__file__).resolve().parent;REPO=HERE.parents[3]
OWNER=REPO/'.oma/erdos64-round10/covered-theta3'
sys.path.insert(0,str(OWNER))
spec=importlib.util.spec_from_file_location('c3_remaining_untrusted',OWNER/'generate_c3.py')
g=importlib.util.module_from_spec(spec);spec.loader.exec_module(g)
diagnostic=json.loads((HERE/'REMAINING-ROWS-DIAGNOSTIC.json').read_text())
choices={r['row']:r for r in diagnostic['rows']}

def generate(index):
    row=g.ROWS[index];choice=choices[index];cut=choice['chosen']['cut'];depth=choice['depth'];n=row['N']
    data=json.loads((OWNER/f'C3Row{index:02d}-data.json').read_text());order=data['faceOrder']
    plan=json.loads((OWNER/f'C3Split{index:02d}-plan.json').read_text())
    _,_,early,_=g.enumerate_row(row,order=order,stop=cut)
    support=set(row['rootS'])
    for face in order[:cut]:support|=set(row['faces'][face])
    chunks=[]
    for contact in early:
        _,_,states,_=g.enumerate_row(row,order=order[cut:],stop=depth-cut,initial=contact,support=support)
        chunks.append(states)
    contact_vec=lambda m:[m.get(i) for i in range(12)]
    assert [contact_vec(m) for chunk in chunks for m in chunk]==[c['contact'] for c in plan['chunks']]
    k=len(early);out=HERE/f'row{index:02d}';out.mkdir(exist_ok=True)
    original_split=OWNER/f'C3Split{index:02d}.lean'
    original_archive=out/'ORIGINAL-SPLIT-UNVERIFIED.lean.txt'
    original_source_path=original_archive if original_archive.exists() else original_split
    original_source=original_source_path.read_text()
    original_root=re.search(r'^theorem root_prune : ([^\n]+?) := by decide$',original_source,re.M)
    original_faces=re.search(r'^theorem faces_split : [^\n]+$',original_source,re.M)
    assert original_root and original_faces,original_split
    owner_data=out/f'C3Split{index:02d}Data.lean'
    extracted=original_source.split('set_option maxRecDepth',1)[0]
    extracted+='set_option maxRecDepth 1000000 in\nset_option maxHeartbeats 8000000 in\n'
    extracted+=f'def root_prune_box : PLift ({original_root[1]}) := ⟨by decide +kernel⟩\n'
    extracted+=f'theorem root_prune : {original_root[1]} := root_prune_box.down\n'
    extracted+=original_faces[0]+f'\n#print axioms root_prune\nend C3Split{index:02d}\n'
    assert 'frontier_checked' not in extracted
    owner_data.write_text(extracted)
    ns=f'C3PrefixFallback{index:02d}';stage=f'C3Prefix{index:02d}StageData'
    header=f'namespace {ns}\nopen CoveredContact C3Split{index:02d} C3Meta{index:02d}\n'
    lit=lambda m:g.vec(['none' if i not in m else f'some {m[i]}' for i in range(12)])
    s=f'import C3Split{index:02d}Data\nimport CoveredEnumerationSplit\n'+header
    s+=f'def first := front.take {cut}\ndef second := front.drop {cut}\n'
    s+=f'def earlySupport : Finset (Fin {n}) := '+'{'+','.join(map(str,sorted(support)))+'}\n'
    s+=f'def earlyContacts : Fin {k} → Fin 12 → Option (Fin {n}) := '+g.vec([lit(m) for m in early])+'\n'
    s+=f'def earlyState (i : Fin {k}) : PartialState (Fin {n}) := (earlySupport,earlyContacts i)\n'
    s+=f'def earlyFrontier : List (PartialState (Fin {n})) := (List.finRange {k}).map earlyState\n'
    cursor=0
    for i,chunk in enumerate(chunks):
        s+=f'def later{i} : List (PartialState (Fin {n})) := ['+','.join('state '+str(j) for j in range(cursor,cursor+len(chunk)))+']\n'
        cursor+=len(chunk)
    s+=f'def later : Fin {k} → List (PartialState (Fin {n})) := '+g.vec(['later'+str(i) for i in range(k)])+'\n'
    s+='theorem front_split : first++second=front := List.take_append_drop _ _\n'
    s+='set_option maxRecDepth 100000 in\nset_option maxHeartbeats 8000000 in\n'
    s+=f'def later_flatten_box : PLift ((List.finRange {k}).flatMap later=frontier) := ⟨by decide +kernel⟩\n'
    s+=f'theorem later_flatten : (List.finRange {k}).flatMap later=frontier := later_flatten_box.down\nend {ns}\n'
    (out/(stage+'.lean')).write_text(s)
    fact_header=f'import {stage}\n'+header
    opts='set_option maxRecDepth 1000000 in\nset_option maxHeartbeats 8000000 in\n'
    first=f'C3Prefix{index:02d}First';prop='enumerateStates prune S (rootContact portP center portQ) first=earlyFrontier'
    s=fact_header+opts+f'def early_checked_box : PLift ({prop}) := ⟨by decide +kernel⟩\n'
    s+=f'theorem early_checked : {prop} := early_checked_box.down\n#print axioms early_checked\nend {ns}\n'
    (out/(first+'.lean')).write_text(s)
    later_names=[]
    for i in range(k):
        module=f'C3Prefix{index:02d}Later{i:02d}';later_names.append(module)
        prop=f'enumerateStates prune (earlyState {i}).1 (earlyState {i}).2 second=later {i}'
        s=fact_header+opts+f'def later{i:02d}_box : PLift ({prop}) := ⟨by decide +kernel⟩\n'
        s+=f'theorem later{i:02d}_checked : {prop} := later{i:02d}_box.down\n#print axioms later{i:02d}_checked\nend {ns}\n'
        (out/(module+'.lean')).write_text(s)
    assembly=f'C3Prefix{index:02d}Assembly'
    s=f'import {first}\n'+''.join('import '+m+'\n' for m in later_names)+header
    s+='theorem full_frontier_checked :\n    enumerateStates prune S (rootContact portP center portQ) front=frontier := by\n'
    s+=f'  have hfull : (fun i : Fin {k} =>\n      enumerateStates prune (earlyState i).1 (earlyState i).2 second)=later := by\n    funext i\n    fin_cases i\n'
    s+=''.join(f'    · exact later{i:02d}_checked\n' for i in range(k))
    s+=f'  rw [←front_split,enumerateStates_append _ _ _ C3Split{index:02d}.root_prune,early_checked]\n'
    s+=f'  change ((List.finRange {k}).map earlyState).flatMap _=frontier\n  rw [List.flatMap_map]\n'
    s+=f'  change (List.finRange {k}).flatMap (fun i =>\n    enumerateStates prune (earlyState i).1 (earlyState i).2 second)=frontier\n  rw [hfull]\n  exact later_flatten\n'
    s+=f'#print axioms full_frontier_checked\nend {ns}\nnamespace C3Split{index:02d}\nopen CoveredContact C3Meta{index:02d}\n'
    s+='theorem frontier_checked :\n    enumerateStates prune S (rootContact portP center portQ) front=frontier :=\n'
    s+=f'  {ns}.full_frontier_checked\n#print axioms frontier_checked\nend C3Split{index:02d}\n'
    (out/(assembly+'.lean')).write_text(s)
    driver=(OWNER/'compile_bounded.py').read_text().replace('paths=[build,',"paths=[build,REPO/'.oma/erdos64-round10/covered-theta3/build',")
    (out/'compile_bounded.py').write_text(driver.replace('13500000000','7500000000'))
    (out/'compile_heavy_bounded.py').write_text(driver)
    files=[owner_data,*[out/(name+'.lean') for name in [stage,first,*later_names,assembly]]]
    report=dict(status='Generated candidates; exact finite checks and assembly pending',row=index,n=n,cut=cut,prefix_depth=depth,
        early_count=k,later_counts=list(map(len,chunks)),full_frontier=cursor,exact_order_diagnostic=True,
        module_order=[p.stem for p in files],owner_data_source=str(owner_data),
        owner_data_sha256=hashlib.sha256(owner_data.read_bytes()).hexdigest(),
        original_owner_split_source=str(original_source_path),original_owner_split_sha256=hashlib.sha256(original_source.encode()).hexdigest(),
        original_canonical_split_path=str(original_split),
        canonical_data_install_path=str(OWNER/owner_data.name),
        source_bytes=sum(p.stat().st_size for p in files),
        files=[dict(module=p.stem,bytes=p.stat().st_size,sha256=hashlib.sha256(p.read_bytes()).hexdigest()) for p in files])
    (out/'GENERATED-SOURCE.json').write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps({key:report[key] for key in ['row','n','cut','early_count','full_frontier','source_bytes']}),flush=True)

if __name__=='__main__':
    for argument in sys.argv[1:] or ['1','2','3','4','6','7','8','9']:generate(int(argument))
