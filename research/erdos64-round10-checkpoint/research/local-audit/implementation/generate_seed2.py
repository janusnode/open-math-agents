"""Isolated seed2 proof candidates; exact successors and all streams need Lean."""
from pathlib import Path
import hashlib,json,re,sys
sys.dont_write_bytecode=True
HERE=Path(__file__).resolve().parent;REPO=HERE.parents[3];R9=REPO/'.oma/erdos64-round9'
OUT=HERE.parent/'seed2';OUT.mkdir(exist_ok=True)
import packed_row_transform as tr
IDS=[2,11,12,13,14,15,22,23,24,25]
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
common=(HERE/'R10ClosureCommon.lean').read_text().replace('import RowTargets\n','import ThetaFiveMissingMatching\n').replace('open RowTargets\n','').replace(' OldOrFresh ThetaFiveMissing',' OldOrFresh')
(HERE/'SeedClosureCommon.lean').write_text(common)
context=(HERE/'R10Context.lean').read_text().replace('import R10ClosureCommon','import SeedClosureCommon')
(HERE/'SeedContext.lean').write_text(context)
(OUT/'Seed2Targets.lean').write_text(tr.target_module_source(IDS,'StageH4'))
(OUT/'Seed2PhaseCertificates.lean').write_text(tr.phase_module_source([tr.phase_case(i) for i in IDS]))
records=[]
for index in IDS:
    original=R9/f'theta5-missing/RowData{index:02}.lean'
    source=tr.transform_row_source(original.read_text(),index,'Seed2PhaseCertificates')
    source=source.replace('import RowTargets\n','import Seed2Targets\n')
    source='import PackedLeafInput\n'+source
    oldns=f'ThetaFiveMissing.RowData{index:02}';newns=f'StageH4.Row{index:02}'
    source=source.replace(oldns,newns)
    source=source.replace('  copyOfNext ', '  ThetaFiveMissing.copyOfNext ')
    successor=tr.successors_for_row(index);assert set(successor)<=set(IDS)
    source=source.replace(f'(RowTargets.targets.drop {index+1})',f'StageH4.successors{index:02}')
    packets=tr.packets_for_row(index)
    for packet in packets:
        port=packet['other'];stream=tr.remap_packet_input(packet,successor)
        pattern=rf'^def input{port} : List Char := .*?$'
        source,count=re.subn(pattern,f'def input{port} : List Char := '+tr.leaf_input_expr(stream),source,flags=re.M)
        assert count==1
    assert 'RowTargets' not in source and '"' not in source
    path=OUT/f'Seed2RowData{index:02}.lean';path.write_text(source)
    instance=(R9/f'theta5-missing/RowInstance{index:02}.lean').read_text()
    instance=instance.replace(f'import RowData{index:02}\n',f'import Seed2RowData{index:02}\n').replace(f'ThetaFiveMissing.RowInstance{index:02}',f'StageH4.Instance{index:02}').replace(f'open RowData{index:02}',f'open StageH4.Row{index:02}').replace(f'RowTargets.targets.drop {index+1}',f'StageH4.successors{index:02}')
    ipath=OUT/f'Seed2RowInstance{index:02}.lean';ipath.write_text(instance)
    records.append(dict(index=index,successors=successor,source_bytes=path.stat().st_size,source_sha256=sha(path),instance_sha256=sha(ipath),old_source_sha256=sha(original)))
out=['import SeedContext']+[f'import Seed2RowInstance{i:02}' for i in IDS]+['','namespace StageH4','open SimpleGraph OddContact OldOrFresh MissingSeedClosure','']
for index in reversed(IDS):
    successors=tr.successors_for_row(index)
    closed='closedList_nil'
    for target in reversed(successors):closed=f'(closedList_cons (no_copy_{target} ctx) {closed})'
    out += [f'theorem no_copy_{index} {{V : Type*}} [Fintype V] {{G : SimpleGraph V}}',
      f'    [DecidableRel G.Adj] (ctx : Context G) : NoTargetCopy G target{index} :=',
      f'  close_from_next_suffix target{index} successors{index:02}',
      f'    (fun f => Instance{index:02}.next_copy ctx.avoid ctx.matching ctx.degree ctx.transitive f)',
      f'    {closed}','']
out+=['#print axioms no_copy_2','end StageH4','']
(OUT/'Seed2Closure.lean').write_text('\n'.join(out))
canonical=REPO/'.oma/erdos64-round10/staged-submission/reductions/Erdos64.erdos_64.R4.H2.R1.H1.R1.H2.R1.H2.R2.H3.R1.H3.R1.lean'
s=canonical.read_text();raw=s.split('def H4 : Prop :=\n',1)[1].split('\ntheorem main',1)[0].strip()
solution='''import Seed2Closure

namespace StageH4
open SimpleGraph
theorem raw_solution :
  '''+raw+''' := by
  intro V G _ _ hdeg hvt hbip h4 h6 h8 h10 h16 htriple hmissing h32
  exact no_copy_2 (MissingSeedClosure.context_of_counterexample
    G hdeg hvt hbip h4 h6 h8 h10 h16 h32 htriple hmissing)

#print axioms raw_solution
set_option pp.all true in
#check @raw_solution
end StageH4
'''
(OUT/'Seed2RawSolution.lean').write_text(solution)
driver=(HERE/'compile_bounded.py').read_text().replace('paths=[build,',"paths=[build,REPO/'.oma/erdos64-round10/local-audit/implementation/build',")
(OUT/'compile_bounded.py').write_text(driver)
manifest=dict(status='Unverified candidates until exact-source strict PASS receipts',canonical_reduction_sha256=sha(canonical),rows=records,source_bytes=sum(x['source_bytes'] for x in records))
(OUT/'CANDIDATES.json').write_text(json.dumps(manifest,indent=2)+'\n')
print(json.dumps(dict(rows=len(records),source_bytes=manifest['source_bytes'],phase_bytes=(OUT/'Seed2PhaseCertificates.lean').stat().st_size)))
