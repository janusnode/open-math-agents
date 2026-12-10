"""Generate only seed0's reachable rows; all numeric data require Lean checks."""
from pathlib import Path
import hashlib,importlib.util,json,re,shutil,sys
sys.dont_write_bytecode=True
R=Path(__file__).resolve().parent;REPO=R.parents[2]
SHARED=REPO/'.oma/erdos64-round10/local-audit/implementation'
R9=REPO/'.oma/erdos64-round9';DATA=R9/'theta5-missing'
spec=importlib.util.spec_from_file_location('shared_packed_transform',SHARED/'packed_row_transform.py');tr=importlib.util.module_from_spec(spec);spec.loader.exec_module(tr)
rows=[3,4,5,6,16,17];indices=[0,*rows];records=[]
for name in ['PackedLeafInput','OddPackedPathOracle','PackedTraceSoundness']:
    shutil.copyfile(SHARED/(name+'.lean'),R/(name+'.lean'))
(R/'Seed0Targets.lean').write_text(tr.target_module_source(indices,'StageH2.Targets'))
(R/'Seed0PhaseCertificates.lean').write_text(tr.phase_module_source([tr.phase_case(i) for i in rows]))
for i in rows:
    oldname=f'RowData{i:02}';name=f'Seed0Row{i:02}Data';namespace=f'StageH2.Row{i:02}';source=(DATA/(oldname+'.lean')).read_text()
    source=tr.transform_row_source(source,i,'Seed0PhaseCertificates')
    source=source.replace('import RowTargets\n','import Seed0Targets\n')
    source='import PackedLeafInput\n'+source
    source=source.replace('namespace ThetaFiveMissing.'+oldname,'namespace '+namespace).replace('end ThetaFiveMissing.'+oldname,'end '+namespace)
    source=source.replace('  copyOfNext (n :=','  ThetaFiveMissing.copyOfNext (n :=')
    oldtargets=f'(RowTargets.targets.drop {i+1})';newtargets=f'(StageH2.Targets.successors{i:02})';assert oldtargets in source;source=source.replace(oldtargets,newtargets)
    successors=tr.successors_for_row(i)
    for packet in tr.packets_for_row(i):
        port=packet['other'];before=f'def input{port} : List Char := "{packet["input"]}".toList';assert before in source
        text=tr.remap_packet_input(packet,successors);source=source.replace(before,f'def input{port} : List Char := '+tr.leaf_input_expr(text))
    assert '"' not in source and 'RowTargets' not in source
    (R/(name+'.lean')).write_text(source)
    inst=(DATA/(f'RowInstance{i:02}.lean')).read_text().replace('import '+oldname,'import '+name)
    inst=inst.replace(f'namespace ThetaFiveMissing.RowInstance{i:02}',f'namespace StageH2.Row{i:02}Instance').replace(f'end ThetaFiveMissing.RowInstance{i:02}',f'end StageH2.Row{i:02}Instance')
    inst=inst.replace('open '+oldname,'open '+namespace).replace(f'RowTargets.targets.drop {i+1}',f'StageH2.Targets.successors{i:02}')
    (R/(f'Seed0Row{i:02}Instance.lean')).write_text(inst)
    records.append(dict(index=i,source=name,successors=successors,data_bytes=len(source.encode()),data_sha256=hashlib.sha256(source.encode()).hexdigest()))

source=(DATA/'Prefix12LeafPackets.lean').read_text().replace('import RowTargets\n','import Seed0Targets\nimport PackedLeafInput\n')
source=source.replace('namespace ThetaFiveMissing.Prefix12LeafPackets','namespace StageH2.PrefixPackets').replace('end ThetaFiveMissing.Prefix12LeafPackets','end StageH2.PrefixPackets')
source=source.replace('open RowPrefix12Data','open ThetaFiveMissing.RowPrefix12Data').replace('RowTargets.targets.drop 1','StageH2.Targets.successors00')
for packet in tr.packets_for_row(0):
    port=packet['other'];before=f'def input{port} : List Char := "{packet["input"]}".toList';assert before in source
    text=tr.remap_packet_input(packet,tr.successors_for_row(0));source=source.replace(before,f'def input{port} : List Char := '+tr.leaf_input_expr(text))
assert '"' not in source
(R/'Seed0PrefixPackets.lean').write_text(source)
source=(R9/'theta3/odd-contacts/Prefix12ActualTransitionFast.lean').read_text().replace('import Prefix12LeafPackets','import Seed0PrefixPackets')
source=source.replace('namespace OddContact.Prefix12ActualFast','namespace StageH2.PrefixActual').replace('end OddContact.Prefix12ActualFast','end StageH2.PrefixActual')
source=source.replace('open SimpleGraph ThetaThreeMatching','open SimpleGraph ThetaThreeMatching OddContact').replace('/--','/-')
source=source.replace('RowTargets.targets.drop 1','StageH2.Targets.successors00').replace('Prefix12LeafPackets.','StageH2.PrefixPackets.')
source=source.replace('set_option maxRecDepth 100000\n','').replace('set_option maxHeartbeats 4000000\n','')
source=source.replace('theorem next_copy','set_option maxRecDepth 100000 in\nset_option maxHeartbeats 4000000 in\ntheorem next_copy')
(R/'Seed0PrefixActual.lean').write_text(source)
report=dict(indices=indices,records=records,prefix_successors=tr.successors_for_row(0),shared_transform_sha256=hashlib.sha256((SHARED/'packed_row_transform.py').read_bytes()).hexdigest(),proof_status='Generated numeric data are not trusted until complete fresh Lean checks pass',phase_cases=[tr.phase_case(i) for i in rows])
(R/'receipts/GENERATED-ROWS.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps(report),flush=True)
