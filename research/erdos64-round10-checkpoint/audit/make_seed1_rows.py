"""Generate numeric, successor-restricted row copies; Lean must recheck all data."""
from pathlib import Path
import hashlib,json,re,sys
sys.dont_write_bytecode=True
R=Path(__file__).resolve().parent;REPO=R.parents[1];R9=REPO/'.oma/erdos64-round9'
IMPL=R/'local-audit/implementation';OUT=R/'stage-h3';OUT.mkdir(exist_ok=True)
sys.path.insert(0,str(IMPL));import packed_row_transform as transform
indices=[1,7,8,9,10,18,19,20,21];models=indices+[26,28]
(OUT/'Seed1Targets.lean').write_text(transform.target_module_source(models,'R10Seed1'))
(OUT/'Seed1PhaseCertificates.lean').write_text(transform.phase_module_source([transform.phase_case(i) for i in indices]))
(OUT/'StageH3Common.lean').write_text((R/'stage-h2/StageH2Common.lean').read_text().replace('StageH2','StageH3'))
manifest=[]
for index in indices:
    suffix=f'{index:02}';source=R9/'theta5-missing'/('RowData'+suffix+'.lean')
    text=transform.transform_row_source(source.read_text(),index,'Seed1PhaseCertificates')
    text=text.replace('copyOfNext','ThetaFiveMissing.copyOfNext')
    text='import PackedLeafInput\n'+text.replace('import RowTargets\n','import Seed1Targets\n')
    text=text.replace('ThetaFiveMissing.RowData'+suffix,'R10Seed1.Data'+suffix)
    text=text.replace('RowTargets.targets.drop '+str(index+1),'R10Seed1.successors'+suffix)
    successors=transform.successors_for_row(index)
    for packet in transform.packets_for_row(index):
        value=transform.remap_packet_input(packet,successors)
        declaration='def input'+str(packet['other'])+' : List Char := '
        text,count=re.subn(re.escape(declaration)+r'"[^"\n]*"\.toList',lambda _:declaration+transform.leaf_input_expr(value),text)
        assert count==1,(index,packet['other'],count)
    assert 'RowTargets.targets' not in text and '"' not in text
    out=OUT/('Seed1Data'+suffix+'.lean');out.write_text(text)
    instance=(R9/'theta5-missing'/('RowInstance'+suffix+'.lean')).read_text()
    instance=instance.replace('import RowData'+suffix+'\n','import Seed1Data'+suffix+'\n')
    instance=instance.replace('ThetaFiveMissing.RowInstance'+suffix,'R10Seed1.Instance'+suffix)
    instance=instance.replace('open RowData'+suffix,'open R10Seed1.Data'+suffix)
    instance=instance.replace('RowTargets.targets.drop '+str(index+1),'R10Seed1.successors'+suffix)
    (OUT/('Seed1Instance'+suffix+'.lean')).write_text(instance)
    manifest.append(dict(row=index,successors=successors,source_sha256=hashlib.sha256(source.read_bytes()).hexdigest(),generated_sha256=hashlib.sha256(out.read_bytes()).hexdigest(),bytes=out.stat().st_size,status='untrusted until strict native check'))
(OUT/'GENERATED-ROWS.json').write_text(json.dumps(manifest,indent=2)+'\n')
print(json.dumps(dict(rows=len(indices),source_bytes=sum(x['bytes'] for x in manifest),models=models)))
