"""Bind all nine checked original prefix equations and the reused largest suffix profile."""
from pathlib import Path
import hashlib,json,re,shutil
HERE=Path(__file__).resolve().parent;REPO=HERE.parents[3]
OWNER=REPO/'.oma/erdos64-round10/covered-theta3'
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
rows=[];module_records=[]
for index in range(1,10):
    directory=HERE if index==5 else HERE/f'row{index:02d}'
    handoff=json.loads((directory/('CHECKED-HANDOFF.json')).read_text())
    records=handoff['modules']
    for item in records:
        source=directory/(item['module']+'.lean');receipt_path=directory/'build'/(item['module']+'.receipt.json')
        receipt=json.loads(receipt_path.read_text());obj=directory/'build'/(item['module']+'.olean');log=directory/'build'/(item['module']+'.log')
        assert receipt['status']=='passed' and receipt['exit_code']==0
        assert sha(source)==receipt['source_sha256']==item['source_sha256']
        assert sha(obj)==receipt['output_sha256'] and sha(log)==receipt['log_sha256']
        module_records.append(dict(row=index,module=item['module'],source=str(source),source_sha256=sha(source),
            source_bytes=source.stat().st_size,receipt=str(receipt_path),seconds=receipt['seconds'],
            peak_rss_bytes=receipt['peak_rss_bytes'],rss_guard_bytes=receipt['rss_limit_bytes']))
    final=records[-1];expected=f'C3Prefix{index:02d}Assembly'
    assert final['module']==expected
    final_log=(directory/'build'/(expected+'.log')).read_text()
    assert final_log.count('[propext, Classical.choice, Quot.sound]')==2
    owner_data=OWNER/f'C3Split{index:02d}Data.lean'
    own_data=directory/f'C3Split{index:02d}Data.lean'
    if own_data.exists():assert sha(owner_data)==sha(own_data)==handoff['owner_data_sha256']
    snapshot=None
    if index!=5:
        generated=json.loads((directory/'GENERATED-SOURCE.json').read_text())
        data_source=own_data.read_text();prefix=data_source.split('set_option maxRecDepth',1)[0]
        root=re.search(r'^theorem root_prune : (.*?) := root_prune_box.down$',data_source,re.M)[1]
        faces=re.search(r'^theorem faces_split : [^\n]+$',data_source,re.M)[0]
        opts='set_option maxRecDepth 1000000 in\nset_option maxHeartbeats 8000000 in\n'
        historical=prefix+opts+f'theorem root_prune : {root} := by decide\n'+opts
        historical+='theorem frontier_checked : enumerateStates prune S (rootContact portP center portQ) front=frontier := by decide\n'
        historical+=faces+f'\n#print axioms root_prune\n#print axioms frontier_checked\nend C3Split{index:02d}\n'
        assert hashlib.sha256(historical.encode()).hexdigest()==generated['original_owner_split_sha256']
        snapshot=directory/'ORIGINAL-SPLIT-UNVERIFIED.lean.txt';snapshot.write_text(historical)
    rows.append(dict(row=index,theorem=f'C3Split{index:02d}.frontier_checked',assembly=expected,
        source=str(directory/(expected+'.lean')),source_sha256=final['source_sha256'],build=str(directory/'build'),
        modules=len(records),source_bytes=sum(r['source_bytes'] for r in records),
        frontier_count=handoff['exact_full_frontier'] if index!=5 else handoff['exact_full_frontier'],
        maximum_peak_rss_bytes=handoff['maximum_peak_rss_bytes'],
        owner_data_sha256=sha(owner_data),original_unverified_snapshot=str(snapshot) if snapshot else None,
        additional_assumptions=[]))
report=dict(status='All original row01–09 prefix theorems PASS; exact checked source/output/log bindings',
    rows=rows,module_count=len(module_records),source_bytes=sum(r['source_bytes'] for r in module_records),
    maximum_peak_rss_bytes=max(r['peak_rss_bytes'] for r in module_records),modules=module_records,
    axioms=['propext','Classical.choice','Quot.sound'],whole_C3_flat_source_profile='Not performed',
    scope='Only the originally retained30-vertex descendant; no second descendant')
(HERE/'ALL-PREFIX-CHECKS.json').write_text(json.dumps(report,indent=2)+'\n')
source=OWNER/'C3Terminal06G00.lean';receipt_path=OWNER/'build/C3Terminal06G00.receipt.json'
receipt=json.loads(receipt_path.read_text());obj=OWNER/'build/C3Terminal06G00.olean';log=OWNER/'build/C3Terminal06G00.log'
assert receipt['status']=='passed' and receipt['exit_code']==0
assert sha(source)==receipt['source_sha256'] and sha(obj)==receipt['output_sha256'] and sha(log)==receipt['log_sha256']
assert '[propext, Classical.choice, Quot.sound]' in log.read_text()
plan=json.loads((OWNER/'C3Split06-plan.json').read_text());assert plan['chunks'][0]['leafCount']==101
reuse=HERE/'terminal06-g00-reused';reuse.mkdir(exist_ok=True)
for p in [source,receipt_path,log]:shutil.copyfile(p,reuse/p.name)
binding=dict(status='Reused owner strict PASS; no duplicate compilation',source_sha256=sha(source),source_bytes=source.stat().st_size,
    owner_source=str(source),owner_object=str(obj),output_sha256=sha(obj),owner_receipt=str(receipt_path),
    log_sha256=sha(log),seconds=receipt['seconds'],peak_rss_bytes=receipt['peak_rss_bytes'],
    rss_guard_bytes=receipt['rss_limit_bytes'],exact_empty_menu_leaves=101,
    axioms=['propext','Classical.choice','Quot.sound'])
(reuse/'REUSED-PASS-BINDINGS.json').write_text(json.dumps(binding,indent=2)+'\n')
print(json.dumps(dict(rows=len(rows),modules=report['module_count'],source_bytes=report['source_bytes'],
    maximum_prefix_peak_rss_bytes=report['maximum_peak_rss_bytes'],terminal06_reused_peak_rss_bytes=binding['peak_rss_bytes']),indent=2))
