"""One serial bounded queue; optionally retry unchanged sources at the authorized larger cap."""
from pathlib import Path
import hashlib,json,subprocess,sys,time
HERE=Path(__file__).resolve().parent;REPO=HERE.parents[3]
data_only='--data-only' in sys.argv[1:]
rows=[int(argument) for argument in sys.argv[1:] if not argument.startswith('--')] or [1,2,3,4,6,7,8,9]
observations=[];completed=[]
def save(status,**extra):
    value=dict(status=status,completed_rows=completed,observations=observations,**extra)
    (HERE/'REMAINING-QUEUE-STATUS.json').write_text(json.dumps(value,indent=2)+'\n')
for index in rows:
    directory=HERE/f'row{index:02d}';manifest=json.loads((directory/'GENERATED-SOURCE.json').read_text())
    modules=manifest['module_order'][:1] if data_only else manifest['module_order'];records=[]
    for name in modules:
        if (HERE/'STOP-QUEUE').exists():save('Stopped between modules',next_row=index,next_module=name);raise SystemExit(0)
        source=directory/(name+'.lean');source_hash=hashlib.sha256(source.read_bytes()).hexdigest()
        receipt_path=directory/'build'/(name+'.receipt.json');object_path=directory/'build'/(name+'.olean')
        existing=json.loads(receipt_path.read_text()) if receipt_path.exists() else None
        reusable=(existing is not None and existing['status']=='passed' and existing['source_sha256']==source_hash
            and object_path.exists() and hashlib.sha256(object_path.read_bytes()).hexdigest()==existing['output_sha256'])
        if reusable:
            result=subprocess.CompletedProcess([],0,'','');receipt=existing
        else:
            result=subprocess.run([sys.executable,str(directory/'compile_bounded.py'),name],cwd=REPO,capture_output=True,text=True)
            receipt=json.loads(receipt_path.read_text())
        assert receipt['source_sha256']==source_hash==hashlib.sha256(source.read_bytes()).hexdigest()
        if result.returncode and receipt['status']=='memory_limit' and receipt['rss_limit_bytes']==7500000000:
            stamp=time.time_ns();preserved=directory/'small-cap-observations';preserved.mkdir(exist_ok=True)
            observation={k:receipt[k] for k in ['module','status','seconds','peak_rss_bytes','rss_limit_bytes','source_bytes','source_sha256','log_sha256']}
            observation.update(row=index,unchanged_source_retry_cap=13500000000)
            (preserved/f'{name}-{stamp}.json').write_text(json.dumps(observation,indent=2)+'\n');observations.append(observation)
            print(json.dumps(dict(row=index,module=name,status='retrying_exact_source_at_authorized_13.5GB',small_peak_bytes=receipt['peak_rss_bytes'])),flush=True)
            result=subprocess.run([sys.executable,str(directory/'compile_heavy_bounded.py'),name],cwd=REPO,capture_output=True,text=True)
            receipt=json.loads(receipt_path.read_text());assert receipt['source_sha256']==source_hash
        print(json.dumps(dict(row=index,module=name,status=receipt['status'],reused_exact_pass=reusable,seconds=round(receipt['seconds'],3),peak_gb=round(receipt['peak_rss_bytes']/1e9,3),cap_gb=receipt['rss_limit_bytes']/1e9)),flush=True)
        if result.returncode or receipt['status']!='passed':
            save('Stopped on unaccepted module',failed_row=index,failed_module=name,failed_receipt=str(receipt_path))
            print(result.stdout[-6500:]+result.stderr[-1000:],flush=True);raise SystemExit(1)
        records.append({k:receipt[k] for k in ['module','status','seconds','peak_rss_bytes','rss_limit_bytes','source_bytes','source_sha256','output_sha256','log_sha256']})
        save('Running',current_row=index,last_passed_module=name)
    if data_only:
        (directory/'CHECKED-DATA-HANDOFF.json').write_text(json.dumps(dict(status='Exact original data and closed root prune PASS',row=index,source=manifest['owner_data_source'],canonical_data_install_path=manifest['canonical_data_install_path'],receipt=records[0]),indent=2)+'\n')
        completed.append(index);save('Running data-only queue',last_completed_row=index);continue
    log=(directory/'build'/f'C3Prefix{index:02d}Assembly.log').read_text()
    assert log.count('[propext, Classical.choice, Quot.sound]')==2
    record=dict(status='All exact concrete equations and assembly PASS',row=index,theorem=f'C3Split{index:02d}.frontier_checked',
        cut=manifest['cut'],prefix_depth=manifest['prefix_depth'],early_count=manifest['early_count'],later_counts=manifest['later_counts'],
        exact_full_frontier=manifest['full_frontier'],additional_assumptions=[],axioms=['propext','Classical.choice','Quot.sound'],
        source_bytes=sum(r['source_bytes'] for r in records),maximum_peak_rss_bytes=max(r['peak_rss_bytes'] for r in records),
        owner_data_source=manifest['owner_data_source'],owner_data_sha256=manifest['owner_data_sha256'],
        canonical_data_install_path=manifest['canonical_data_install_path'],modules=records,
        whole_flat_source_profile='Not performed; modular prefix proof only')
    (directory/'CHECKED-HANDOFF.json').write_text(json.dumps(record,indent=2)+'\n');completed.append(index)
    print(json.dumps(dict(row=index,status='ROW_PREFIX_COMPLETE',modules=len(records),maximum_peak_gb=round(record['maximum_peak_rss_bytes']/1e9,3),source_bytes=record['source_bytes'])),flush=True)
    save('Running',last_completed_row=index)
save('All requested data-only modules PASS' if data_only else 'All requested row prefixes PASS')
