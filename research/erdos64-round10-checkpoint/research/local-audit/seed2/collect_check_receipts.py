"""Bind fresh strict receipts to current seed2 sources; never infer a missing PASS."""
from pathlib import Path
import hashlib,json
HERE=Path(__file__).resolve().parent
IDS=[2,11,12,13,14,15,22,23,24,25]
names=['Seed2Targets','Seed2PhaseCertificates']
for index in IDS:names.extend([f'Seed2RowData{index:02}',f'Seed2RowInstance{index:02}'])
names.extend(['Seed2Closure','Seed2RawSolution','Seed2Standalone'])
records=[]
for name in names:
    source=HERE/(name+'.lean');receipt=HERE/'build'/(name+'.receipt.json')
    item=dict(module=name,source_bytes=source.stat().st_size,
        source_sha256=hashlib.sha256(source.read_bytes()).hexdigest())
    if receipt.exists():
        r=json.loads(receipt.read_text());item.update(receipt=str(receipt),
            exact_current_source=r['source_sha256']==item['source_sha256'],
            status=r['status'],seconds=r['seconds'],peak_rss_bytes=r['peak_rss_bytes'],
            log_sha256=r['log_sha256'])
    else:item.update(status='not_checked',exact_current_source=False)
    records.append(item)
complete=all(r['status']=='passed' and r['exact_current_source'] for r in records)
report=dict(status='Complete native source checks' if complete else 'Checks incomplete',
    checked_modules=sum(r['status']=='passed' and r['exact_current_source'] for r in records),
    required_modules=len(records),maximum_peak_rss_bytes=max((r.get('peak_rss_bytes',0) for r in records)),
    modules=records,official_check_status='Not performed by this child agent')
(HERE/'CHECKED-SOURCE-RECEIPTS.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps({k:v for k,v in report.items() if k!='modules'}))
