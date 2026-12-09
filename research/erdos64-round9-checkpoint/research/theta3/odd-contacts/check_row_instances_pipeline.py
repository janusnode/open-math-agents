# Read-only concrete adapter audit. Every compiler invocation has a 600s cap.
from pathlib import Path
import json, subprocess, sys, time, hashlib
HERE=Path(__file__).resolve().parent
CROWD=HERE.parents[1]/'theta5-missing'
modules=[]
for i in range(10,26):
    name=f'RowInstance{i:02d}';data=f'RowData{i:02d}'
    started=time.monotonic()
    while True:
        if (HERE/'STOP-ROW-CHECKS').exists():
            print('Stopped at requested checkpoint before '+name,flush=True);sys.exit(0)
        rec=CROWD/'build'/(data+'.receipt.json')
        if rec.exists():
            r=json.loads(rec.read_text())
            if r['status']=='passed' and (CROWD/'build'/(data+'.olean')).exists():break
            if r['status'] in ['failed','timeout']:
                print('Blocked on failed data '+data,flush=True);sys.exit(1)
        if time.monotonic()-started>600:
            print('Timed out waiting for '+data,flush=True);sys.exit(1)
        time.sleep(1)
    result=subprocess.run([sys.executable,str(HERE/'compile_row_instances.py'),name],cwd=HERE)
    if result.returncode:sys.exit(result.returncode)
    modules.append(name)
    manifest=[]
    for receipt in sorted((HERE/'build').glob('RowInstance*.receipt.json')):
        row=json.loads(receipt.read_text())
        if row['status']=='passed':
            source=CROWD/(row['module']+'.lean')
            assert hashlib.sha256(source.read_bytes()).hexdigest()==row['source_sha256']
            manifest.append({k:row[k] for k in ['module','seconds','peak_rss_bytes','source_sha256','output_sha256','log_sha256']})
    (HERE/'ROW-INSTANCES-CHECKED.json').write_text(json.dumps({'status':'Read-only source adapters strictly checked; this is not the complete missing-theta5 theorem.','source_directory':str(CROWD),'output_directory':str(HERE/'build'),'modules':manifest},indent=2)+'\n')
print('All available scheduled row adapters checked: '+','.join(modules),flush=True)
