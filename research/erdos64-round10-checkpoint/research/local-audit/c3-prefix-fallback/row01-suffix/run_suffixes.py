"""One pausable exact-source row01 suffix queue; stop only between owned modules."""
from pathlib import Path
import hashlib,json,re,subprocess,sys
HERE=Path(__file__).resolve().parent;REPO=HERE.parents[4]
OWNER=REPO/'.oma/erdos64-round10/covered-theta3'
manifest=json.loads((HERE/'SOURCE-BINDINGS.json').read_text());completed=[];records=[]
through=int(sys.argv[1]) if len(sys.argv)>1 else 13
assert 0<=through<=13
selected_modules=[item for item in manifest['modules'] if int(item['module'][-2:])<=through]
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
def save(status,**extra):
    (HERE/'STATUS.json').write_text(json.dumps(dict(status=status,through_group=through,completed=completed,records=records,**extra),indent=2)+'\n')
save('starting')
for item in selected_modules:
    name=item['module'];source=HERE/(name+'.lean');receipt_path=HERE/'build'/(name+'.receipt.json')
    if (HERE/'STOP').exists():save('stopped_between_modules',no_owned_compiler=True,next_module=name);raise SystemExit(0)
    assert sha(source)==item['source_sha256']==sha(Path(item['owner_source']))
    selected=None
    for directory in [HERE/'build',OWNER/'build']:
        receipt=directory/(name+'.receipt.json');obj=directory/(name+'.olean');log=directory/(name+'.log')
        if not receipt.exists():continue
        candidate=json.loads(receipt.read_text())
        if (candidate['status']=='passed' and candidate['exit_code']==0 and candidate['source_sha256']==item['source_sha256']
            and obj.exists() and log.exists() and sha(obj)==candidate['output_sha256'] and sha(log)==candidate['log_sha256']):
            selected=(candidate,receipt,obj,log);break
    if selected is None:
        save('running',current_module=name,no_owned_compiler=False)
        result=subprocess.run([sys.executable,str(HERE/'compile_bounded.py'),name],cwd=REPO,capture_output=True,text=True)
        receipt=json.loads(receipt_path.read_text());assert receipt['source_sha256']==item['source_sha256']
        print(json.dumps(dict(module=name,status=receipt['status'],seconds=round(receipt['seconds'],3),peak_gb=round(receipt['peak_rss_bytes']/1e9,3),reused=False)),flush=True)
        if result.returncode or receipt['status']!='passed':
            save('stopped_on_failure',failed_module=name,no_owned_compiler=True,failed_receipt=str(receipt_path))
            print(result.stdout[-6500:]+result.stderr[-1000:],flush=True);raise SystemExit(1)
        selected=(receipt,receipt_path,HERE/'build'/(name+'.olean'),HERE/'build'/(name+'.log'))
    else:
        print(json.dumps(dict(module=name,status='passed',seconds=round(selected[0]['seconds'],3),peak_gb=round(selected[0]['peak_rss_bytes']/1e9,3),reused=True)),flush=True)
    receipt,path,obj,log=selected
    assert sha(source)==receipt['source_sha256'] and sha(obj)==receipt['output_sha256'] and sha(log)==receipt['log_sha256']
    audits=log.read_text();assert 'sorryAx' not in audits
    axiom_lists=re.findall(r'depends on axioms: \[([^\]]*)\]',audits)
    zero_axiom_count=audits.count('does not depend on any axioms')
    assert len(axiom_lists)+zero_axiom_count==len(item['indices'])
    allowed={'propext','Classical.choice','Quot.sound'}
    for names in axiom_lists:assert {s.strip() for s in names.split(',') if s.strip()}<=allowed
    record={k:receipt[k] for k in ['module','status','seconds','peak_rss_bytes','source_bytes','source_sha256','output_sha256','log_sha256']}
    record.update(receipt=str(path),object=str(obj),log=str(log),prefix_states=item['indices'],leaves=item['leaves'])
    records.append(record);completed.append(name);save('running',last_completed_module=name,no_owned_compiler=True)
save('all_14_suffix_modules_pass' if through==13 else 'selected_suffix_modules_pass',no_owned_compiler=True,total_leaves=sum(r['leaves'] for r in records),maximum_peak_rss_bytes=max(r['peak_rss_bytes'] for r in records))
