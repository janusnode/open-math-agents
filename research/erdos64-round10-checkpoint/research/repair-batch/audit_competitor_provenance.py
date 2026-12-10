"""Read pending exact-target PR provenance; no comments, changes, or submissions."""
from pathlib import Path
import hashlib,json,re,subprocess,time,datetime
R=Path(__file__).resolve().parent;REPO=R.parents[2];WORK=REPO.parent
GH=WORK/'.oma-tools/bin/gh';OWNER='lefttosolve2/open-math-agents';last=0
out=R/'receipts/COMPETITOR-PROVENANCE.json';result={'checked_at':datetime.datetime.now(datetime.timezone.utc).isoformat(),'mutations':False,'records':[]}
local={x['path']:x for x in json.loads((R/'receipts/INITIAL-SOURCE-BINDINGS.json').read_text())['sources']}
screen=json.loads((R/'receipts/OPEN-PR-SCREEN.json').read_text())
def api(endpoint):
    global last
    delay=3-(time.monotonic()-last)
    if delay>0:time.sleep(delay)
    p=subprocess.run([str(GH),'api','--include','--hostname','github.com','--method','GET',endpoint],text=True,capture_output=True,timeout=60);last=time.monotonic()
    parts=re.split(r'\r?\n\r?\n',p.stdout,maxsplit=1);header=parts[0];body=parts[1] if len(parts)==2 else '';m=re.search(r'HTTP/\S+\s+(\d+)',header.splitlines()[0] if header else '');status=int(m[1]) if m else None
    headers={}
    for line in header.splitlines()[1:]:
        if ':' in line:
            k,v=line.split(':',1)
            if k.lower() in {'date','retry-after','x-ratelimit-remaining','x-ratelimit-reset','etag'}:headers[k]=v.strip()
    rec={'endpoint':endpoint,'http':status,'headers':headers}
    if p.returncode or status!=200:
        rec['error']=p.stderr[-1000:];(R/'receipts/COMPETITOR-PROVENANCE-STOP.json').write_text(json.dumps(rec,indent=2)+'\n');print(json.dumps({'stopped':endpoint,'http':status}),flush=True);raise SystemExit(1)
    return json.loads(body),rec
for target in screen['targets']:
    for candidate in target['candidates']:
        if not candidate['exact_competitor']:continue
        number=candidate['pr'];meta,mr=api('repos/'+OWNER+'/pulls/'+str(number));files,fr=api('repos/'+OWNER+'/pulls/'+str(number)+'/files?per_page=100')
        match=next((x for x in files if x['filename']==target['path']),None);assert match
        b=(R/target['path']).read_bytes();ownblob=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest();ownsha=hashlib.sha256(b).hexdigest()
        body=re.sub(r'(?im)^\s*Lease:.*$','Lease: <REDACTED>',meta.get('body') or '')
        row={'target':target['path'],'pr':number,'url':meta['html_url'],'author':meta['user']['login'],'created_at':meta['created_at'],'updated_at':meta['updated_at'],'state':meta['state'],'merged':meta['merged'],'base':meta['base']['ref'],'head':meta['head']['sha'],'head_repo':meta['head']['repo']['full_name'],'head_matches_screen':meta['head']['sha']==candidate['head'],'changed_files':meta['changed_files'],'listed_files':len(files),'file_status':match['status'],'file_blob':match['sha'],'own_blob':ownblob,'byte_identical_to_original_janus_source':match['sha']==ownblob,'own_source_sha256':ownsha,'own_source_bytes':len(b),'body_sanitized':body,'metadata_receipt':mr,'file_receipt':fr}
        result['records'].append(row);out.write_text(json.dumps(result,indent=2)+'\n')
        print(json.dumps({k:v for k,v in row.items() if k not in ['metadata_receipt','file_receipt']}),flush=True)
result['complete']=len(result['records'])==3;out.write_text(json.dumps(result,indent=2)+'\n')
