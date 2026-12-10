"""Read pinned public inputs for the three-file repair; never publish or mutate GitHub."""
from pathlib import Path
import hashlib,json,time,urllib.request,urllib.error,urllib.parse

R=Path(__file__).resolve().parent;REPO=R.parents[2]
PIN='b046fdb59c82d53f7c00d211ed23d66b74f30e76'
BASE='Erdos64.erdos_64.R4.H2.R1.H1.R1.H2.R1'
ancestors=['Erdos64.erdos_64.R4','Erdos64.erdos_64.R4.H2.R1','Erdos64.erdos_64.R4.H2.R1.H1.R1',BASE,BASE+'.H1.R1',BASE+'.H2.R1',BASE+'.H2.R2']
tasks=[('data/catalog.json',False)]+[('reductions/'+n+'.lean',False) for n in ancestors]
tasks += [('proofs/'+BASE+'.H1.R1.H2.lean',True),('proofs/'+BASE+'.H1.R2.H1.lean',True)]
sha=lambda b:hashlib.sha256(b).hexdigest()
records=[]
for i,(path,presence) in enumerate(tasks):
    if i:time.sleep(3)
    url='https://raw.githubusercontent.com/lefttosolve2/open-math-agents/'+PIN+'/'+urllib.parse.quote(path,safe='/._')
    req=urllib.request.Request(url,headers={'User-Agent':'Codex-r10-repair-preflight/1.0'})
    try:
        with urllib.request.urlopen(req,timeout=40) as resp:data=resp.read();status=resp.status;headers=dict(resp.headers.items())
    except urllib.error.HTTPError as err:data=err.read();status=err.code;headers=dict(err.headers.items())
    row=dict(path=path,url=url,status=status,bytes=len(data),sha256=sha(data),headers=headers)
    if status==200:
        row['git_blob']=hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest()
        if presence:
            out=R/'receipts'/('presence-'+Path(path).name)
        else:out=R/path
        out.parent.mkdir(parents=True,exist_ok=True);out.write_bytes(data)
        if path.startswith('reductions/'):
            old=REPO/'.oma/erdos64-round9/external-replay'/path
            if not old.exists():old=REPO/'.oma/erdos64-round8/submission'/path
            row['matches_previous_source']=old.exists() and old.read_bytes()==data
        if path=='data/catalog.json':
            cat=json.loads(data);row['formal_conjectures']=cat['meta']['upstreamCommit']
            assert row['formal_conjectures']=='9097e2f90e66d2f6244209cb1c07f7120d17ec53'
    elif not (presence and status==404):
        records.append(row);(R/'receipts/PINNED-INPUTS.json').write_text(json.dumps({'pin':PIN,'complete':False,'records':records},indent=2)+'\n')
        print(json.dumps({'stopped':path,'http':status,'retry_after':headers.get('Retry-After')}),flush=True);raise SystemExit(1)
    records.append(row)
    (R/'receipts/PINNED-INPUTS.json').write_text(json.dumps({'pin':PIN,'complete':len(records)==len(tasks),'records':records},indent=2)+'\n')
    print(json.dumps({k:v for k,v in row.items() if k not in ['headers','url']}),flush=True)
