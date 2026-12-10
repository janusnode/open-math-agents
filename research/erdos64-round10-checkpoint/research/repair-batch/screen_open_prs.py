"""Final read-only Step0 screening, serial GH CLI fallback after connector429."""
from pathlib import Path
import datetime,json,re,subprocess,time
R=Path(__file__).resolve().parent;REPO=R.parents[2];WORK=REPO.parent
GH=WORK/'.oma-tools/bin/gh';OWNER='lefttosolve2/open-math-agents'
rows=json.loads((R/'receipts/INITIAL-SOURCE-BINDINGS.json').read_text())['sources']
counter=0;last=0
def api(endpoint,params=None):
    global counter,last
    delay=3-(time.monotonic()-last)
    if delay>0:time.sleep(delay)
    counter+=1
    args=[str(GH),'api','--include','--hostname','github.com','--method','GET',endpoint]
    for k,v in (params or {}).items():args+=['-f',k+'='+str(v)]
    proc=subprocess.run(args,text=True,capture_output=True,timeout=60);last=time.monotonic()
    raw=proc.stdout;parts=re.split(r'\r?\n\r?\n',raw,maxsplit=1)
    header=parts[0];body=parts[1] if len(parts)==2 else ''
    first=header.splitlines()[0] if header else '';m=re.search(r'HTTP/\S+\s+(\d+)',first);status=int(m[1]) if m else None
    headers={}
    for line in header.splitlines()[1:]:
        if ':' in line:
            k,v=line.split(':',1)
            if k.lower() in {'date','retry-after','x-ratelimit-remaining','x-ratelimit-reset','content-type','etag'}:headers[k]=v.strip()
    rec=dict(endpoint=endpoint,params=params,http=status,exit_code=proc.returncode,headers=headers)
    try:data=json.loads(body)
    except ValueError:data=None
    if proc.returncode or status!=200 or data is None:
        rec['stderr']=proc.stderr[-2000:];rec['response']=body[-2000:]
        (R/'receipts/OPEN-PR-SCREEN-STOP.json').write_text(json.dumps(rec,indent=2)+'\n')
        print(json.dumps({'stopped':endpoint,'http':status,'retry_after':next((v for k,v in headers.items() if k.lower()=='retry-after'),None)}),flush=True)
        raise SystemExit(1)
    return data,rec
result={'checked_at':datetime.datetime.now(datetime.timezone.utc).isoformat(),'method':'Sequential GH CLI fallback; connector had429; no mutations','complete':False,'targets':[]}
out=R/'receipts/OPEN-PR-SCREEN.json'
for row in rows:
    target=Path(row['path']).stem
    q='repo:'+OWNER+' is:pr is:open base:main in:title "'+target+'"'
    search,srec=api('search/issues',{'q':q,'advanced_search':'true','per_page':100})
    targetrow=dict(path=row['path'],query=q,search_receipt=srec,total_count=search.get('total_count'),incomplete_results=search.get('incomplete_results'),listed_candidates=len(search.get('items',[])),candidates=[],competitor_found=False,conclusive=True)
    if search.get('incomplete_results') or search.get('total_count',0)>len(search.get('items',[])):targetrow['conclusive']=False
    for item in search.get('items',[]):
        number=item['number'];meta,mrec=api('repos/'+OWNER+'/pulls/'+str(number))
        files=[];receipts=[];page=1
        while len(files)<meta['changed_files']:
            chunk,frec=api('repos/'+OWNER+'/pulls/'+str(number)+'/files',{'per_page':100,'page':page});receipts.append(frec);files+=chunk
            if len(chunk)<100:break
            page+=1
        paths=[x['filename'] for x in files if x.get('status')!='removed']
        complete=len(files)==meta['changed_files']
        exact=meta.get('state')=='open' and meta.get('base',{}).get('ref')=='main' and row['path'] in paths
        targetrow['candidates'].append(dict(pr=number,url=meta['html_url'],title=meta['title'],state=meta['state'],base=meta['base']['ref'],head=meta['head']['sha'],changed_files=meta['changed_files'],listed_files=len(files),paths=paths,files_complete=complete,exact_competitor=exact,metadata_receipt=mrec,file_receipts=receipts))
        if not complete:targetrow['conclusive']=False
        if exact:targetrow['competitor_found']=True;break
    result['targets'].append(targetrow);out.write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps({'target':target,'candidates':targetrow['listed_candidates'],'exact_competitor':targetrow['competitor_found'],'conclusive':targetrow['conclusive']}),flush=True)
result['complete']=len(result['targets'])==len(rows) and all(x['conclusive'] for x in result['targets']);result['api_requests']=counter
result['finished_at']=datetime.datetime.now(datetime.timezone.utc).isoformat();out.write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps({'screen_complete':result['complete'],'api_requests':counter}),flush=True)
