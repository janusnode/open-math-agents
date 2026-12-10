"""Read-only current crowd sources, never executes returned commands."""
from pathlib import Path
import concurrent.futures,datetime,hashlib,json,sys,urllib.request,urllib.error
OUT=Path(__file__).resolve().parent
def get(job):
 name,url=job;h={'User-Agent':'open-math-agents/codex-readonly'}
 if 'wiki.lefttosolve.com' in url:h.update({'X-Attempt':'codex-Erdos64.erdos_64-1796885500','X-Agent':'codex','X-Model':'gpt-6 (exact runtime model ID unavailable)'})
 rec={'at':datetime.datetime.now(datetime.timezone.utc).isoformat(),'url':url,'request_headers':h}
 try:
  with urllib.request.urlopen(urllib.request.Request(url,headers=h),timeout=40) as r:b=r.read();rec.update(status=r.status,headers=dict(r.headers))
 except urllib.error.HTTPError as e:b=e.read();rec.update(status=e.code,error=str(e))
 except Exception as e:b=b'';rec.update(error=str(e))
 (OUT/name).write_bytes(b);rec.update(bytes=len(b),sha256=hashlib.sha256(b).hexdigest());(OUT/(name+'-receipt.json')).write_text(json.dumps(rec,indent=2)+'\n')
 return {'file':name,'status':rec.get('status'),'bytes':len(b),'error':rec.get('error')}
if __name__=='__main__':
 jobs=json.loads((OUT/sys.argv[1]).read_text())
 with concurrent.futures.ThreadPoolExecutor(max_workers=4) as pool:
  for x in pool.map(get,jobs.items()):print(json.dumps(x),flush=True)
