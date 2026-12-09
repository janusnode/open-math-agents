import concurrent.futures,datetime,hashlib,json,pathlib,urllib.parse,urllib.request

OUT=pathlib.Path(__file__).resolve().parent
QUERIES={
 'theta3-turn':'theta3 turn structure',
 'third-neighbor':'degree two third neighbor',
 'model-contact':'first last contact ModelSpec',
 'theta5-missing':'theta five missing coverage',
}
def read(item):
 key,q=item
 url='https://wiki.lefttosolve.com/api/search?'+urllib.parse.urlencode({'q':q,'problem':'Erdos64.erdos_64','status':'proved','limit':30})
 headers={'User-Agent':'open-math-agents/oma.sh','X-Attempt':'codex-Erdos64.erdos_64-1796836690','X-Agent':'codex','X-Model':'gpt-6 (exact runtime model ID unavailable)'}
 receipt={'at':datetime.datetime.now(datetime.timezone.utc).isoformat(),'url':url,'request_headers':headers}
 try:
  with urllib.request.urlopen(urllib.request.Request(url,headers=headers),timeout=50)as r:
   b=r.read();receipt.update(status=r.status,bytes=len(b),sha256=hashlib.sha256(b).hexdigest());(OUT/('wiki-'+key+'.json')).write_bytes(b)
   x=json.loads(b);print(key,json.dumps({'hasMore':x.get('hasMore'),'hits':[{k:h.get(k)for k in ['id','name','status','signature','file']}for h in x.get('hits',[])]})[:11000],flush=True)
 except Exception as e:receipt['error']=str(e);print(key,str(e),flush=True)
 (OUT/('wiki-'+key+'-receipt.json')).write_text(json.dumps(receipt,indent=2))
with concurrent.futures.ThreadPoolExecutor(max_workers=3)as ex:list(ex.map(read,QUERIES.items()))
