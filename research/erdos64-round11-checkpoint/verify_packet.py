"""Verify the manifest, public source hashes, and local checker results without network access."""
from pathlib import Path
import hashlib,json
R=Path(__file__).resolve().parent
sha=lambda b:hashlib.sha256(b).hexdigest()
read=lambda k:(R/k).read_bytes()
get=lambda k:json.loads(read(k))
files=get('PACKET-MANIFEST.json')['files']
for name,record in files.items():
 b=read(name)
 assert record=={'bytes':len(b),'sha256':sha(b)},name
sums={k:v['sha256'] for k,v in files.items()}
sums['PACKET-MANIFEST.json']=sha(read('PACKET-MANIFEST.json'))
assert read('SHA256SUMS.txt').decode()==''.join(h+'  '+n+'\n' for n,h in sorted(sums.items()))
def check(subdir,n):
 b=read(subdir+'/'+n)
 v=read('checker/'+Path(n).stem+'.verdict.json')
 r=get('checker/'+Path(n).stem+'.receipt.json')
 j=json.loads(v)
 assert r['file']==n==j['file'] and r['verdict_sha256']==sha(v)
 assert r['guard_ok'] and r['verdict']==j['verdict']=='accepted' and r['exit_code']==0
 assert r['source_sha256']==sha(b) and len(b)==r['source_bytes']<=524288
 assert not r['timeout'] and not r['memory_limited'] and 'sorryAx' not in j['log']
 return b
n=0
for pr in get('pull-requests.json'):
 assert pr['allFilesVerified'] and pr['user']=='janusnode'
 for path,rec in pr['files'].items():
  b=check('submitted',path)
  assert rec['source_sha256']==sha(b)
  assert rec['oid']==hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
  n+=1
mods=get('lean-receipts.json')
assert sorted(j['module'] for j in mods)==sorted(sum(get('build-order.json').values(),[]))
for j in mods:
 b=read('lean/'+j['module']+'.lean')
 assert sha(b)==j['source_sha256'] and j['source_bytes']==len(b) and j['status']=='passed'
 assert sha(j['log'].encode())==j['log_sha256'] and 'sorryAx' not in j['log']
assert all(line.split()[1]=='PASS' for line in read('girth18-replay.txt').decode().splitlines())
assert sorted(line.split()[0] for line in read('girth18-replay.txt').decode().splitlines())==sorted(get('build-order.json')['girth18'])
print('Verified',len(files),'hashes,',len(mods),'strict Lean results,',n,'submitted checker results')
