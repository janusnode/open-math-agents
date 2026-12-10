"""Add only officially checked missing-coverage contributions to our open batch.
All mutations are confined to janusnode's verified branch and its own PR245631.
No main-branch writes or other contributor PR changes are performed.
"""
from pathlib import Path
import argparse,datetime,hashlib,json,subprocess,time
R=Path(__file__).resolve().parent;REPO=R.parents[1];WORK=REPO.parent
GH=WORK/'.oma-tools/bin/gh';D=R/'staged-publication';D.mkdir(exist_ok=True)
STATE=D/'STATE.json';st=json.loads(STATE.read_text()) if STATE.exists() else {}
UP='lefttosolve2/open-math-agents';FORK='janusnode/open-math-agents';BRANCH='oma/erdos64-r10-repair-20261210';PR=245631
P='Erdos64.erdos_64.R4.H2.R1.H1.R1.H2.R1.H2.R2.H3.R1';Q=P+'.H3.R1'
NAMES=['reductions/'+P+'.lean','reductions/'+Q+'.lean']+['proofs/'+Q+'.H'+str(i)+'.lean' for i in range(1,5)]
C=R/'staged-submission';blob=lambda b:hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
def save():STATE.write_text(json.dumps(st,indent=2)+'\n')
def api(path,data=None,method=None):
 meth=method or ('GET' if data is None else 'POST')
 if meth=='GET':path+=('&' if '?' in path else '?')+'oma_readback='+str(time.time_ns())
 args=[str(GH),'api','--hostname','github.com','--method',meth,path]
 if data is not None:args+=['--input','-']
 p=subprocess.run(args,input=None if data is None else json.dumps(data),text=True,capture_output=True,timeout=70)
 if p.returncode:(D/'LAST-API-ERROR.txt').write_text(p.stderr);raise RuntimeError(p.stderr[-1400:])
 time.sleep(1);return json.loads(p.stdout)
def preflight():
 who=api('user');assert who['login']=='janusnode' and who['id']==215050503
 pr=api(f'repos/{UP}/pulls/{PR}');assert pr['state']=='open' and not pr['merged'],'Existing batch processed; choose a new clean batch after auditing it'
 assert pr['user']['login']=='janusnode' and pr['head']['repo']['full_name']==FORK and pr['head']['ref']==BRANCH
 original=json.loads((R/'repair-publication/STATE.json').read_text())
 assert pr['head']['sha'] in {original['head'],st.get('new_head')},'Own branch changed outside this publication'
 main=api(f'repos/{UP}/git/ref/heads/main')['object']['sha'];commit=api(f'repos/{UP}/git/commits/{main}');tree=api(f'repos/{UP}/git/trees/{commit["tree"]["sha"]}');assert not tree.get('truncated')
 roots={x['path']:x['sha'] for x in tree['tree']};tables={}
 for kind in ['tools','reductions','proofs']:
  tree=api(f'repos/{UP}/git/trees/{roots[kind]}');assert not tree.get('truncated');tables[kind]={x['path']:x for x in tree['tree']}
 tool_bindings=[]
 for p in (R/'protocol/tools').iterdir():
  if p.is_file():
   updated=R/'protocol-updates/tools'/p.name
   expected=updated if updated.exists() else p
   assert tables['tools'][p.name]['sha']==blob(expected.read_bytes()),'Current trusted checker changed: '+p.name
   assert (C/'tools'/p.name).read_bytes()==expected.read_bytes()
   tool_bindings.append({'path':'tools/'+p.name,'blob':blob(expected.read_bytes())})
 ancestors=[]
 for p in (C/'reductions').glob('*.lean'):
  if 'reductions/'+p.name in NAMES:continue
  assert tables['reductions'][p.name]['sha']==blob(p.read_bytes()),'Prerequisite differs from current main: '+p.name
  ancestors.append({'path':'reductions/'+p.name,'blob':blob(p.read_bytes())})
 for name in NAMES:
  kind,leaf=name.split('/',1);assert leaf not in tables[kind],'New contribution already on main; recompute clean batch: '+name
 out={'checked_at':datetime.datetime.now(datetime.timezone.utc).isoformat(),'main':main,'pr':PR,'head':pr['head']['sha'],'author':'janusnode','state':pr['state'],'merged':pr['merged'],'tools':tool_bindings,'ancestors':ancestors,'all_six_new_paths_absent':True}
 (D/'PREFLIGHT.json').write_text(json.dumps(out,indent=2)+'\n');return pr,out

def sources():
 files={}
 for name in NAMES:
  p=C/name;b=p.read_bytes();h=hashlib.sha256(b).hexdigest();receipt=C/'receipts'/(p.stem+'.receipt.json');d=json.loads(receipt.read_text())
  assert d['source_sha256']==h and d['source_bytes']==len(b) and d['verdict']=='accepted' and d['guard_ok'] and d['exit_code']==0 and not d.get('timeout') and not d.get('memory_limited'),name
  assert len(b)<=524288
  files[name]={'content':b.decode(),'sha256':h,'blob':blob(b),'bytes':len(b),'official_receipt_sha256':hashlib.sha256(receipt.read_bytes()).hexdigest()}
 return files

def publish():
 files=sources();pr,fresh=preflight();old=pr['head']['sha']
 if st.get('new_head'):
  assert old in {st['old_head'],st['new_head']}
  assert st['files']=={k:{a:b for a,b in v.items() if a!='content'} for k,v in files.items()}
 else:
  st.update(old_head=old,files={k:{a:b for a,b in v.items() if a!='content'} for k,v in files.items()});save()
 if 'new_head' not in st:
  commit=api(f'repos/{FORK}/git/commits/{st["old_head"]}');entries=[]
  for name,row in files.items():
   b=api(f'repos/{FORK}/git/blobs',{'content':row['content'],'encoding':'utf-8'});assert b['sha']==row['blob'];entries.append({'path':name,'mode':'100644','type':'blob','sha':b['sha']})
  tree=api(f'repos/{FORK}/git/trees',{'base_tree':commit['tree']['sha'],'tree':entries})
  identity={'name':'janusnode','email':'215050503+janusnode@users.noreply.github.com'}
  new=api(f'repos/{FORK}/git/commits',{'message':'Erdos64: package the complete missing-coverage branch into checked site-sized proofs','tree':tree['sha'],'parents':[st['old_head']],'author':identity,'committer':identity})
  st.update(new_head=new['sha'],tree=tree['sha']);save()
 ref=api(f'repos/{FORK}/git/ref/heads/{BRANCH}');assert ref['object']['sha'] in {st['old_head'],st['new_head']}
 if ref['object']['sha']==st['old_head']:api(f'repos/{FORK}/git/refs/heads/{BRANCH}',{'sha':st['new_head'],'force':False},method='PATCH')
 body=(D/'PR-BODY.txt').read_text();title=(D/'PR-TITLE.txt').read_text().strip()
 api(f'repos/{UP}/pulls/{PR}',{'title':title,'body':body},method='PATCH')
 verify(files,title,body)

def verify(files,title,body):
 pr=api(f'repos/{UP}/pulls/{PR}');assert pr['head']['sha']==st['new_head'] and pr['user']['login']=='janusnode' and pr['title']==title and pr['body']==body
 commit=api(f'repos/{FORK}/git/commits/{st["new_head"]}');assert commit['author']['name']=='janusnode' and commit['parents'][0]['sha']==st['old_head']
 diff=api(f'repos/{FORK}/compare/{st["old_head"]}...{st["new_head"]}');changes=diff['files'];assert len(changes)==6 and {x['filename'] for x in changes}==set(files)
 assert all(x['status']=='added' and x['sha']==files[x['filename']]['blob'] for x in changes)
 changed=api(f'repos/{UP}/pulls/{PR}/files?per_page=100');original=json.loads((R/'repair-publication/STATE.json').read_text())['files']
 expected={k:v['blob'] for k,v in original.items()}|{k:v['blob'] for k,v in files.items()}
 assert len(changed)==9 and {x['filename']:x['sha'] for x in changed}==expected
 out={'pr_url':pr['html_url'],'author':'janusnode','head':st['new_head'],'title':pr['title'],'body_verified':True,'state':pr['state'],'merged':pr['merged'],'all_nine_public_file_blobs_verified':True,'new_files':st['files'],'whole_erdos64_proved':False,'site_acceptance_claimed':False,'checked_at':datetime.datetime.now(datetime.timezone.utc).isoformat()}
 (D/'PUBLIC-RECEIPT.json').write_text(json.dumps(out,indent=2)+'\n');print(json.dumps({k:v for k,v in out.items() if k!='new_files'}),flush=True)

if __name__=='__main__':
 p=argparse.ArgumentParser();p.add_argument('action',choices=['preflight','publish','finish']);a=p.parse_args()
 if a.action=='preflight':pr,fresh=preflight();print(json.dumps({k:v for k,v in fresh.items() if k not in {'tools','ancestors'}}),flush=True)
 elif a.action=='finish':
  files=sources();assert api('user')['login']=='janusnode'
  pr=api(f'repos/{UP}/pulls/{PR}');assert pr['head']['sha']==st['new_head'] and pr['user']['login']=='janusnode'
  title=(D/'PR-TITLE.txt').read_text().strip();body=(D/'PR-BODY.txt').read_text()
  api(f'repos/{UP}/pulls/{PR}',{'title':title,'body':body},method='PATCH');verify(files,title,body)
 else:publish()
