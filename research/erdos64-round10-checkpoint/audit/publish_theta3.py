"""Append exactly the three officially checked theta3 files to our same batch.
Uses Git transport for content, small API calls for metadata and public readback.
"""
from pathlib import Path
import argparse,datetime,hashlib,importlib.util,json,os,shlex,subprocess
R=Path(__file__).resolve().parent;D=R/'theta3-publication';D.mkdir(exist_ok=True);S=D/'STATE.json';state=json.loads(S.read_text()) if S.exists() else {}
sp=importlib.util.spec_from_file_location('pub',R/'append_staged.py');m=importlib.util.module_from_spec(sp);sp.loader.exec_module(m)
GIT='/Library/Developer/CommandLineTools/usr/bin/git';GD=R/'submission-upload.git';ENV=dict(os.environ,GIT_NO_LAZY_FETCH='1');ENV['PATH']=str(m.GH.parent)+os.pathsep+ENV.get('PATH','')
P=m.P+'.H1.R1';NAMES=['reductions/'+P+'.lean','reductions/'+P+'.H2.R1.lean','proofs/'+P+'.H1.lean'];OLD='4394e742ecdcc6ab493f100a2f9a61086beccc11'
blob=m.blob

def git(args,input=None,timeout=120):
 p=subprocess.run([GIT,'--git-dir='+str(GD),*args],input=input,capture_output=True,env=ENV,timeout=timeout)
 if p.returncode:raise RuntimeError(p.stderr.decode(errors='replace')[-1500:])
 return p.stdout.decode().strip()
def ls(ref):
 out={}
 for line in git(['ls-tree',ref]).splitlines():
  meta,name=line.split('\t',1);mode,kind,oid=meta.split();out[name]=(mode,kind,oid)
 return out
def mk(rows):
 order=sorted(rows.items(),key=lambda x:(x[0]+('/' if x[1][1]=='tree' else '')).encode())
 data=b''.join((mode.lstrip('0')+' '+name).encode()+b'\0'+bytes.fromhex(oid) for name,(mode,kind,oid) in order)
 return git(['hash-object','-t','tree','-w','--stdin'],data)
def sources():
 out={}
 for name in NAMES:
  p=m.C/name;b=p.read_bytes();h=hashlib.sha256(b).hexdigest();rec=m.C/'receipts'/(p.stem+'.receipt.json');d=json.loads(rec.read_text())
  assert d['source_sha256']==h and d['verdict']=='accepted' and d['guard_ok'] and d['exit_code']==0 and not d.get('memory_limited') and not d.get('timeout') and len(b)<=524288
  out[name]={'sha256':h,'blob':blob(b),'bytes':len(b),'receipt_sha256':hashlib.sha256(rec.read_bytes()).hexdigest()}
 return out

def preflight(files):
 who=m.api('user');assert who['login']=='janusnode' and who['id']==215050503
 pr=m.api(f'repos/{m.UP}/pulls/{m.PR}');assert pr['state']=='open' and not pr['merged'],'Audit processed batch before choosing next PR'
 assert pr['user']['login']=='janusnode' and pr['head']['sha'] in {OLD,state.get('head')}
 git(['-c','http.version=HTTP/1.1','fetch','--depth=1','--filter=blob:none','--no-tags','https://github.com/'+m.UP+'.git','+refs/heads/main:refs/heads/audit-main'],timeout=180)
 main=git(['rev-parse','refs/heads/audit-main']);root=ls(main);tables={k:ls(root[k][2]) for k in ['proofs','reductions','tools']}
 tools=[]
 for p in (R/'protocol/tools').iterdir():
  if not p.is_file():continue
  newer=R/'protocol-updates/tools'/p.name;expected=newer if newer.exists() else p
  assert tables['tools'][p.name][2]==blob(expected.read_bytes()),'Trusted tool changed: '+p.name
  assert (m.C/'tools'/p.name).read_bytes()==expected.read_bytes();tools.append({'path':'tools/'+p.name,'blob':blob(expected.read_bytes())})
 own=ls(OLD);own_red=ls(own['reductions'][2]);ancestors=[]
 for p in (m.C/'reductions').glob('*.lean'):
  name='reductions/'+p.name
  if name in files:continue
  h=blob(p.read_bytes());on_main=tables['reductions'].get(p.name)
  if on_main:assert on_main[2]==h,'Current main ancestor differs: '+name;where='main'
  else:assert own_red.get(p.name,('', '', ''))[2]==h,'Ancestor not in main or our existing batch: '+name;where='existing batch'
  ancestors.append({'file':name,'blob':h,'where':where})
 for name in files:
  kind,leaf=name.split('/',1);assert leaf not in tables[kind],'New path already on main: '+name
 (D/'PREFLIGHT.json').write_text(json.dumps({'main':main,'pr_head':pr['head']['sha'],'author':'janusnode','tools':tools,'ancestors':ancestors,'new_paths_absent':True,'checked_at':datetime.datetime.now(datetime.timezone.utc).isoformat()},indent=2)+'\n')
 print(json.dumps({'preflight_main':main,'new_files':len(files),'existing_batch_head':OLD}),flush=True)

def prepare(files):
 if state:
  assert state['files']==files and state['parent']==OLD;return
 root=ls(OLD);assert mk(root)==git(['rev-parse',OLD+'^{tree}']);groups={k:ls(root[k][2]) for k in ['proofs','reductions']}
 for kind,rows in groups.items():assert mk(rows)==root[kind][2]
 for name,row in files.items():
  kind,leaf=name.split('/',1);assert leaf not in groups[kind];oid=git(['hash-object','-w','--stdin'],(m.C/name).read_bytes());assert oid==row['blob'];groups[kind][leaf]=('100644','blob',oid)
 for k,v in groups.items():root[k]=('040000','tree',mk(v))
 tree=mk(root);ENV.update(GIT_AUTHOR_NAME='janusnode',GIT_AUTHOR_EMAIL='215050503+janusnode@users.noreply.github.com',GIT_COMMITTER_NAME='janusnode',GIT_COMMITTER_EMAIL='215050503+janusnode@users.noreply.github.com')
 head=git(['commit-tree',tree,'-p',OLD],b'Erdos64: faithfully normalize covered theta3 to three concrete cases\n')
 assert set(git(['diff-tree','--no-renames','--no-commit-id','--name-only','-r',OLD,head]).splitlines())==set(files)
 state.update(parent=OLD,head=head,tree=tree,files=files);S.write_text(json.dumps(state,indent=2)+'\n');print(json.dumps({'prepared_head':head,'files':len(files)}),flush=True)
def push():
 helper='!'+shlex.quote(str(m.GH))+' auth git-credential'
 print(git(['-c','http.version=HTTP/1.1','-c','http.postBuffer=104857600','-c','credential.helper=','-c','credential.helper='+helper,'push','--porcelain','https://github.com/'+m.FORK+'.git',state['head']+':refs/heads/'+m.BRANCH],timeout=180),flush=True)
 (D/'GIT-PUSH-RECEIPT.json').write_text(json.dumps({'head':state['head'],'parent':OLD,'fast_forward_only':True,'status':'Git upload complete; metadata/source API readback required'},indent=2)+'\n')
def finish(files):
 title=(D/'PR-TITLE.txt').read_text().strip();body=(D/'PR-BODY.txt').read_text();m.api(f'repos/{m.UP}/pulls/{m.PR}',{'title':title,'body':body},method='PATCH')
 pr=m.api(f'repos/{m.UP}/pulls/{m.PR}');assert pr['head']['sha']==state['head'] and pr['user']['login']=='janusnode' and pr['title']==title and pr['body']==body
 commit=m.api(f'repos/{m.FORK}/git/commits/{state["head"]}');assert commit['author']['name']=='janusnode' and commit['parents'][0]['sha']==OLD
 expected={k:v['blob'] for k,v in json.loads((R/'repair-publication/STATE.json').read_text())['files'].items()}
 expected|={k:v['blob'] for k,v in json.loads((R/'staged-publication/STATE.json').read_text())['files'].items()};expected|={k:v['blob'] for k,v in files.items()}
 changed=m.api(f'repos/{m.UP}/pulls/{m.PR}/files?per_page=100');assert len(changed)==12 and {x['filename']:x['sha'] for x in changed}==expected
 out={'pr_url':pr['html_url'],'head':state['head'],'author':'janusnode','title':title,'body_verified':True,'all_twelve_public_file_blobs_verified':True,'state':pr['state'],'merged':pr['merged'],'site_acceptance_claimed':False,'whole_erdos64_proved':False,'covered_theta3_cases_remaining':3,'files':files,'checked_at':datetime.datetime.now(datetime.timezone.utc).isoformat()};(D/'PUBLIC-RECEIPT.json').write_text(json.dumps(out,indent=2)+'\n');print(json.dumps({k:v for k,v in out.items() if k!='files'}),flush=True)

if __name__=='__main__':
 p=argparse.ArgumentParser();p.add_argument('action',choices=['prepare','push','finish']);a=p.parse_args();files=sources()
 if a.action=='prepare':preflight(files);prepare(files)
 elif a.action=='push':push()
 else:finish(files)
