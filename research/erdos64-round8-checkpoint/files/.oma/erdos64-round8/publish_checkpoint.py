"""Share a sealed, privacy-checked source checkpoint on a separate own branch.

Never changes the existing proof PR branch and never opens a new PR. All
payload bytes must already belong to the sealed verified portable checkpoint.
"""
from pathlib import Path
import argparse,hashlib,io,json,os,re,subprocess,sys,datetime,zipfile,time

R=Path(__file__).resolve().parent;REPO=R.parents[1];WORK=REPO.parent
PACK=WORK/'audits/erdos64-december7-round7-native';GD=R.parent/'erdos64-round4/upload.git'
GH=WORK/'.oma-tools/bin/gh';FORK='janusnode/open-math-agents'
BRANCH='oma/e64-round7-support-20261207';PREFIX='research/erdos64-round7-checkpoint/'
STATE=R/'submission/support-publication-state.json'
st=json.loads(STATE.read_text()) if STATE.exists() else {}
sha=lambda b:hashlib.sha256(b).hexdigest()
blob=lambda b:hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
def api(endpoint):
 endpoint+=('&' if '?' in endpoint else '?')+'oma_readback='+str(time.time_ns())
 p=subprocess.run([str(GH),'api','--hostname','github.com',endpoint],text=True,capture_output=True,timeout=60)
 if p.returncode:raise RuntimeError(p.stderr[-1800:])
 return json.loads(p.stdout)
def git(args,env=None,input=None,timeout=90):
 p=subprocess.run(['git','--git-dir='+str(GD)]+args,env=env,text=True,input=input,capture_output=True,timeout=timeout)
 if p.returncode:raise RuntimeError(p.stderr[-1800:])
 return p.stdout.strip()
def save():STATE.write_text(json.dumps(st,indent=2)+'\n')
def packet():
 m=json.loads((PACK/'PACKET-MANIFEST.json').read_text())
 p=subprocess.run([sys.executable,str(PACK/'verify_packet.py')],text=True,capture_output=True,timeout=60)
 assert p.returncode==0,p.stdout+p.stderr
 names=set(m['files'])|{'PACKET-MANIFEST.json','SHA256SUMS.txt'}
 assert {p.relative_to(PACK).as_posix() for p in PACK.rglob('*') if p.is_file()}==names
 def privacy(n,b):
  assert not re.search(rb'/Users/[A-Za-z0-9_.-]+/|/private/tmp/[A-Za-z0-9_.-]+',b),'Local path in public payload '+n
  assert not re.search(rb'(?i)\b(?:github_pat_[A-Za-z0-9_]+|gh[pousr]_[A-Za-z0-9]{20,})\b',b),'Token-like payload '+n
 for n in names:
  path=PACK/n;assert not path.is_symlink()
  if path.suffix=='.zip':
   with zipfile.ZipFile(io.BytesIO(path.read_bytes())) as z:
    for inner in z.namelist():privacy(n+':'+inner,z.read(inner))
  else:privacy(n,path.read_bytes())
 return {PREFIX+n:blob((PACK/n).read_bytes()) for n in sorted(names)},m
def prepare(blobs,m):
 receipt=json.loads((R/'submission/public-receipt.json').read_text())
 parent=receipt['head'];assert parent==m['head']
 assert api('user')['login']=='janusnode'
 assert api('repos/lefttosolve2/open-math-agents/pulls/202097')['head']['sha']==parent
 if st:
  assert st['git_blobs']==blobs and st['parent']==parent;return
 assert git(['ls-tree',parent,'--',PREFIX.rstrip('/')])=='','Checkpoint directory already exists'
 env=dict(os.environ,GIT_INDEX_FILE=str(R/'submission/support-final.index'),GIT_NO_LAZY_FETCH='1')
 git(['read-tree',parent],env)
 names=list(blobs)
 paths=''.join(json.dumps(str(PACK/n.removeprefix(PREFIX)))+'\n' for n in names)
 computed=git(['hash-object','-w','--no-filters','--stdin-paths'],env,input=paths).splitlines()
 assert computed==[blobs[n] for n in names]
 assert all('\n' not in n and '\t' not in n for n in names)
 git(['update-index','--add','--index-info'],env,input=''.join('100644 '+blobs[n]+'\t'+n+'\n' for n in names))
 tree=git(['write-tree','--missing-ok'],env)
 env.update(GIT_AUTHOR_NAME='janusnode',GIT_AUTHOR_EMAIL='215050503+janusnode@users.noreply.github.com',GIT_COMMITTER_NAME='janusnode',GIT_COMMITTER_EMAIL='215050503+janusnode@users.noreply.github.com')
 head=git(['commit-tree',tree,'-p',parent],env,input='Erdos64: share bounded round8 packaging and explicit verification status\n')
 assert set(git(['diff-tree','--no-commit-id','--name-only','-r',parent,head]).splitlines())==set(blobs)
 st.update(parent=parent,head=head,tree=tree,git_blobs=blobs,packet_manifest_sha256=sha((PACK/'PACKET-MANIFEST.json').read_bytes()),branch=BRANCH);save()
 print(json.dumps({'prepared_support_head':head,'files':len(blobs)}),flush=True)
def push(blobs,m):
 assert st['git_blobs']==blobs and st['parent']==m['head']
 refs=api('repos/'+FORK+'/git/matching-refs/heads/'+BRANCH)
 assert len(refs)<=1 and all(x['ref']=='refs/heads/'+BRANCH and x['object']['sha']==st['head'] for x in refs),'Existing support branch changed'
 if not refs:
  env=dict(os.environ,GIT_NO_LAZY_FETCH='1')
  print(git(['-c','push.negotiate=true','push','--porcelain','https://github.com/'+FORK+'.git',st['head']+':refs/heads/'+BRANCH],env,timeout=150),flush=True)
 assert api('repos/'+FORK+'/git/ref/heads/'+BRANCH)['object']['sha']==st['head']
 commit=api('repos/'+FORK+'/git/commits/'+st['head']);assert commit['tree']['sha']==st['tree'] and commit['author']['name']=='janusnode'
 root=api('repos/'+FORK+'/git/trees/'+st['tree'])
 research=next(e['sha'] for e in root['tree'] if e['path']=='research')
 sub=api('repos/'+FORK+'/git/trees/'+research)
 checkpoint=next(e['sha'] for e in sub['tree'] if e['path']==PREFIX.rstrip('/').rsplit('/',1)[-1])
 tree=api('repos/'+FORK+'/git/trees/'+checkpoint+'?recursive=1');assert not tree.get('truncated')
 actual={PREFIX+e['path']:e['sha'] for e in tree['tree'] if e['type']=='blob'}
 assert actual==blobs and all(e['mode']=='100644' for e in tree['tree'] if e['type']=='blob')
 proof_pr=api('repos/lefttosolve2/open-math-agents/pulls/202097')
 assert proof_pr['head']['sha']==st['parent'],'Existing proof PR changed'
 receipt=dict(st,proof_pr_snapshot={'state':proof_pr['state'],'merged':proof_pr['merged'],'head':proof_pr['head']['sha'],'url':proof_pr['html_url']},verified_at=datetime.datetime.now(datetime.timezone.utc).isoformat(),
   source_url='https://github.com/'+FORK+'/tree/'+st['head']+'/'+PREFIX.rstrip('/'),
   status='Public source/checkpoint sharing; see native proof status and current proof PR snapshot', native_graph_proof_checked=m['whole_theta2_graph_theorem_checked'], whole_erdos64_proved=False)
 (R/'submission/support-public-receipt.json').write_text(json.dumps(receipt,indent=2)+'\n')
 print(json.dumps({'source_url':receipt['source_url'],'files':len(blobs),'proof_pr_unchanged':True}),flush=True)
def main():
 p=argparse.ArgumentParser();p.add_argument('action',choices=['prepare','push']);a=p.parse_args()
 blobs,m=packet();{'prepare':prepare,'push':push}[a.action](blobs,m)
if __name__=='__main__':main()
