"""Git-transport fallback for an API blob-upload rate limit.
Only fast-forwards our exact verified repair branch; preserves all prior content.
"""
from pathlib import Path
import hashlib,importlib.util,json,os,shlex,subprocess
R=Path(__file__).resolve().parent;WORK=R.parents[2].parent
sp=importlib.util.spec_from_file_location('pub',R/'append_staged.py');m=importlib.util.module_from_spec(sp);sp.loader.exec_module(m)
GIT='/Library/Developer/CommandLineTools/usr/bin/git';GD=R/'submission-upload.git';files=m.sources();state=m.st;old=state['old_head']
ENV=dict(os.environ,GIT_NO_LAZY_FETCH='1');ENV['PATH']=str(m.GH.parent)+os.pathsep+ENV.get('PATH','')
def git(args,input=None,timeout=120):
 p=subprocess.run([GIT,'--git-dir='+str(GD),*args],input=input,capture_output=True,env=ENV,timeout=timeout)
 if p.returncode:raise RuntimeError(p.stderr.decode(errors='replace')[-1800:])
 return p.stdout.decode().strip()
if not GD.exists():
 p=subprocess.run([GIT,'init','--bare',str(GD)],capture_output=True);assert p.returncode==0
 git(['config','remote.origin.url','https://github.com/'+m.FORK+'.git']);git(['config','remote.origin.promisor','true']);git(['config','remote.origin.partialclonefilter','blob:none'])
if not state.get('new_head'):
 try:already=git(['rev-parse','--verify','refs/heads/fetched-parent'])
 except RuntimeError:already=None
 if already!=old:git(['-c','http.version=HTTP/1.1','fetch','--depth=1','--filter=blob:none','--no-tags','origin','refs/heads/'+m.BRANCH+':refs/heads/fetched-parent'],timeout=180)
 assert git(['rev-parse','refs/heads/fetched-parent'])==old
 def ls(ref):
  rows={}
  for line in git(['ls-tree',ref]).splitlines():
   meta,name=line.split('\t',1);mode,kind,oid=meta.split();rows[name]=(mode,kind,oid)
  return rows
 def mk(rows):
  # Write the standard Git tree object directly. mktree's type probes can
  # hydrate each missing promisor blob even with --missing on this Git build.
  ordered=sorted(rows.items(),key=lambda x:(x[0]+('/' if x[1][1]=='tree' else '')).encode())
  data=b''.join((mode.lstrip('0')+' '+name).encode()+b'\0'+bytes.fromhex(oid) for name,(mode,kind,oid) in ordered)
  return git(['hash-object','-t','tree','-w','--stdin'],data)
 root=ls(old);assert git(['rev-parse',old+'^{tree}'])==json.loads((R/'repair-publication/STATE.json').read_text())['tree']
 groups={kind:ls(root[kind][2]) for kind in ['proofs','reductions']}
 assert mk(root)==git(['rev-parse',old+'^{tree}'])
 for kind,rows in groups.items():assert mk(rows)==root[kind][2],kind
 for name,row in files.items():
  kind,leaf=name.split('/',1);assert leaf not in groups[kind];b=(m.C/name).read_bytes();oid=git(['hash-object','-w','--stdin'],b);assert oid==row['blob'];groups[kind][leaf]=('100644','blob',oid)
 for kind,rows in groups.items():root[kind]=('040000','tree',mk(rows))
 tree=mk(root);ENV.update(GIT_AUTHOR_NAME='janusnode',GIT_AUTHOR_EMAIL='215050503+janusnode@users.noreply.github.com',GIT_COMMITTER_NAME='janusnode',GIT_COMMITTER_EMAIL='215050503+janusnode@users.noreply.github.com')
 head=git(['commit-tree',tree,'-p',old],b'Erdos64: package the complete checked missing-coverage branch\n')
 changed=git(['diff-tree','--no-renames','--no-commit-id','--name-only','-r',old,head]).splitlines();assert set(changed)==set(files)
 state.update(new_head=head,tree=tree,git_transport_fallback=True);m.save();print(json.dumps({'prepared_head':head,'parent':old,'new_files':len(files)}),flush=True)
head=state['new_head'];helper='!'+shlex.quote(str(m.GH))+' auth git-credential'
args=['-c','http.version=HTTP/1.1','-c','http.postBuffer=104857600','-c','credential.helper=','-c','credential.helper='+helper,'push','--porcelain','https://github.com/'+m.FORK+'.git',head+':refs/heads/'+m.BRANCH]
print(git(args,timeout=180),flush=True)
(R/'staged-publication/GIT-PUSH-RECEIPT.json').write_text(json.dumps({'head':head,'parent':old,'branch':m.BRANCH,'fast_forward_only':True,'new_files':list(files),'status':'git push completed; API/title/body/source readback still required'},indent=2)+'\n')
