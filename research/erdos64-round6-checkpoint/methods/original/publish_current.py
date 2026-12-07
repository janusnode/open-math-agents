"""Publish only the checked flat ten-file update to the existing janusnode PR."""
from pathlib import Path
import argparse,datetime,hashlib,json,os,subprocess,sys
R=Path(__file__).resolve().parent;S=R/'submission';P=R.parent/'erdos64-round5/submission';GD=R.parent/'erdos64-round4/upload.git'
GH=R.parents[2]/'.oma-tools/bin/gh';UP='lefttosolve2/open-math-agents';FORK='janusnode/open-math-agents';PR=202097
BRANCH='oma/batch-e64-cayley555-20261205T231604Z-current';OLDHEAD='4e235468f63ae96b2351d39b24b6a5c3e5417c5c'
RID='Erdos64.erdos_64.R4.H2.R1.H1.R1.H2.R1.H2.R2';RED='reductions/'+RID+'.lean';REMOVED='reductions/'+RID+'.H3.R1.lean'
STATE=S/'publication-state.json';st=json.loads(STATE.read_text()) if STATE.exists() else {}
def save():STATE.write_text(json.dumps(st,indent=2)+'\n')
def sha(b):return hashlib.sha256(b).hexdigest()
def blob(b):return hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
def api(ep,method='GET',data=None):
    args=[str(GH),'api','--hostname','github.com','--method',method,ep]
    if data is not None:
        p=S/'github-request.json';p.write_text(json.dumps(data,ensure_ascii=False));args+=['--input',str(p)]
    p=subprocess.run(args,text=True,capture_output=True,timeout=90)
    if p.returncode:raise RuntimeError((p.stderr+'\n'+p.stdout)[-2500:])
    return json.loads(p.stdout)
def git(args,env=None,input=None,timeout=120):
    p=subprocess.run(['git','--git-dir='+str(GD)]+args,text=True,capture_output=True,env=env,input=input,timeout=timeout)
    if p.returncode:raise RuntimeError(p.stderr[-2500:] or p.stdout[-2500:])
    return p.stdout.strip()
def at(commit,name):
    row=git(['ls-tree',commit,'--',name]);return row.split()[2] if row else None
def sources():
    prior=json.loads((P/'public-receipt.json').read_text());m=dict(prior['source_sha256'])
    assert prior['head']==OLDHEAD and len(m)==11;del m[REMOVED]
    fresh=json.loads((S/'flat-reduction-source-manifest.json').read_text());assert set(fresh)=={RED};m.update(fresh)
    b=json.loads((S/'acceptance-bindings.json').read_text())
    fresh_names=[RED]+['proofs/'+RID+'.'+h+'.lean' for h in ('H1','H2','H4')]
    prior_bindings=json.loads((P/'combined-acceptance-bindings.json').read_text())
    assert sum(n.startswith('proofs/') for n in m)==6 and sum(n.startswith('reductions/') for n in m)==4
    assert all(n.startswith(('proofs/Erdos64.erdos_64.R4.','reductions/Erdos64.erdos_64.R4.')) and n.endswith('.lean') for n in m)
    for name in m:
        path=S/name if name==RED else P/name;raw=path.read_bytes();assert sha(raw)==m[name],name
        if name!=RED:
            assert blob(raw)==prior['git_blobs'][name],name
            target=S/name;target.parent.mkdir(parents=True,exist_ok=True)
            if target.exists():assert target.read_bytes()==raw
            else:target.write_bytes(raw)
        if name not in fresh_names:
            rec=prior_bindings[name];vp=R.parents[1]/rec['verdict_path'];v=json.loads(vp.read_text())
            assert rec['source_sha256']==m[name] and rec['verdict_sha256']==sha(vp.read_bytes()),name
            assert v.get('ok') is True and v.get('verdict')=='accepted' and v.get('file')==name,name
    for name in fresh_names:
        rec=b[name];vp=S/rec['verdict'];v=json.loads(vp.read_text())
        assert rec['source_sha256']==m[name] and rec['verdict_sha256']==sha(vp.read_bytes())
        assert rec['checker_returncode']==0 and rec['fresh_output'] and rec['post_source_hash_verified']
        assert v.get('ok') is True and v.get('verdict')=='accepted' and v.get('file')==name
        if name!=RED:assert rec['dependency_source_hashes'][RED]==m[RED],'Proof checked against another parent'
    assert len(m)==10
    (S/'candidate-manifest.json').write_text(json.dumps(m,indent=2)+'\n')
    return m
def pr():
    q=api('repos/'+UP+'/pulls/'+str(PR))
    assert q['user']['login']=='janusnode' and q['state']=='open' and not q['draft']
    assert q['base']['ref']=='main' and q['head']['ref']==BRANCH and q['head']['repo']['full_name']==FORK
    return q
def prepare(m):
    u=api('user');assert (u['login'],u['id'])==('janusnode',215050503)
    q=pr();assert q['head']['sha'] in (OLDHEAD,st.get('head',OLDHEAD)),'Own head changed'
    blobs={n:blob((S/n).read_bytes()) for n in m}
    if st:
        assert st['source_sha256']==m and st['git_blobs']==blobs;return
    git(['fetch','--depth=1','--filter=blob:none','--no-tags','upstream','main'])
    base=git(['rev-parse','FETCH_HEAD'])
    for ident in ['Erdos64.erdos_64.R4','Erdos64.erdos_64.R4.H2.R1','Erdos64.erdos_64.R4.H2.R1.H1.R1','Erdos64.erdos_64.R4.H2.R1.H1.R1.H2.R1']:
        name='reductions/'+ident+'.lean';assert at(base,name)==blob((R/'client-snapshot'/name).read_bytes()),'Changed main parent '+name
    cat=json.loads(git(['show',base+':data/catalog.json']))
    assert cat['meta']['upstreamCommit']=='9097e2f90e66d2f6244209cb1c07f7120d17ec53','Official pin changed'
    for name in m:assert at(base,name) is None,'Candidate already on main; replan without changing landed statements: '+name
    assert at(base,'proofs/Erdos64.erdos_64.lean') is None,'Root now proved; stop new submission'
    env=os.environ.copy();env['GIT_INDEX_FILE']=str(S/'publication.index');env['GIT_NO_LAZY_FETCH']='1'
    git(['read-tree',base],env)
    for name,b in blobs.items():
        assert git(['hash-object','-w',str(S/name)])==b
        git(['update-index','--add','--cacheinfo','100644,'+b+','+name],env)
    tree=git(['write-tree','--missing-ok'],env)
    env.update(GIT_AUTHOR_NAME='janusnode',GIT_AUTHOR_EMAIL='215050503+janusnode@users.noreply.github.com',GIT_COMMITTER_NAME='janusnode',GIT_COMMITTER_EMAIL='215050503+janusnode@users.noreply.github.com')
    args=['commit-tree',tree,'-p',OLDHEAD]
    if base!=json.loads((P/'public-receipt.json').read_text())['base']:args+=['-p',base]
    head=git(args,env,input='Erdos64: flatten the C12 frontier and prove global coverage obstructions\n')
    assert set(git(['diff-tree','--no-commit-id','--name-only','-r',base,head]).splitlines())==set(m)
    assert at(head,REMOVED) is None
    st.update(head=head,base=base,tree=tree,source_sha256=m,git_blobs=blobs,pr_url=q['html_url']);save()
    print(json.dumps({'prepared_head':head,'base':base,'files':len(m)}),flush=True)
def push(m):
    assert st['source_sha256']==m and st['git_blobs']=={n:blob((S/n).read_bytes()) for n in m}
    remote=api('repos/'+FORK+'/git/ref/heads/'+BRANCH)['object']['sha'];assert remote in (OLDHEAD,st['head'])
    if remote!=st['head']:
        env=os.environ.copy();env['GIT_NO_LAZY_FETCH']='1'
        print(git(['-c','push.negotiate=true','push','--porcelain','https://github.com/'+FORK+'.git',st['head']+':refs/heads/'+BRANCH],env,timeout=150),flush=True)
    assert api('repos/'+FORK+'/git/ref/heads/'+BRANCH)['object']['sha']==st['head'],'Fork ref differs'
    assert api('repos/'+FORK+'/git/commits/'+st['head'])['tree']['sha']==st['tree'],'Server tree differs'
    q=pr();assert q['head']['sha']==st['head'],'PR head readback differs'
    files=api('repos/'+UP+'/pulls/'+str(PR)+'/files?per_page=100')
    assert {f['filename'] for f in files}==set(m),'PR changed-path list differs'
    for f in files:assert f['sha']==st['git_blobs'][f['filename']],'PR blob differs: '+f['filename']
    st['public_bytes_verified']=True;save();print('Public ten-file path set and every source blob verified.',flush=True)
def describe(m):
    assert st.get('public_bytes_verified') and st['source_sha256']==m
    assert st['git_blobs']=={n:blob((S/n).read_bytes()) for n in m}
    title=(S/'PR_TITLE.txt').read_text().strip();body=(S/'PR_BODY.txt').read_text().replace('{{HEAD}}',st['head']).replace('{{BASE}}',st['base'])
    (S/'PR_BODY_FINAL.txt').write_text(body);q=pr();assert q['head']['sha']==st['head']
    if q['title']!=title or q['body']!=body:
        try:api('repos/'+UP+'/pulls/'+str(PR),'PATCH',{'title':title,'body':body})
        except RuntimeError as e:st['description_error']=str(e);save()
    q=pr();assert q['title']==title and q['body']==body and q['head']['sha']==st['head'],'Description readback differs'
    receipt={k:st[k] for k in ('head','base','tree','pr_url','source_sha256','git_blobs')}
    receipt.update(verified_at=datetime.datetime.now(datetime.timezone.utc).isoformat(),
      pull_request={'number':PR,'url':q['html_url'],'author':q['user']['login'],'state':q['state'],'isDraft':q['draft'],'headRefOid':q['head']['sha'],'baseRefOid':q['base']['sha'],'title':q['title']},
      verification='Own janusnode PR updated without force; exact ten paths, frozen source hashes, server commit/tree, author/head/readiness/title/body verified. Merge/credit pending.')
    (S/'public-receipt.json').write_text(json.dumps(receipt,indent=2)+'\n');print(json.dumps(receipt['pull_request']),flush=True)
def main():
    p=argparse.ArgumentParser();p.add_argument('action',choices=['prepare','push','describe']);a=p.parse_args();m=sources()
    {'prepare':prepare,'push':push,'describe':describe}[a.action](m)
if __name__=='__main__':
    try:main()
    except Exception as e:print(type(e).__name__+': '+str(e),file=sys.stderr);raise SystemExit(1)
