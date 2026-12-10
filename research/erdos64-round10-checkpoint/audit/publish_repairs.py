"""Publish exactly the three checked original proof repairs on a fresh own branch.

The partially merged original batch explicitly permits resending omitted files.
Pending byte-identical copies are documented, rather than treated as independent work.
"""
from pathlib import Path
import argparse,datetime,hashlib,json,subprocess,time
R=Path(__file__).resolve().parent;REPO=R.parents[1];WORK=REPO.parent
GH=WORK/'.oma-tools/bin/gh';D=R/'repair-publication';D.mkdir(exist_ok=True)
STATE=D/'STATE.json';st=json.loads(STATE.read_text()) if STATE.exists() else {}
FORK='janusnode/open-math-agents';UP='lefttosolve2/open-math-agents';BRANCH='oma/erdos64-r10-repair-20261210'
def save():STATE.write_text(json.dumps(st,indent=2)+'\n')
def api(path,data=None,missing_ok=False):
    cmd=[str(GH),'api','--hostname','github.com','--method','GET' if data is None else 'POST',path]
    if data is not None:cmd+=['--input','-']
    p=subprocess.run(cmd,input=None if data is None else json.dumps(data),text=True,capture_output=True,timeout=60)
    time.sleep(3)
    if p.returncode:
        if missing_ok and 'HTTP 404' in p.stderr:return None
        (D/'LAST-API-ERROR.txt').write_text(p.stderr)
        raise RuntimeError(p.stderr[-1600:])
    return json.loads(p.stdout)
def sources():
    c=json.loads((R/'repair-batch/receipts/FRESH-CHECK-STATE.json').read_text())
    assert c['status']=='all_three_official_verdicts_accepted' and c['ancestor_freshness']=='all_current_main_verified'
    assert len(c['records'])==3
    files={}
    for row in c['records']:
        assert row['verdict']=='accepted' and row['guard_ok'] and row['standard_axioms_only']
        p=R/'repair-batch'/row['file'];b=p.read_bytes();assert hashlib.sha256(b).hexdigest()==row['source_sha256']
        files[row['file']]={'content':b.decode(),'sha256':row['source_sha256'],'blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'bytes':len(b)}
    return files
def prepare(files):
    who=api('user');assert who['login']=='janusnode' and who['id']==215050503
    st['author']='janusnode'
    if 'base' not in st:
        st['base']=api('repos/'+UP+'/git/ref/heads/main')['object']['sha'];save()
        commit=api('repos/'+UP+'/git/commits/'+st['base']);st['base_tree']=commit['tree']['sha'];save()
    root=api('repos/'+UP+'/git/trees/'+st['base_tree']);assert not root.get('truncated')
    trees={x['path']:x['sha'] for x in root['tree']}
    for kind in ['reductions','proofs']:
        tree=api('repos/'+UP+'/git/trees/'+trees[kind]);assert not tree.get('truncated')
        (D/('base-'+kind+'-tree.json')).write_text(json.dumps(tree,indent=2)+'\n')
        entries={x['path']:x for x in tree['tree']}
        if kind=='reductions':
            bindings=json.loads((R/'repair-batch/receipts/CURRENT-MAIN-ANCESTORS.json').read_text())['bindings']
            for row in bindings:assert entries[Path(row['path']).name]['sha']==row['local_blob'],row['path']
        else:
            for name in files:assert Path(name).name not in entries,'Proof has landed; recompute repair batch: '+name
    st['files']={name:{k:v for k,v in row.items() if k!='content'} for name,row in files.items()};save()
    st.setdefault('created_blobs',{})
    for name,row in files.items():
        if name not in st['created_blobs']:
            result=api('repos/'+FORK+'/git/blobs',{'content':row['content'],'encoding':'utf-8'});assert result['sha']==row['blob']
            st['created_blobs'][name]=result['sha'];save()
    if 'tree' not in st:
        data={'base_tree':st['base_tree'],'tree':[{'path':name,'mode':'100644','type':'blob','sha':row['blob']} for name,row in files.items()]}
        st['tree']=api('repos/'+FORK+'/git/trees',data)['sha'];save()
    if 'head' not in st:
        identity={'name':'janusnode','email':'215050503+janusnode@users.noreply.github.com'}
        st['head']=api('repos/'+FORK+'/git/commits',{'message':'Erdos64: repair three original proofs after prerequisite batch staging failed','tree':st['tree'],'parents':[st['base']],'author':identity,'committer':identity})['sha'];save()
    ref=api('repos/'+FORK+'/git/ref/heads/'+BRANCH,missing_ok=True)
    if ref is None:ref=api('repos/'+FORK+'/git/refs',{'ref':'refs/heads/'+BRANCH,'sha':st['head']})
    assert ref['object']['sha']==st['head']
    compare=api('repos/'+FORK+'/compare/'+st['base']+'...'+st['head'])
    changed=compare.get('files',[]);assert len(changed)==3 and {x['filename'] for x in changed}==set(files)
    assert all(x['status']=='added' and x['sha']==files[x['filename']]['blob'] for x in changed)
    st['branch']=BRANCH;st['verified_remote_sources']=True;st['prepared_at']=datetime.datetime.now(datetime.timezone.utc).isoformat();save()
    print(json.dumps({k:st[k] for k in ['base','head','tree','branch','author','verified_remote_sources']}),flush=True)
if __name__=='__main__':
    parser=argparse.ArgumentParser();parser.add_argument('action',choices=['prepare']);a=parser.parse_args();prepare(sources())
