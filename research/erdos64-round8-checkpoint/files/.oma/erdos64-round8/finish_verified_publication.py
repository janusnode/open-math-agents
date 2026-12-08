"""Finish verified publication after recovering GitHub's stale PR projection."""
from pathlib import Path
import datetime,hashlib,importlib.util,json,os,re,shutil,subprocess,zipfile

R=Path(__file__).resolve().parent
spec=importlib.util.spec_from_file_location('finishing',R/'finalize_bounded.py')
f=importlib.util.module_from_spec(spec);spec.loader.exec_module(f)
s=json.loads((R/'FINALIZATION-STATE.json').read_text());f.state=s
sha=lambda b:hashlib.sha256(b).hexdigest()
head=json.loads((R/'submission/pr-index-refresh-commit.json').read_text())['head']
assert head=='69422a0437ebf8929a532c3af3abda22caca051e'
assert s['official_accepted'] and f.SOURCE.stat().st_size==479496 and sha(f.SOURCE.read_bytes())==f.SHA
q=f.api('repos/'+f.UP+'/pulls/'+str(f.PR));assert q['head']['sha']==head and q['user']['login']=='janusnode' and q['user']['id']==215050503
assert q['state']=='open' and not q['draft'] and not q['merged']
assert f.api('repos/'+f.FORK+'/git/ref/heads/'+f.BRANCH)['object']['sha']==head
prior=json.loads((R.parent/'erdos64-round7/submission/public-receipt.json').read_text())
data={}
for name,h in prior['source_sha256'].items():
    b=(R.parent/'erdos64-round7/submission'/name).read_bytes();assert sha(b)==h;data[name]=b
data[f.NAME]=f.SOURCE.read_bytes();assert len(data)==10
blobs={n:f.blob(b) for n,b in data.items()}
files_api_error=None
try:
    files=f.api('repos/'+f.UP+'/pulls/'+str(f.PR)+'/files?per_page=100')
    assert {x['filename']:x['sha'] for x in files}==blobs
except (RuntimeError,json.JSONDecodeError) as e:
    files_api_error=str(e)
    public_commit=f.api('repos/'+f.FORK+'/git/commits/'+head)
    assert public_commit['tree']['sha']=='8980bdabbc4f042c477eadcacaf237e142c22c69'
    assert f.git(['rev-parse',head+'^{tree}'])==public_commit['tree']['sha']
    entries=f.git(['ls-tree','-r',head,'--',*data])
    actual={line.split('\t',1)[1]:line.split('\t',1)[0].split()[2] for line in entries.splitlines()}
    assert actual==blobs
    assert set(f.git(['diff-tree','--no-commit-id','--name-only','-r','675eaff1e7dab0e39b249a02a71fd8a3d2633c45',head]).splitlines())==set(data)
    assert q['changed_files']==10

body=q['body'].replace('Public head: accdfe97ccff642aa16cb4e69bc7cba4c378163a','Public head: '+head).replace('about22.4GB','about 22.4 GB')
assert '479496' in body and f.SHA in body and 'CI and resource validation are pending.' in body
try:
    f.api('repos/'+f.UP+'/pulls/'+str(f.PR),'PATCH',{'body':body})
except (RuntimeError,json.JSONDecodeError) as error:
    s.setdefault('metadata_response_errors',[]).append(str(error))
    # A no-op or applied write may return no parseable JSON; the subsequent
    # independent GET must still verify the exact intended body.

q=f.api('repos/'+f.UP+'/pulls/'+str(f.PR));assert q['head']['sha']==head and q['body']==body
rec={'head':head,'base':'675eaff1e7dab0e39b249a02a71fd8a3d2633c45','tree':'8980bdabbc4f042c477eadcacaf237e142c22c69',
     'pr_url':q['html_url'],'source_sha256':{n:sha(b) for n,b in data.items()},'git_blobs':blobs,
     'verified_at':datetime.datetime.now(datetime.timezone.utc).isoformat(),'author':'janusnode','files':10,
     'merged':q['merged'],'description_verified':True,'title':q['title'],'body_sha256':sha(body.encode()),
     'verification_method':'Public immutable commit/tree, exact ten-file tree diff and git blob bindings; H2 blob bytes independently fetched and hashed','files_api_error':files_api_error,'local_official_check_accepted':True,'ci_acceptance_verified':False,'site_credit_verified':False}
(f.S/'public-receipt.json').write_text(json.dumps(rec,indent=2)+'\n')
s.update(h2_submitted=True,submitted_head=head,public_source_bytes_verified=True,primary_public_receipt=rec,
         primary_submission_error=None,phase='checked proof submitted; preparing public checkpoint',publication_recovery='PR was safely closed/reopened after two verified fast-forward pushes; current PR head and all ten public blobs now match.')
f.save();print('Verified PR head, authorship, title/body and all ten source blobs.',flush=True)

# Keep the earlier unpublished snapshot intact; seal a corrected public snapshot.
pack=f.PACK;old=pack.with_name(pack.name+'-pre-readback')
assert pack.exists() and not old.exists()
pack.rename(old);shutil.copytree(old,pack)
z=pack.with_suffix('.zip')
if z.exists():z.rename(z.with_name(z.stem+'-pre-readback.zip'))
lease=json.loads((R/'assignment.json').read_text())['lease'].encode()
def clean(b):
    assert lease not in b
    assert not re.search(rb'\b(?:github_pat_[A-Za-z0-9_]+|gh[pousr]_[A-Za-z0-9]{20,})\b',b)
    b=b.replace(str(f.REPO).encode(),b'$REPO').replace(str(f.WORK).encode(),b'$WORKSPACE')
    b=re.sub(rb'/Users/[A-Za-z0-9_.-]+/',b'$USER_HOME/',b)
    return re.sub(rb'/private/tmp/[A-Za-z0-9_.-]+',b'$TMP',b)
for p in [R/'FINALIZATION-STATE.json',f.S/'public-receipt.json',R/'publish_checkpoint.py',R/'finish_verified_publication.py',
          f.S/'pr-index-reopen-receipt.json',f.S/'pr-index-refresh-commit.json',f.S/'official-resource-snapshots.json']:
    if p.exists():
        dest=pack/'files'/p.relative_to(f.REPO);dest.parent.mkdir(parents=True,exist_ok=True);dest.write_bytes(clean(p.read_bytes()))
(pack/'FINAL-STATUS.json').write_bytes(clean(json.dumps(s,indent=2).encode()+b'\n'))
(pack/'README.txt').write_text('''Round8: exact pure two-edge-overlap proof, submitted under janusnode

The unchanged official checker accepted the self-contained H2.lean locally in 1639.56 seconds. It is 479496 raw bytes, below the 524288-byte cap. SHA256: b403929b85b1dbc16ef8d828f25acffa0ef9b3f6c4f884f32e8f054d03508cbb. The rooted statement guard and standard-axiom audit passed. No target, checker or trust rule was relaxed.

Verified submission: https://github.com/lefttosolve2/open-math-agents/pull/202097
PR head: 69422a0437ebf8929a532c3af3abda22caca051e. The public commit/tree, exact ten-file diff and blob bindings, janusnode authorship and actual title/body were verified. The PR file-list API was unavailable; the immutable tree hash binds the same exact files. The public H2 blob bytes were independently fetched and hashed. The previous nine source files are unchanged. GitHub initially retained a stale PR head; safely closing and reopening the same PR refreshed it. The extra fast-forward commit changes no source bytes.

CI, review, merge and site credit remain pending. A running macOS snapshot observed about 22.4 GB of Lean RSS; this is neither a Linux cgroup measurement nor a final peak. Current runner tooling supports solo retries, but local acceptance does not establish CI resource success.

The theorem assumes a finite cubic bipartite graph with no C4/C6/C8/C10/C16, full ordered two-path C12 coverage, clean theta2, and no clean theta3/theta5, and concludes that the graph contains C32. No oracle or certificate premise was added. Full Erdos64 remains open in the theta3/theta5 frontier.

Pins: Lean4.33.1; Mathlib0df444a360eaa60ab8c11dca51a86af692955474; FormalConjectures9097e2f90e66d2f6244209cb1c07f7120d17ec53. H2.lean requires its prescribed R2 reduction plus Mathlib. The exact R2 and prior batch files are present at the parent PR head of this public checkpoint. Use unchanged tools/check.sh on proofs/Erdos64.erdos_64.R4.H2.R1.H1.R1.H2.R1.H2.R2.H2.lean in the pinned environment.

files/ preserves readable inputs, assembly/name-query generators, checked helper and all22 rank/witness-pool receipts, parity and exact CandidateParity identities, grouped proof engineering, and explicit unsuccessful or unfinished prototypes. The final self-contained candidate has whole-file official acceptance; older prototype receipts retain their original boundaries. Local paths in diagnostic material are normalized; PUBLICATION-TRANSFORMS.json records the initial transformations and PACKET-MANIFEST.json binds every current public file. Run verify_packet.py to verify the sealed packet. The self-contained H2.lean is unchanged by normalization.

Original complete native proof and attribution remain immutable:
https://github.com/janusnode/open-math-agents/tree/c3ef86b5d60f8a31991fd5bd38ba77f876d77a1a/research/erdos64-round7-checkpoint
Original ZIP SHA256: cc2578459ea91cb232ed03319f6c6423c5cea139541951b7b262c78293ff276c.
''')
manifest={'head':head,'whole_theta2_graph_theorem_checked':True,'round7_native_theorem_checked':True,
          'whole_erdos64_proved':False,'h2_submitted':True,'ci_acceptance_verified':False,
          'files':{p.relative_to(pack).as_posix():sha(p.read_bytes()) for p in pack.rglob('*') if p.is_file() and p.relative_to(pack).as_posix() not in {'PACKET-MANIFEST.json','SHA256SUMS.txt'}}}
(pack/'PACKET-MANIFEST.json').write_text(json.dumps(manifest,indent=2)+'\n')
(pack/'SHA256SUMS.txt').write_text(''.join(h+'  '+n+'\n' for n,h in sorted(manifest['files'].items())))
subprocess.run(['python3',str(pack/'verify_packet.py')],check=True)
with zipfile.ZipFile(z,'w',compression=zipfile.ZIP_DEFLATED,compresslevel=6) as archive:
    for p in pack.rglob('*'):
        if p.is_file():archive.write(p,p.relative_to(pack))
with zipfile.ZipFile(z) as archive:assert archive.testzip() is None
s.update(checkpoint_path=str(pack),checkpoint_zip_sha256=sha(z.read_bytes()));f.save()
spec=importlib.util.spec_from_file_location('publisher',R/'publish_checkpoint.py');m=importlib.util.module_from_spec(spec);spec.loader.exec_module(m)
m.R=R;m.PACK=pack;m.BRANCH='oma/e64-round8-support-20261207';m.PREFIX='research/erdos64-round8-checkpoint/';m.STATE=f.S/'support-publication-state.json';m.st={}
bs,mm=m.packet();m.prepare(bs,mm);m.push(bs,mm)
support=json.loads((f.S/'support-public-receipt.json').read_text());s['public_checkpoint']=support['source_url'];f.save()
q=f.api('repos/'+f.UP+'/pulls/'+str(f.PR));assert q['head']['sha']==head
body=q['body']+'\nVerified round8 source/checkpoint: '+support['source_url']+'\n'
try:
    f.api('repos/'+f.UP+'/pulls/'+str(f.PR),'PATCH',{'body':body})
except (RuntimeError,json.JSONDecodeError) as error:
    s.setdefault('metadata_response_errors',[]).append(str(error))
    # A no-op or applied write may return no parseable JSON; the subsequent
    # independent GET must still verify the exact intended body.

q=f.api('repos/'+f.UP+'/pulls/'+str(f.PR));assert q['head']['sha']==head and q['body']==body
rec['body_sha256']=sha(body.encode());rec['checkpoint_url']=support['source_url'];rec['verified_at']=datetime.datetime.now(datetime.timezone.utc).isoformat()
(f.S/'public-receipt.json').write_text(json.dumps(rec,indent=2)+'\n');s['primary_public_receipt']=rec;f.save()
f.close_lease()
s['phase']='complete; CI and review pending';f.save()
print(json.dumps({k:s.get(k) for k in ['official_accepted','h2_submitted','public_checkpoint','checkpoint_zip_sha256','final_note_returncode','release_returncode','finished_at']}),flush=True)
