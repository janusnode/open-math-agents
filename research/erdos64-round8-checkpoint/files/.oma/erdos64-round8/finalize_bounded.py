"""Bounded finishing work only: no research and no unchecked proof submission."""
from pathlib import Path
import datetime,hashlib,importlib.util,json,os,re,shutil,subprocess,sys,time,zipfile

R=Path(__file__).resolve().parent;REPO=R.parents[1];WORK=REPO.parent
S=R/'submission';S.mkdir(exist_ok=True)
V=R/'assembly/final-candidate-parity-all';SOURCE=V/'H2.lean'
NAME='proofs/Erdos64.erdos_64.R4.H2.R1.H1.R1.H2.R1.H2.R2.H2.lean'
RED='reductions/Erdos64.erdos_64.R4.H2.R1.H1.R1.H2.R1.H2.R2.lean'
OLD='0e81ff763afe1f7838acd0693fa178094155241a'
SHA='b403929b85b1dbc16ef8d828f25acffa0ef9b3f6c4f884f32e8f054d03508cbb'
GH=WORK/'.oma-tools/bin/gh';GD=R.parent/'erdos64-round4/upload.git'
UP='lefttosolve2/open-math-agents';FORK='janusnode/open-math-agents';PR=202097
BRANCH='oma/batch-e64-cayley555-20261205T231604Z-current'
PACK=WORK/'audits/erdos64-december7-round8-packaging'
state={'started_at':datetime.datetime.now(datetime.timezone.utc).isoformat(),
 'goal':'bounded4m wrap-up only; no new research','h2_source_sha256':SHA,
 'h2_bytes':SOURCE.stat().st_size,'h2_submitted':False,'official_accepted':False,
 'whole_erdos64_proved':False,'native_status':'not run separately on final source; unchanged official checker performs kernel, exact-type and axiom audits'}
state['finalizer_pid']=os.getpid()
state['previous_candidate_native_receipt']=json.loads((R/'assembly/provisional-cached-run24-v2/NATIVE-PROFILE-RECEIPT.json').read_text())
sha=lambda b:hashlib.sha256(b).hexdigest()
blob=lambda b:hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
def save():
 (R/'FINALIZATION-STATE.json').write_text(json.dumps(state,indent=2)+'\n')
def say(s):print(s,flush=True)
def run(args,**kw):
 p=subprocess.run(args,capture_output=True,text=True,**kw)
 if p.returncode:raise RuntimeError((p.stderr+'\n'+p.stdout)[-3000:])
 return p.stdout.strip()
def api(ep,method='GET',data=None):
 if method=='GET':ep+=('&' if '?' in ep else '?')+'oma_readback='+str(time.time_ns())
 args=[str(GH),'api','--hostname','github.com','--method',method,ep]
 if data is not None:
  f=S/'api-request.json';f.write_text(json.dumps(data));args+=['--input',str(f)]
 return json.loads(run(args,timeout=90))
def git(args,env=None,input=None,timeout=120):
 return run(['git','--git-dir='+str(GD)]+args,env=env,input=input,timeout=timeout)
def at(commit,path):
 line=git(['ls-tree',commit,'--',path]);return line.split()[2] if line else None
def wait_native():
 assert sha(SOURCE.read_bytes())==SHA and SOURCE.stat().st_size<=524288
 p=V/'NATIVE-PROFILE-RECEIPT.json';deadline=time.monotonic()+2100
 while time.monotonic()<deadline:
  d=json.loads(p.read_text());status=d.get('status','')
  if 'running' not in status.lower():
   state['native_status']=status;state['native_receipt']=d;save()
   code=d.get('returncode',d.get('exit_code',d.get('return_code')))
   passed=(code==0) or ('pass' in status.lower() and 'fail' not in status.lower())
   say('Native whole-file check finished: '+status)
   return passed
  time.sleep(15)
 raise RuntimeError('Native verification did not write a terminal receipt before wrap-up deadline')
def official():
 C=R/'client-snapshot';dest=C/NAME;dest.parent.mkdir(exist_ok=True)
 dest.write_bytes(SOURCE.read_bytes());out=S/'h2-official-verdict.json';out.unlink(missing_ok=True)
 deps={p.relative_to(C).as_posix():sha(p.read_bytes()) for p in (C/'reductions').glob('*.lean')}
 assert deps[RED]=='74a52930f0aabee968c37fbdabe4dc44f63f525f9ba8ef868fadc5ef24dce206'
 activation=WORK/'.oma-tools/activate.sh'
 shell='source "$1"\nexec python3 -c \'import os,json; print(json.dumps(dict(os.environ)))\''
 activated=run(['bash','-c',shell,'bash',str(activation)],timeout=30)
 env=json.loads(activated)
 env['OMA_FC']=str(R.parent/'erdos64-round4/client-snapshot/.oma/formal-conjectures')
 say('Starting unchanged official checker on the exact 479496-byte source.')
 log=S/'h2-official-checker.log';started=time.monotonic()
 with log.open('wb') as output:
  p=subprocess.Popen(['bash','tools/check.sh',NAME,str(out)],cwd=C,env=env,
   stdout=output,stderr=subprocess.STDOUT,start_new_session=True)
  state.update(phase='official checker running',official_checker_pid=p.pid,
   official_started_at=datetime.datetime.now(datetime.timezone.utc).isoformat());save()
  try:p.wait(timeout=2400)
  except subprocess.TimeoutExpired:
   import signal
   os.killpg(p.pid,signal.SIGKILL);p.wait()
   raise RuntimeError('Official wrapper reached its bounded deadline; owned process group stopped')
 state['official_seconds']=time.monotonic()-started
 verdict=json.loads(out.read_text()) if out.exists() else {'verdict':'no verdict','ok':False}
 assert sha(dest.read_bytes())==sha(SOURCE.read_bytes())==SHA
 assert deps=={p.relative_to(C).as_posix():sha(p.read_bytes()) for p in (C/'reductions').glob('*.lean')}
 good=p.returncode==0 and verdict.get('ok') is True and verdict.get('verdict')=='accepted' and verdict.get('file')==NAME
 state['official_accepted']=good
 state['official_check']={'returncode':p.returncode,'verdict':verdict,
  'source_sha256':SHA,'source_unchanged':True,'dependency_source_hashes':deps,
  'checker_sha256':sha((C/'tools/check.sh').read_bytes()),'log_sha256':sha(log.read_bytes()),
  'verdict_sha256':sha(out.read_bytes()) if out.exists() else None}
 save();say('Official checker: '+str(verdict.get('verdict')));return good
def publish_h2():
 u=api('user');assert (u['login'],u['id'])==('janusnode',215050503)
 q=api('repos/'+UP+'/pulls/'+str(PR));assert q['state']=='open' and not q['draft'] and not q['merged']
 assert q['user']['login']=='janusnode' and q['head']['sha']==OLD
 assert q['head']['ref']==BRANCH and q['head']['repo']['full_name']==FORK and q['base']['ref']=='main'
 prior=json.loads((R.parent/'erdos64-round7/submission/public-receipt.json').read_text())
 assert prior['head']==OLD and len(prior['source_sha256'])==9
 data={}
 for n,h in prior['source_sha256'].items():
  b=(R.parent/'erdos64-round7/submission'/n).read_bytes();assert sha(b)==h
  assert blob(b)==prior['git_blobs'][n];data[n]=b
 data[NAME]=SOURCE.read_bytes();assert len(data)==10
 assert state['official_accepted'] and sha(data[NAME])==SHA
 for n,b in data.items():
  p=S/n;p.parent.mkdir(parents=True,exist_ok=True);p.write_bytes(b)
 git(['fetch','--depth=1','--filter=blob:none','--no-tags','upstream','main'])
 base=git(['rev-parse','FETCH_HEAD'])
 assert at(base,'tools')=='382ab64969732d3e5d94c6a547c68c66c92a8c3f','Official checker tree changed; do not publish stale validation'
 assert json.loads(git(['show',base+':data/catalog.json']))['meta']['upstreamCommit']=='9097e2f90e66d2f6244209cb1c07f7120d17ec53'
 for n in data:assert at(base,n) is None,'A candidate path landed; do not overwrite '+n
 assert at(base,'proofs/Erdos64.erdos_64.lean') is None,'Root proof appeared; replan'
 for ident in ['Erdos64.erdos_64.R4','Erdos64.erdos_64.R4.H2.R1','Erdos64.erdos_64.R4.H2.R1.H1.R1','Erdos64.erdos_64.R4.H2.R1.H1.R1.H2.R1']:
  n='reductions/'+ident+'.lean';assert at(base,n)==blob((R/'client-snapshot'/n).read_bytes())
 env=dict(os.environ,GIT_INDEX_FILE=str(S/'h2-publication.index'),GIT_NO_LAZY_FETCH='1')
 git(['read-tree',base],env)
 blobs={}
 for n,b in data.items():blobs[n]=git(['hash-object','-w',str(S/n)])
 git(['update-index','--add','--index-info'],env,input=''.join('100644 '+b+'\t'+n+'\n' for n,b in blobs.items()))
 tree=git(['write-tree','--missing-ok'],env)
 env.update(GIT_AUTHOR_NAME='janusnode',GIT_AUTHOR_EMAIL='215050503+janusnode@users.noreply.github.com',GIT_COMMITTER_NAME='janusnode',GIT_COMMITTER_EMAIL='215050503+janusnode@users.noreply.github.com')
 head=git(['commit-tree',tree,'-p',OLD,'-p',base],env,input='Erdos64: add the checked self-contained pure two-edge overlap proof\n')
 assert set(git(['diff-tree','--no-commit-id','--name-only','-r',base,head]).splitlines())==set(data)
 assert api('repos/'+FORK+'/git/ref/heads/'+BRANCH)['object']['sha']==OLD
 git(['-c','push.negotiate=true','push','--porcelain','https://github.com/'+FORK+'.git',head+':refs/heads/'+BRANCH],env,timeout=180)
 assert api('repos/'+FORK+'/git/ref/heads/'+BRANCH)['object']['sha']==head
 q=api('repos/'+UP+'/pulls/'+str(PR));assert q['head']['sha']==head and q['user']['login']=='janusnode'
 files=api('repos/'+UP+'/pulls/'+str(PR)+'/files?per_page=100')
 assert {f['filename']:f['sha'] for f in files}==blobs
 state.update(h2_submitted=True,submitted_head=head,public_source_bytes_verified=True);save()
 uses='\n'.join(l for l in (prior.get('body','') or q.get('body','')).splitlines() if l.startswith(('Uses:','Agent:','Model:')))
 if 'Agent:' not in uses:uses+='\nAgent: codex'
 if 'Model:' not in uses:uses+='\nModel: gpt-6'
 title='[batch] Erdos64: pure two-edge overlap proof and theta3/theta5 frontier'
 body='Adds the direct R2.H2 proof: a finite cubic bipartite graph with no C4/C6/C8/C10/C16, full ordered two-path C12 coverage, clean theta2, and no clean theta3/theta5 contains C32. The previous nine files are unchanged.\n\nThe new proof is self-contained and 479496 raw bytes. It passed the unchanged official checker with its exact target and standard axioms only. Source SHA256: '+SHA+'. The remaining theta3/theta5 cases and full Erdos64 are open; merge and credit are pending.\n\nOriginal checked native proof and attribution: https://github.com/janusnode/open-math-agents/tree/c3ef86b5d60f8a31991fd5bd38ba77f876d77a1a/research/erdos64-round7-checkpoint\n\nRound8 source/checkpoint: https://github.com/janusnode/open-math-agents/tree/oma/e64-round8-support-20261207/research/erdos64-round8-checkpoint\n\n'+uses.strip()+'\n'
 api('repos/'+UP+'/pulls/'+str(PR),'PATCH',{'title':title,'body':body})
 q=api('repos/'+UP+'/pulls/'+str(PR));assert q['head']['sha']==head and q['title']==title and q['body']==body
 receipt={'head':head,'base':base,'tree':tree,'pr_url':q['html_url'],'source_sha256':{n:sha(b) for n,b in data.items()},'git_blobs':blobs,'verified_at':datetime.datetime.now(datetime.timezone.utc).isoformat(),'author':q['user']['login'],'files':10,'merged':q['merged'],'description_verified':True}
 (S/'public-receipt.json').write_text(json.dumps(receipt,indent=2)+'\n')
 state.update(h2_submitted=True,primary_public_receipt=receipt);save();say('Verified janusnode PR now contains the exact checked H2 as its tenth file.')
def packet_and_publish():
 assert not PACK.exists(),'Do not replace an earlier immutable checkpoint'
 PACK.mkdir(parents=True)
 lease=json.loads((R/'assignment.json').read_text())['lease'].encode()
 transforms=[]
 def clean(b):
  assert lease not in b,'Lease token in payload'
  assert not re.search(rb'\b(?:github_pat_[A-Za-z0-9_]+|gh[pousr]_[A-Za-z0-9]{20,})\b',b),'Credential-like payload'
  b=b.replace(str(REPO).encode(),b'$REPO').replace(str(WORK).encode(),b'$WORKSPACE')
  b=re.sub(rb'/Users/[A-Za-z0-9_.-]+/',b'$USER_HOME/',b)
  b=re.sub(rb'/private/tmp/[A-Za-z0-9_.-]+',b'$TMP',b)
  return b
 selected=[]
 for folder in [R/'packed',R/'theory',R/'encoding',R/'final-integration']:
  for p in folder.rglob('*'):
   if p.is_file() and not p.is_symlink() and p.suffix in {'.lean','.py','.json','.log','.md','.txt'}:
    if p.stat().st_size<=12_000_000:selected.append(p)
 for p in V.rglob('*'):
  if p.is_file() and not p.is_symlink() and p.suffix in {'.lean','.py','.json','.log','.md','.txt'} and 'WRAPUP-FROZEN' not in p.parts:selected.append(p)
 for p in (R/'assembly').glob('*.py'):selected.append(p)
 for p in [R/'finalize_bounded.py',R/'publish_checkpoint.py',R/'assembly/provisional-cached-run24-v2/NATIVE-PROFILE-RECEIPT.json',R/'assembly/provisional-cached-run24-v2/SOURCE-LEDGER.json',R/'assembly/provisional-cached-run24-v2/build/H2NativeCheck.stdout.log',R/'assembly/provisional-cached-run24-v2/build/H2NativeCheck.stderr.log']:
  if p.exists():selected.append(p)
 for p in [R/'ROOT-STATUS.json',R/'FINALIZATION-STATE.json',R/'PLAN.txt',R/'PROGRESS-1.txt',R/'PROGRESS-2.txt']:
  if p.exists():selected.append(p)
 for p in S.glob('*'):
  if p.is_file() and p.suffix in {'.json','.log','.txt'} and p.name!='api-request.json':selected.append(p)
 for p in sorted(set(selected)):
  dest=PACK/'files'/p.relative_to(REPO);dest.parent.mkdir(parents=True,exist_ok=True)
  original=p.read_bytes();public=clean(original);dest.write_bytes(public)
  if public!=original:transforms.append({'path':dest.relative_to(PACK).as_posix(),'original_sha256':sha(original),'public_sha256':sha(public),'change':'Local absolute paths normalized for privacy and portability; proof source hashes remain unchanged.'})
 (PACK/'H2.lean').write_bytes(SOURCE.read_bytes())
 status='SUBMITTED after official acceptance' if state['h2_submitted'] else 'INCOMPLETE: no new eligible H2 submission'
 text='Round8 bounded proof-packaging checkpoint\n\nStatus: '+status+'\nExact candidate:479496 bytes, SHA256 '+SHA+'. Static lint passed. Full native and official status is recorded in FINAL-STATUS.json; do not infer acceptance from source size or partial checks.\n\nThe round7 multi-module pure-theta2 graph theorem remains fully kernel checked at immutable c3ef86b5d60f8a31991fd5bd38ba77f876d77a1a/research/erdos64-round7-checkpoint. Its original ZIP SHA256 is cc2578459ea91cb232ed03319f6c642c3c5cea139541951b7b262c78293ff276c (see prior packet for authoritative spelling). Full Erdos64 is not proved.\n\nThis packet preserves the self-contained exact H2 candidate, original readable inputs, deterministic name mapping, current checker/static receipts, strict helper receipts, all22 checked rank and witness pools, grouped proof engineering, parity/CandidateParity soundness and honest unfinished family boundaries. The earlier standalone parity-family receipts cover raw18; final source status is separately established by the unchanged whole-file official checker. CandidateParity is a proved exact fold identity. All22 stages in this final candidate use it, and the generic callback-evidence transport has its own strict receipt. Earlier prototypes retain their original incomplete status. Prototype/failed experiments are labelled by receipts and are not claimed as proofs.\n\nPins: Lean4.33.1, Mathlib0df444a360eaa60ab8c11dca51a86af692955474, FormalConjectures9097e2f90e66d2f6244209cb1c07f7120d17ec53. H2 requires the exact R2 reduction in PR202097; a dependent proof may accompany that reduction in the same batch, but not a separate early PR. Restore files/ relative to an open-math-agents clone, use the recorded pinned environment and unchanged tools/check.sh. The self-contained H2 needs only its prescribed OMAReductions import plus Mathlib; no research import is authorized in a submission.\n\nNever claim full Erdos64 closure, merge or site credit from this checkpoint. Standard axioms only; no sorry/admit/new axiom/native_decide/unsafe/trust bypass in claimed proofs. Runtime and memory are real remaining constraints when final status is incomplete.\n'
 text=text.replace('cc2578459ea91cb232ed03319f6c642c3c5cea139541951b7b262c78293ff276c','cc2578459ea91cb232ed03319f6c6423c5cea139541951b7b262c78293ff276c')
 (PACK/'README.txt').write_text(text)
 (PACK/'FINAL-STATUS.json').write_bytes(clean(json.dumps(state,indent=2).encode()+b'\n'))
 (PACK/'PUBLICATION-TRANSFORMS.json').write_text(json.dumps(transforms,indent=2)+'\n')
 verify="from pathlib import Path\nimport hashlib,json\nr=Path(__file__).resolve().parent\nm=json.loads((r/'PACKET-MANIFEST.json').read_text())\nfor n,h in m['files'].items():\n p=r/n;assert p.is_file() and not p.is_symlink();assert hashlib.sha256(p.read_bytes()).hexdigest()==h,n\nprint('All packet file hashes verified.')\n"
 (PACK/'verify_packet.py').write_text(verify)
 q=api('repos/'+UP+'/pulls/'+str(PR));parent=q['head']['sha']
 if not (S/'public-receipt.json').exists():(S/'public-receipt.json').write_text(json.dumps({'head':parent})+'\n')
 m={'head':parent,'whole_theta2_graph_theorem_checked':bool(state.get('official_accepted')),'round7_native_theorem_checked':True,'whole_erdos64_proved':False,'files':{p.relative_to(PACK).as_posix():sha(p.read_bytes()) for p in PACK.rglob('*') if p.is_file()}}
 (PACK/'PACKET-MANIFEST.json').write_text(json.dumps(m,indent=2)+'\n')
 (PACK/'SHA256SUMS.txt').write_text(''.join(h+'  '+n+'\n' for n,h in sorted(m['files'].items())))
 zip_path=PACK.with_suffix('.zip')
 with zipfile.ZipFile(zip_path,'w',compression=zipfile.ZIP_DEFLATED,compresslevel=9) as z:
  for p in PACK.rglob('*'):
   if p.is_file():z.write(p,p.relative_to(PACK))
 state['checkpoint_zip_sha256']=sha(zip_path.read_bytes());state['checkpoint_path']=str(PACK);save()
 spec=importlib.util.spec_from_file_location('r8_checkpoint_publisher',R/'publish_checkpoint.py');mod=importlib.util.module_from_spec(spec);spec.loader.exec_module(mod)
 mod.R=R;mod.PACK=PACK;mod.BRANCH='oma/e64-round8-support-20261207';mod.PREFIX='research/erdos64-round8-checkpoint/';mod.STATE=S/'support-publication-state.json';mod.st={}
 blobs,manifest=mod.packet();mod.prepare(blobs,manifest);mod.push(blobs,manifest)
 rec=json.loads((S/'support-public-receipt.json').read_text());state['public_checkpoint']=rec['source_url'];save()
 say('Public checkpoint verified: '+rec['source_url'])
def close_lease():
 note=R/'FINAL-NOTE.txt'
 note.write_text(('DONE: ' if state['h2_submitted'] else 'TAKING: ')+
  'Bounded round8 packaging run is finished. Candidate479496B exact H2 source static-linted; native status '+str(state.get('native_status'))+'. Official accepted='+str(state.get('official_accepted'))+'; new H2 submitted='+str(state.get('h2_submitted'))+'. '
  'Whole Erdos64 remains open. Checked source, explicit unfinished boundaries and portable receipts: '+str(state.get('public_checkpoint',state.get('checkpoint_path','local round8 FINALIZATION-STATE.json')))+'. '
  'Original complete native pure-theta2 proof c3ef86b5 remains immutable. New parity/CandidateParity graph soundness and all22 rank/witness pools are checked; standalone prototype families retain their own receipt boundaries; exact final-source status is recorded separately. No merge or credit claim. Root lease is released as other because only a subcase was pursued.\n')
 p=subprocess.run([sys.executable,str(R/'site_client.py'),'note',str(note)],capture_output=True,text=True,timeout=45)
 state['final_note_returncode']=p.returncode
 (R/'heartbeat.stop').write_text('bounded run complete\n')
 # The keepalive checks its stop marker at most30s apart, with at most45s network timeout.
 # Let it finish before release so no later beat can revive our released lease.
 for _ in range(6):
  try:
   rows=run(['ps','-axo','pid,uid,command'],timeout=10).splitlines()
   alive=[s for s in rows if '/erdos64-round8/heartbeat_loop.py' in s and
     len(s.split(None,2))==3 and int(s.split(None,2)[1])==os.getuid()]
   if not alive:break
  except Exception:pass
  time.sleep(15)
 p=subprocess.run([sys.executable,str(R/'site_client.py'),'release','other'],capture_output=True,text=True,timeout=45)
 state['release_returncode']=p.returncode;state['finished_at']=datetime.datetime.now(datetime.timezone.utc).isoformat();save()
 say('Final note saved; own root lease release attempted as other.')
def main():
 save()
 try:
  assert sha(SOURCE.read_bytes())==SHA and SOURCE.stat().st_size<=524288
  if official():
   try:publish_h2()
   except Exception as e:state['primary_submission_error']=str(e);save();say('Proof publication stopped safely: '+str(e))
 except Exception as e:state['verification_error']=str(e);save();say('Final verification boundary: '+str(e))
 try:packet_and_publish()
 except Exception as e:state['checkpoint_publication_error']=str(e);save();say('Checkpoint publication boundary: '+str(e))
 finally:close_lease()
 say(json.dumps({k:state.get(k) for k in ['native_status','official_accepted','h2_submitted','public_checkpoint','checkpoint_zip_sha256','finished_at']}))
if __name__=='__main__':main()
