from pathlib import Path
import hashlib,json,re,shutil,tarfile
H=Path(__file__).resolve().parent
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
checkpoint=json.loads((H/'NATIVE-CHECKPOINT.json').read_text())
assert checkpoint['completeNative30Case'],'The final DAG has no checked completion receipt.'
d=json.loads((H/'NATIVE-IMPORT-CLOSURE.json').read_text())
assert not d['missing'] and not d['mismatches']
assert all(x['status'] in ['passed','passed_legacy_source_replay'] for x in d['modules'].values()),'Pending or unbound dependency'
out=H/'native-case';sources=out/'sources';sources.mkdir(parents=True,exist_ok=True)
mods=dict(d['modules']);audit=H/'C3DAGClosureAudit.lean'
mods['C3DAGClosureAudit']=dict(source=str(audit),source_sha256=sha(audit),source_bytes=audit.stat().st_size,status='passed')
for n,x in mods.items():
 src=Path(x['source']);assert sha(src)==x['source_sha256']
 dest=sources/Path(*n.split('.')).with_suffix('.lean');dest.parent.mkdir(parents=True,exist_ok=True);shutil.copyfile(src,dest)
order=[];active=set();done=set()
def visit(n):
 if n in done:return
 assert n not in active,'Cyclic local import graph'
 active.add(n)
 for line in Path(mods[n]['source']).read_text().splitlines():
  m=re.match(r'\s*(?:(?:public|private|meta)\s+)?import\s+(.+)',line)
  if m:
   for dep in m[1].split():
    if dep in mods:visit(dep)
 active.remove(n);done.add(n);order.append(n)
visit('C3DAGClosureAudit');assert set(order)==set(mods)
(out/'build-order.json').write_text(json.dumps(order,indent=2)+'\n')
(out/'SOURCE-MANIFEST.json').write_text(json.dumps({n:{k:v for k,v in x.items() if k not in ['source','object','receipt','legacySourceReplay']} for n,x in mods.items()},indent=2)+'\n')
shutil.copyfile(H/'build/C3DAGClosureAudit.log',out/'EXACT-STATEMENTS-AND-AXIOMS.txt')
shutil.copyfile(H/'NATIVE-RUNTIME.json',out/'RUNTIME.json')
shutil.copyfile(H/'NATIVE-CHECKPOINT.json',out/'ORIGINAL-CHECKPOINT.json')
shutil.copyfile(H/'NATIVE-IMPORT-CLOSURE.json',out/'ORIGINAL-IMPORT-BINDINGS.json')
(out/'README.md').write_text("""# A conditional 30-vertex theorem, checked in Lean 4.33.1

This source bundle proves `CoveredThetaThree.retained_false_true_forces_C32` for exactly `ThetaThreeCore.k4NextGraph false true`. It also exposes the weaker raw theorem `source_forces_C32` for the literal 30-vertex graph.

The raw assumptions are finite ambient graph, degree at most 3, girth at least 12, bipartite, no 16-cycle, no clean 5-edge overlap of 12-cycles, and coverage of every ordered two-edge path by a 12-cycle. An injective graph copy of the explicit 30-vertex source forces a 32-cycle. No matching, vertex-transitivity, theta3 exclusion, freshness assumption, or unproved descendant callback appears in that theorem. The copy need not be induced, and the ambient graph need not have 30 vertices.

This is one conditional retained model. It does not prove that an arbitrary clean theta3 yields this model, and it does not solve Erdős 64. The full source closure exceeds the site's 512 KiB plaintext limit; this is a native source bundle, with no submission-eligibility claim.

All finite equalities are checked by Lean's kernel. Closed large equalities use PLift boxes and `decide +kernel`, with ordinary checked projection theorems. There are no new axioms, unsafe declarations, native_decide proofs, or trust-setting overrides. The exported theorem depends only on propext, Classical.choice and Quot.sound; see EXACT-STATEMENTS-AND-AXIOMS.txt.

The sources include reused theory and explicit attribution, including Cameron-Lyons' graph toolkit from PR 228811, and previously checked Janus round 6/9 theory. Preserve those attribution comments.

To rebuild, use Lean 4.33.1 and the mathlib checkout/cache whose commit is recorded in RUNTIME.json. Put this bundle's `build` directory first in LEAN_PATH and retain mathlib's package paths; compile sources serially in build-order.json with `lean -DwarningAsError=true -R sources -o build/MODULE.olean sources/MODULE.lean`. The original bounded serial driver used 600 seconds and 13.5 GB per module. All source hashes are in SOURCE-MANIFEST.json. Original source/receipt/object/log bindings are preserved as audit metadata; absolute paths there describe the original workspace.
""")
manifest={str(p.relative_to(out)):sha(p) for p in sorted(out.rglob('*')) if p.is_file()}
(H/'NATIVE-CASE-EXPORT.json').write_text(json.dumps(dict(rootModule='C3DAGClosureAudit',moduleCount=len(mods),sourceBytes=sum(x['source_bytes'] for x in mods.values()),files=manifest),indent=2)+'\n')
archive=H/'covered-theta3-false-true-native.tar.gz'
with tarfile.open(archive,'w:gz') as tf:tf.add(out,arcname='covered-theta3-false-true-native')
print(json.dumps(dict(sourceModuleCount=len(mods),archive=str(archive),archiveBytes=archive.stat().st_size,archiveSha256=sha(archive))))
