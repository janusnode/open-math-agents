from pathlib import Path
import hashlib,json,re
H=Path(__file__).resolve().parent
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
receipt=json.loads((H/'build/C3Terminal06Audit.receipt.json').read_text())
paths=list(map(Path,receipt['LEAN_PATH'].split(':')))
seen={};external={};missing=[];mismatch=[]
def visit(name):
 if name in seen or name in external:return
 rel=Path(*name.split('.'))
 obj=next((p/rel.with_suffix('.olean') for p in paths if (p/rel.with_suffix('.olean')).exists()),None)
 if obj is None:
  # Final root may not have been checked yet.
  src=H/rel.with_suffix('.lean')
  if not src.exists():missing.append(name);return
 else:
  if '/.lake/' in str(obj) or '/toolchains/' in str(obj):external[name]=str(obj);return
  src=next((p for p in [obj.parent.parent/rel.with_suffix('.lean'),obj.with_suffix('.lean')] if p.exists()),None)
  if src is None:
   # All local imports here are unqualified and build one directory below source.
   src=obj.parent.parent/(obj.stem+'.lean')
   if not src.exists():missing.append(dict(name=name,object=str(obj)));return
 recpath=obj.with_suffix('.receipt.json') if obj else H/'build'/f'{name}.receipt.json'
 rec=json.loads(recpath.read_text()) if recpath.exists() else None
 sourcehash=sha(src)
 status='pending_no_current_receipt' if obj is None else 'unreceipted_reused_dependency'
 if rec:
  status=rec['status']
  if rec.get('source_sha256')!=sourcehash:mismatch.append(dict(name=name,kind='source',receipt=str(recpath)))
  if obj and rec.get('output_sha256')!=sha(obj):mismatch.append(dict(name=name,kind='object',receipt=str(recpath)))
 legacy=None
 if name=='ThetaTripleMissingPublic':
  legacy=src.parent/'TRIPLE-REPLAY.json'
  legacydata=json.loads(legacy.read_text());entry=next(x for x in legacydata['checks'] if x['module']==name)
  assert legacydata['strict'] and legacydata['success'] and entry['exitCode']==0 and entry['sha256']==sourcehash
  assert Path(legacydata['freshDirectory'])/f'{name}.olean'==obj
  status='passed_legacy_source_replay'
 seen[name]=dict(source=str(src),source_sha256=sourcehash,source_bytes=src.stat().st_size,object=str(obj) if obj else None,object_sha256=sha(obj) if obj else None,receipt=str(recpath) if rec else None,legacySourceReplay=str(legacy) if legacy else None,status=status)
 # This project uses imports on a single line, with optional public/private modifiers.
 for line in src.read_text().splitlines():
  m=re.match(r'\s*(?:(?:public|private|meta)\s+)?import\s+(.+)',line)
  if m:
   for dep in m[1].split():
    if dep.startswith('--'):break
    if re.fullmatch(r'[A-Za-z0-9_.]+',dep):visit(dep)
visit('C3DAGClosure')
out=dict(root='C3DAGClosure',local_module_count=len(seen),local_source_bytes=sum(x['source_bytes'] for x in seen.values()),modules=seen,external_modules=external,missing=missing,mismatches=mismatch)
(H/'NATIVE-IMPORT-CLOSURE.json').write_text(json.dumps(out,indent=2)+'\n')
print(json.dumps({k:v for k,v in out.items() if k not in ['modules','external_modules']},indent=2))
