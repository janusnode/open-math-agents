from pathlib import Path
import hashlib,json,re,sys
HERE=Path(__file__).resolve().parent;REPO=HERE.parents[2]
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
native=json.loads((REPO/'.oma/erdos64-round7/closure/NATIVE-SOURCE-INVENTORY.json').read_text())
inventory={r['module']:r for r in native['ordered_modules']}
for main in sys.argv[1:]or['Raw18SixWhole']:
 receipt_path=HERE/'build'/f'{main}.json';receipt=json.loads(receipt_path.read_text())
 assert receipt['status']=='passed',receipt
 paths=[Path(p)for p in receipt['LEAN_PATH']];rows=[];seen=set()
 def visit(module,source_override=None):
  if module in seen:return
  seen.add(module);rel=Path(*module.split('.'))
  out=next((p/rel.with_suffix('.olean')for p in paths if(p/rel.with_suffix('.olean')).exists()),None)
  if module in ('Mathlib','Lean','Std','Init')or module.startswith(('Mathlib.','Lean.','Std.','Init.')):
   rows.append({'module':module,'external_pinned_library':True,'olean':str(out)if out else None,'olean_sha256':sha(out)if out else None});return
  candidates=[]
  if source_override:candidates.append(Path(source_override))
  if out:
   candidates.extend([out.with_suffix('.lean'),out.parent.parent/rel.with_suffix('.lean'),out.parent.parent/'lean'/rel.with_suffix('.lean')])
  candidates.extend([HERE/(module+'.lean'),REPO/'.oma/erdos64-round8/packed'/(module+'.lean'),REPO/'.oma/erdos64-round8/theory/optimization'/(module+'.lean')])
  if module in inventory:candidates.append(REPO/inventory[module]['path'])
  source=next((p for p in candidates if p.exists()),None)
  assert source is not None,(module,str(out),list(map(str,candidates)))
  text=source.read_text();imports=[]
  for line in re.findall(r'^import ([^\n]+)',text,re.M):imports+=line.split('--',1)[0].split()
  for dependency in imports:visit(dependency)
  rows.append({'module':module,'source':str(source),'source_bytes':source.stat().st_size,'source_sha256':sha(source),'imports':imports,'olean':str(out)if out else None,'olean_sha256':sha(out)if out else None,'native_inventory_sha256':inventory[module]['sha256']if module in inventory else None,'matches_native_inventory':sha(source)==inventory[module]['sha256']if module in inventory else None})
 visit(main,HERE/(main+'.lean'))
 mainrow=next(r for r in rows if r['module']==main)
 assert mainrow['source_sha256']==receipt['source_sha256']
 assert mainrow['olean_sha256']==receipt['output_sha256']
 log=HERE/'build'/f'{main}.log';assert sha(log)==receipt['log_sha256']
 rec={'status':'Passed module and actual imported artifact/source hashes; Mathlib remains the pinned external library','module':main,'receipt':str(receipt_path),'receipt_sha256':sha(receipt_path),'log_sha256':sha(log),'pins':native['pins'],'ordered_dependencies':rows,'source_module_count':sum('source'in r for r in rows),'source_bytes':sum(r.get('source_bytes',0)for r in rows),'axiom_log':log.read_text()}
 target=HERE/(main+'-DEPENDENCIES.json');target.write_text(json.dumps(rec,indent=2)+'\n');print(json.dumps({'module':main,'dependency_modules':len(rows),'source_modules':rec['source_module_count'],'source_bytes':rec['source_bytes'],'manifest_sha256':sha(target)}))
