from pathlib import Path
import hashlib,json,re,sys
HERE=Path(__file__).resolve().parent;sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
for module in sys.argv[1:]or['Raw18Arc24Whole']:
 source=HERE/(module+'.lean');text=source.read_text()
 names=[]
 pattern=r'(?m)^theorem (raw\d+_(?:chunk_face\d+_eq|chunk_root_support|chunk_plan_valid|chunk_plan_faces|edge_values|chunk_root_eq|chunk_children_\d+|six_checked_\d+))\b'
 def change(m):names.append(m[1]);return 'def '+m[1]
 text=re.sub(pattern,change,text)
 target=HERE/(module.removesuffix('Whole')+'Sync.lean');target.write_text(text)
 rec={'source':source.name,'source_sha256':sha(source),'output':target.name,'output_sha256':sha(target),'bytes':target.stat().st_size,'transformed_theorem_to_def_count':len(names),'transformed_names':names,'remaining_actualG_theorem':bool(re.search(r'^theorem raw\d+_chunked_transition',text,re.M)),'only_change':'theorem keyword changed to def for closed certificate/alignment facts; no proof terms or statements changed'}
 (HERE/(target.stem+'-TRANSFORMATION.json')).write_text(json.dumps(rec,indent=2)+'\n');print(json.dumps(rec),flush=True)
