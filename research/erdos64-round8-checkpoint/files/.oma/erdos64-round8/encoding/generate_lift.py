from pathlib import Path
import hashlib,json,re,sys
HERE=Path(__file__).resolve().parent;sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
for module in sys.argv[1:]or['Raw18Arc24Whole']:
 source=HERE/(module+'.lean');text=source.read_text()
 pattern=r'(?m)^theorem (raw\d+_(?:chunk_face\d+_eq|chunk_root_support|chunk_plan_valid|chunk_plan_faces|edge_values|chunk_root_eq|chunk_children_\d+|six_checked_\d+))\b'
 matches=list(re.finditer(pattern,text));names=[m[1]for m in matches]
 references=re.compile(r'\b('+'|'.join(map(re.escape,names))+r')\b')
 def refs(t):return references.sub(lambda m:m[0]+'.down',t)
 out=[];position=0
 for match in matches:
  out.append(refs(text[position:match.start()]))
  endmatch=re.search(r'(?m)^(?:def |theorem |#|end\b|namespace\b|set_option\b|open\b|import\b)',text[match.end():])
  end=match.end()+endmatch.start()if endmatch else len(text)
  declaration=text[match.start():end]
  typeterm=declaration.split(':',1)[1];typ,body=typeterm.split(':=',1)
  out.append('def '+match[1]+' : PLift ('+refs(typ.strip())+') := ⟨'+refs(body.strip())+'⟩\n\n')
  position=end
 out.append(refs(text[position:]))
 target=HERE/(module.removesuffix('Whole')+'Lift.lean');target.write_text(''.join(out))
 rec={'source':source.name,'source_sha256':sha(source),'output':target.name,'output_sha256':sha(target),'bytes':target.stat().st_size,'wrapped_closed_fact_count':len(names),'names':names,'transformation':'Prop theorem P becomes synchronous Type-valued def PLift P with identical proof body; all proof references use down; no options changed'}
 (HERE/(target.stem+'-TRANSFORMATION.json')).write_text(json.dumps(rec,indent=2)+'\n');print(json.dumps(rec),flush=True)
