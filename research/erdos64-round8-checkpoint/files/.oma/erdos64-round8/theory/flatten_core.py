from pathlib import Path
import json,hashlib,re
HERE=Path(__file__).resolve().parent
manifest=json.loads((HERE/'SOURCE-MANIFEST.json').read_text());parts=[]
for n in manifest['core_order']:
 s=(HERE/'lean'/(n+'.lean')).read_text();parts.append(re.sub(r'(?m)^import .*\n','',s))
p=HERE/'R8GenericTheory.lean';p.write_text('import Mathlib\n'+''.join(parts))
record=dict(path=str(p),bytes=p.stat().st_size,sha256=hashlib.sha256(p.read_bytes()).hexdigest(),module_order=manifest['core_order'],double_quotes=p.read_text().count('"'))
(HERE/'FLAT-CORE.json').write_text(json.dumps(record,indent=2)+'\n');print(json.dumps({k:v for k,v in record.items() if k!='module_order'}))
