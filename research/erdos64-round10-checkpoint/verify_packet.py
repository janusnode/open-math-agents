"""Verify exact sources, strict-check evidence, topology, and privacy of the packet."""
from pathlib import Path
import hashlib,json,re
R=Path(__file__).resolve().parent
sha=lambda b:hashlib.sha256(b).hexdigest()
def passed(path,module,digest):
 d=json.loads(path.read_text())
 if d.get('status')=='passed' and d.get('exit_code')==0 and d.get('source_sha256')==digest:return True
 return bool(d.get('success')) and any(x.get('module')==module and x.get('exitCode')==0 and x.get('sha256')==digest for x in d.get('checks',[]))
def main():
 manifest=json.loads((R/'PACKET-MANIFEST.json').read_text());expected=set(manifest['files'])|{'PACKET-MANIFEST.json','SHA256SUMS.txt'};actual={p.relative_to(R).as_posix() for p in R.rglob('*') if p.is_file()}
 assert actual==expected,(sorted(actual-expected),sorted(expected-actual))
 for name,row in manifest['files'].items():
  p=R/name;assert not p.is_symlink();b=p.read_bytes();assert len(b)==row['bytes'] and sha(b)==row['sha256'],name
  assert not re.search(rb'/' + rb'Users/' + rb'[^/\s]+/',b),name
  assert not re.search(rb'\b(?:github_pat_[A-Za-z0-9_]+|gh[pousr]_[A-Za-z0-9]{20,})\b',b),name
 projects=json.loads((R/'PROJECTS.json').read_text())['projects']
 for project in projects:
  done=set()
  for row in project['modules']:
   p=R/row['source'];assert sha(p.read_bytes())==row['sha256'];imports=re.findall(r'^import\s+([\w.]+)',p.read_text(),re.M)
   assert all(m.startswith(('Mathlib','Lean','Std','Init','Batteries')) or m in done for m in imports),(project['name'],row['module'],imports)
   assert any(passed(R/q,row['module'],row['sha256']) for q in row['pass_receipts']),row['module'];done.add(row['module'])
  assert set(project['roots'])<=done
 result=json.loads((R/'RESULT.json').read_text());assert result['whole_erdos64_proved'] is False
 print(f'PASS: {len(manifest["files"])} files, {len(projects)} source-bound checked native projects; Erdős64 remains open.')
if __name__=='__main__':main()
