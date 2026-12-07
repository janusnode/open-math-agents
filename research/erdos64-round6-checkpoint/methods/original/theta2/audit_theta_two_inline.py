"""Apply the actual current-client lexical scanner to the standalone bundle."""
from pathlib import Path
import ast,re,json,hashlib
here=Path(__file__).resolve().parent
scanner=here.parents[1]/'erdos64-round5/client-snapshot/tools/lint.py'
tree=ast.parse(scanner.read_text())
fn=next(n for n in tree.body if isinstance(n,ast.FunctionDef) and n.name=='strip_comments')
banned=next(ast.literal_eval(n.value) for n in tree.body if isinstance(n,ast.Assign)
            and any(isinstance(t,ast.Name) and t.id=='BANNED' for t in n.targets))
ns={'re':re,'errors':[]}
exec(compile(ast.Module(body=[fn],type_ignores=[]),str(scanner),'exec'),ns)
p=here/'ThetaTwoInline.lean';raw=p.read_text()
audit_commands=re.findall(r'(?m)^#print axioms .*$' ,raw)
assert audit_commands==['#print axioms theta_two_rich_data']
src=re.sub(r'(?m)^#print axioms .*\n','',raw)
code=ns['strip_comments'](src)
hits=[{'pattern':pat,'match':m.group(0)} for pat in banned if (m:=re.search(pat,code))]
options=[]
for m in re.finditer(r'\bset_option\b(\s+([\w.]+)\s+(\S+)(\s+in\b)?)?',code):
    name,val,scope=m.group(2) or '',m.group(3) or '',bool(m.group(4))
    ok=name in ['maxHeartbeats','maxRecDepth','synthInstance.maxHeartbeats','synthInstance.maxSize'] and val.isdigit() and scope
    options.append({'name':name,'value':val,'scoped':scope,'allowed':ok})
attrs=[m.group(1).strip() for m in re.finditer(r'@\[([^\]]*)\]',code)]
report={'source':str(p),'sha256':hashlib.sha256(p.read_bytes()).hexdigest(),'bytes':len(p.read_bytes()),
        'audit_commands_removed':audit_commands,
        'top_level_declarations':re.findall(r'(?m)^(?:def|lemma|theorem|instance)\s+.*$',code),
        'local_definitions':re.findall(r'(?m)^  let(?:I)?\s+([A-Za-z_][A-Za-z_0-9]*)',code),
        'scanner':str(scanner),'forbidden_hits':hits,'stripper_errors':ns['errors'],
        'hash_commands':re.findall(r'(?m)^\s*#.*$',code),'options':options,'attributes':attrs,
        'imports':re.findall(r'(?m)^\s*import\s+.*$',code),
        'double_quotes_in_code':'"' in code,'nul_bytes':'\0' in code}
(here/'INLINE-SOURCE-AUDIT.json').write_text(json.dumps(report,indent=2)+'\n')
assert not hits and not ns['errors'] and not report['hash_commands']
assert all(o['allowed'] for o in options)
assert all(a in ['simp','local simp'] for a in attrs)
assert report['imports']==['import Mathlib']
assert len(report['top_level_declarations'])==1
assert report['top_level_declarations'][0].startswith('lemma theta_two_rich_data ')
assert not report['double_quotes_in_code'] and not report['nul_bytes']
print(json.dumps(report,indent=2))
