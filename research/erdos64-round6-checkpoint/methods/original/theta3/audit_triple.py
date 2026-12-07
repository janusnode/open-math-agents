"""Run the project's actual lexical scanner on a generated proof source."""
from pathlib import Path
import ast, hashlib, json, re, sys

here = Path(__file__).resolve().parent
repo = here.parents[2]
scanner = repo/'.oma/erdos64-round5/client-snapshot/tools/lint.py'
tree = ast.parse(scanner.read_text())
stripper = next(n for n in tree.body if isinstance(n,ast.FunctionDef) and n.name=='strip_comments')
banned = next(ast.literal_eval(n.value) for n in tree.body if isinstance(n,ast.Assign)
              and any(isinstance(t,ast.Name) and t.id=='BANNED' for t in n.targets))
namespace = {'re':re,'errors':[]}
exec(compile(ast.Module(body=[stripper],type_ignores=[]),str(scanner),'exec'),namespace)
name = sys.argv[1] if len(sys.argv)>1 else 'ThetaTripleMissingPublic'
source = here/(name+'.lean')
raw = source.read_text()
commands = re.findall(r'(?m)^#print axioms .*$',raw)
if name=='ThetaTripleMissingInline':
    assert commands==['#print axioms triple_missing_data']
else:
    assert not commands
code = namespace['strip_comments'](re.sub(r'(?m)^#print axioms .*\n','',raw))
hits = [{'pattern':pattern,'match':m.group(0)} for pattern in banned if (m:=re.search(pattern,code))]
options=[]
for match in re.finditer(r'\bset_option\b(\s+([\w.]+)\s+(\S+)(\s+in\b)?)?',code):
    option,value,scoped = match.group(2) or '',match.group(3) or '',bool(match.group(4))
    allowed = option in ['maxHeartbeats','maxRecDepth','synthInstance.maxHeartbeats','synthInstance.maxSize'] and value.isdigit() and scoped
    options.append({'name':option,'value':value,'scoped':scoped,'allowed':allowed})
attributes = [m.group(1).strip() for m in re.finditer(r'@\[([^\]]*)\]',code)]
report = {'source':source.name,'sha256':hashlib.sha256(source.read_bytes()).hexdigest(),'bytes':source.stat().st_size,
          'scanner':str(scanner),'forbiddenHits':hits,'stripperErrors':namespace['errors'],
          'auditCommandsRemoved':commands,'hashCommands':re.findall(r'(?m)^\s*#.*$',code),
          'imports':re.findall(r'(?m)^\s*import\s+.*$',code),'options':options,'attributes':attributes,
          'topLevelDeclarations':re.findall(r'(?m)^(?:def|lemma|theorem|instance|abbrev)\s+.*$',code),
          'localDefinitions':re.findall(r'(?m)^  let(?:I)?\s+([A-Za-z_][A-Za-z_0-9]*)',code),
          'doubleQuotesInCode':'"' in code,'nulBytes':'\0' in code}
assert not hits and not namespace['errors'] and not report['hashCommands']
assert report['imports']==['import Mathlib']
assert all(x['allowed'] for x in options)
assert all(x in ['simp','local simp'] for x in attributes)
assert not report['doubleQuotesInCode'] and not report['nulBytes']
if name=='ThetaTripleMissingInline':
    assert len(report['topLevelDeclarations'])==1
    assert report['topLevelDeclarations'][0].startswith('lemma triple_missing_data ')
out = here/('TRIPLE-INLINE-SOURCE-AUDIT.json' if name=='ThetaTripleMissingInline' else 'TRIPLE-SOURCE-AUDIT.json')
out.write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps({k:v for k,v in report.items() if k not in ['localDefinitions','topLevelDeclarations']},indent=2))
