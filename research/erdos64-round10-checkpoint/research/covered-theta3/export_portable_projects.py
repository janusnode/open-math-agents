from pathlib import Path
import hashlib,json,re

HERE=Path(__file__).resolve().parent
REPO=HERE.parents[2]
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
relative=lambda p:Path(p).resolve().relative_to(REPO).as_posix()
base=json.loads((HERE/'NATIVE-IMPORT-CLOSURE.json').read_text())
assert not base['missing'] and not base['mismatches']
bindings=dict(base['modules'])
audit='C3DAGClosureAudit'
audit_receipt=HERE/'build'/f'{audit}.receipt.json'
ar=json.loads(audit_receipt.read_text())
bindings[audit]=dict(source=str(HERE/f'{audit}.lean'),source_sha256=ar['source_sha256'],source_bytes=ar['source_bytes'],object=str(HERE/'build'/f'{audit}.olean'),object_sha256=ar['output_sha256'],receipt=str(audit_receipt),status='passed')

def strip_comments(text):
    # Only the import header is parsed below. Preserve line boundaries while
    # removing Lean's nested block comments and ordinary line comments.
    result=[];i=0;depth=0
    while i<len(text):
        if depth:
            if text.startswith('/-',i):depth+=1;i+=2
            elif text.startswith('-/',i):depth-=1;i+=2
            else:
                if text[i]=='\n':result.append('\n')
                i+=1
        elif text.startswith('/-',i):depth=1;i+=2
        elif text.startswith('--',i):
            end=text.find('\n',i)
            if end<0:break
            result.append('\n');i=end+1
        else:result.append(text[i]);i+=1
    assert depth==0,'Unclosed Lean block comment'
    return ''.join(result)

def imports(source):
    result=[]
    for line in strip_comments(source.read_text()).splitlines():
        line=line.strip()
        if not line:continue
        if line in ['module','prelude']:continue
        m=re.fullmatch(r'(?:(?:public|private|meta)\s+)*import\s+([A-Za-z0-9_.\s]+)',line)
        if not m:break
        result.extend(m[1].split())
    return result

modules={};unbound=[]
for name,b in bindings.items():
    source=Path(b['source']);digest=sha(source)
    assert digest==b['source_sha256'],('Changed source',name)
    assert source.stat().st_size==b['source_bytes'],name
    row=dict(moduleName=name,source=relative(source),sha256=digest,bytes=source.stat().st_size,imports=imports(source))
    if b['status']=='passed_legacy_source_replay':
        rp=Path(b['legacySourceReplay']);r=json.loads(rp.read_text())
        check=next(x for x in r['checks'] if x['module']==name)
        assert r['strict'] and r['success'] and check['exitCode']==0 and check['sha256']==digest
        assert Path(r['freshDirectory'])/f'{name}.olean'==Path(b['object'])
        assert sha(Path(b['object']))==b['object_sha256']
        row.update(receipt=relative(rp),strictPassReceipt=None,receiptKind='R6_legacy_TRIPLE_REPLAY',receiptSha256=sha(rp),legacyCheckModule=name,strict=True,sourceHashMatches=True,originalObject=relative(b['object']),originalObjectSha256=b['object_sha256'])
    elif b['status']=='passed':
        rp=Path(b['receipt']);r=json.loads(rp.read_text())
        assert r['module']==name and r['status']=='passed' and r['exit_code']==0,name
        assert r['source_sha256']==digest,name
        obj=Path(b['object']);log=rp.with_name(f'{name}.log')
        assert sha(obj)==r['output_sha256']==b['object_sha256'],name
        assert sha(log)==r['log_sha256'],name
        assert 'sorryAx' not in log.read_text() and 'error:' not in log.read_text(),name
        row.update(receipt=relative(rp),strictPassReceipt=relative(rp),receiptKind='strict_PASS',receiptSha256=sha(rp),strict=True,sourceHashMatches=True,originalObject=relative(obj),originalObjectSha256=sha(obj),originalLog=relative(log),originalLogSha256=sha(log))
    else:
        unbound.append(dict(moduleName=name,status=b['status']))
    modules[name]=row

order=[];done=set();active=set();external=set()
def visit(name):
    if name in done:return
    assert name not in active,('Cyclic imports',name)
    active.add(name)
    for dep in modules[name]['imports']:
        if dep in modules:visit(dep)
        else:external.add(dep)
    active.remove(name);done.add(name);order.append(name)
visit(audit)
assert set(order)==set(modules),('Unexpected unused dependency',set(modules)-set(order))
positions={name:i for i,name in enumerate(order)}
for name,row in modules.items():
    row['localImports']=[x for x in row['imports'] if x in modules]
    assert all(positions[x]<positions[name] for x in row['localImports'])
known_external=set(base['external_modules'])
assert external<=known_external,('Unresolved external import',external-known_external)
project=dict(projectName='covered-theta3-false-true-native',roots=['C3DAGClosure','C3DAGClosureAudit'],auditModule=audit,sourceDirs=sorted({relative(Path(x['source']).parent) for x in bindings.values()}),externalImports=sorted(external),moduleCount=len(order),totalSourceBytes=sum(x['bytes'] for x in modules.values()),strictPassReceiptCount=sum(x['receiptKind']=='strict_PASS' for x in modules.values()),legacyReplayCount=sum(x['receiptKind']=='R6_legacy_TRIPLE_REPLAY' for x in modules.values()),buildOrder=order,modules=[modules[x] for x in order],unbound=unbound)
result=dict(schemaVersion=1,pathsRelativeTo='open-math-agents repository root',generatedFrom=relative(HERE/'NATIVE-IMPORT-CLOSURE.json'),runtime=json.loads((HERE/'NATIVE-RUNTIME.json').read_text()),projects=[project],unbound=unbound)
output=HERE/'PORTABLE-PROJECTS.json';output.write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps(dict(output=relative(output),sha256=sha(output),moduleCount=project['moduleCount'],totalSourceBytes=project['totalSourceBytes'],strictPassReceiptCount=project['strictPassReceiptCount'],legacyReplayCount=project['legacyReplayCount'],sourceDirCount=len(project['sourceDirs']),externalImports=project['externalImports'],unbound=unbound),indent=2))
