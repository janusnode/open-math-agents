"""Flatten checked Lean sources; every output still requires fresh kernel checking."""
from pathlib import Path
import hashlib,json,re
ALLOWED_OPTIONS={'maxHeartbeats','maxRecDepth','synthInstance.maxHeartbeats','synthInstance.maxSize'}
AUDIT=re.compile(r'^\s*#(?:print|check|eval|reduce|exit|synth|lint)\b')
DECL=re.compile(r'^(?:@\[[^\]]+\]\s*)?(?:(?:private|protected|noncomputable)\s+)*(?:theorem|lemma|def|abbrev|structure|inductive|instance|variable|universe)\b')
SCOPED=re.compile(r'^set_option\s+(\S+)\s+(\d+)\s+in\s*$')

def without_comments(text):
    out=[];i=0;n=len(text)
    while i<n:
        if text.startswith('--',i):
            j=text.find('\n',i);i=n if j<0 else j
        elif text.startswith('/-',i):
            depth=1;i+=2
            while i<n and depth:
                if text.startswith('/-',i):depth+=1;i+=2
                elif text.startswith('-/',i):depth-=1;i+=2
                else:
                    if text[i]=='\n':out.append('\n')
                    i+=1
            assert depth==0,'Unterminated comment';out.append(' ')
        elif text[i]=='"':
            start=i;i+=1
            while i<n:
                if text[i]=='\\':i+=2
                elif text[i]=='"':i+=1;break
                else:i+=1
            out.append(text[start:i])
        else:out.append(text[i]);i+=1
    return ''.join(out)

def sanitize_module(text):
    clean=[]
    for line in without_comments(text).splitlines():
        if re.match(r'^import\s+',line) or AUDIT.match(line):continue
        if re.match(r'^\s*set_option\s+pp\.',line):continue
        clean.append(line)
    active={};out=[];pending=[]
    for line in clean:
        m=re.match(r'^set_option\s+(\S+)\s+(\d+)\s*$',line)
        if m:
            assert m[1] in ALLOWED_OPTIONS,m[1];active[m[1]]=m[2];continue
        if SCOPED.match(line) or not line.strip() or re.match(r'^@\[[^\]]+\]\s*$',line):
            pending.append(line);continue
        if DECL.match(line) and active:
            out.extend('set_option '+name+' '+value+' in' for name,value in active.items())
        out.extend(pending);pending=[];out.append(line)
    out.extend(pending);text='\n'.join(out)+'\n'
    text=re.sub(r'\n[ \t]*\n(?:[ \t]*\n)+','\n\n',text)
    assert not re.search(r'^set_option\s+\S+\s+\S+\s*$',text,re.M),'Unscoped option survived'
    assert not AUDIT.search(text),'Audit command survived'
    assert '"' not in text,'Convert input strings to checked numeric leaf streams first'
    return text.strip()+'\n'

def dependency_order(root_module,directories):
    table={}
    for directory in directories:
        for path in Path(directory).glob('*.lean'):table.setdefault(path.stem,path)
    visited=set();order=[]
    def visit(name):
        if name in visited:return
        assert name in table,'Missing source for '+name
        visited.add(name);path=table[name]
        for module in re.findall(r'^import\s+([\w.]+)',path.read_text(),re.M):
            if not module.startswith('Mathlib'):visit(module)
        order.append(path)
    visit(root_module);return order

def flattened_body(order,namespace):
    assert re.fullmatch(r'[A-Za-z_][A-Za-z_0-9]*',namespace)
    pieces=['namespace '+namespace+'\n'];records=[]
    for path in order:
        source=path.read_text();clean=sanitize_module(source)
        # Sections reproduce module-local open/variable/private-alias scopes.
        pieces.extend(['\nsection\n',clean,'end\n'])
        records.append(dict(module=path.stem,path=str(path),source_bytes=len(source.encode()),source_sha256=hashlib.sha256(source.encode()).hexdigest(),flattened_bytes=len(clean.encode()),flattened_sha256=hashlib.sha256(clean.encode()).hexdigest()))
    pieces.append('\nend '+namespace+'\n');return ''.join(pieces),records

def main():
    R=Path(__file__).resolve().parent;REPO=R.parents[2]
    directories=[R,REPO/'.oma/erdos64-round9/theta3/odd-contacts',REPO/'.oma/erdos64-round9/old-or-fresh',REPO/'.oma/erdos64-round9/theta5-missing',REPO/'.oma/erdos64-round9/odd-witness/leaf',REPO/'.oma/erdos64-round9/odd-witness',REPO/'.oma/erdos64-round9/turn-bridge/incidence',REPO/'.oma/erdos64-round6/theta3']
    order=dependency_order('Seed0Closure',directories);namespace='R10Seed0Certificate';body,records=flattened_body(order,namespace)
    module='R_Erdos64_erdos_64_R4_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1'
    credit='/-! Seed0 closure by janusnode. Source: checked round9 checkpoint\nhttps://github.com/janusnode/open-math-agents/tree/c5ac0deb33ba1c5a95a9cbde34f3fbbbe270787d/research/erdos64-round9-checkpoint\nand Janus round6 matching theory. Numeric data are checked in the Lean kernel. -/\n'
    native='import Mathlib\n\n'+credit+body+'\ntheorem Seed0StandaloneAudit : '+namespace+'.StageH2.RawH2 :=\n  '+namespace+'.StageH2.raw_h2\n#print axioms Seed0StandaloneAudit\n'
    site='import OMAReductions.'+module+'\nimport Mathlib\n\n'+credit+body+'\ntheorem OMA.solution : OMA.'+module+'.H2 :=\n  '+namespace+'.StageH2.raw_h2\n'
    path=R/'proofs/Erdos64.erdos_64.R4.H2.R1.H1.R1.H2.R1.H2.R2.H3.R1.H3.R1.H2.lean'
    assert len(site.encode())<=524288,len(site.encode())
    (R/'Seed0Standalone.lean').write_text(native);path.write_text(site)
    report=dict(root='Seed0Closure',namespace=namespace,proof_file=str(path),source_bytes=sum(x['source_bytes'] for x in records),site_bytes=len(site.encode()),site_sha256=hashlib.sha256(site.encode()).hexdigest(),native_bytes=len(native.encode()),modules=records,status='Source generated only; native and official checks still required')
    (R/'receipts/FLATTENED-SOURCE.json').write_text(json.dumps(report,indent=2)+'\n');print(json.dumps({k:v for k,v in report.items() if k!='modules'}),flush=True)
if __name__=='__main__':main()
