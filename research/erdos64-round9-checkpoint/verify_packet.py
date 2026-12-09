"""Verify packet hashes, source closure, and exact-source check receipts."""
from pathlib import Path
import hashlib,json,re
R=Path(__file__).resolve().parent
def main():
    manifest=json.loads((R/'PACKET-MANIFEST.json').read_text())
    expected=set(manifest['files'])|{'PACKET-MANIFEST.json','SHA256SUMS.txt'}
    actual={p.relative_to(R).as_posix() for p in R.rglob('*') if p.is_file()}
    assert actual==expected,(sorted(actual-expected),sorted(expected-actual))
    for name,row in manifest['files'].items():
        p=R/name;assert not p.is_symlink();data=p.read_bytes()
        assert len(data)==row['bytes'] and hashlib.sha256(data).hexdigest()==row['sha256'],name
        assert not re.search(rb'/' + rb'Users/' + rb'[^/\s]+/',data),name
        assert not re.search(rb'\b(?:github_pat_[A-Za-z0-9_]+|gh[pousr]_[A-Za-z0-9]{20,})\b',data),name
    order=json.loads((R/'NATIVE-BUILD-ORDER.json').read_text())['modules'];done=set()
    for row in order:
        src=R/row['source'];assert hashlib.sha256(src.read_bytes()).hexdigest()==row['sha256']
        imports=re.findall(r'^import ([\w.]+)',src.read_text(),re.M)
        assert all(x.startswith('Mathlib') or x in done for x in imports),row['module']
        if row['module']=='ThetaTripleMissingPublic':
            old=json.loads((R/'audit/round6/TRIPLE-REPLAY.json').read_text())
            assert old['success'] and any(x['module']==row['module'] and x['sha256']==row['sha256'] and x['exitCode']==0 for x in old['checks'])
        else:
            assert any((lambda x:x.get('status')=='passed' and x.get('source_sha256')==row['sha256'])(json.loads((R/q).read_text())) for q in row['pass_receipts']),row['module']
        done.add(row['module'])
    assert len(order)==106 and 'NativeStatementAudit' in done
    print(f'PASS: {len(manifest["files"])} files; 106 exact-source checked native modules; whole Erdős64 remains open.')
if __name__=='__main__':main()
