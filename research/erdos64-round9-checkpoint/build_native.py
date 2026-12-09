"""Rebuild the exact modular proof from source against the pinned Lean/Mathlib."""
from pathlib import Path
import argparse,hashlib,json,os,subprocess,time

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--formal-conjectures',required=True,type=Path)
    p.add_argument('--lean',required=True,type=Path)
    p.add_argument('--output',required=True,type=Path)
    p.add_argument('--git',default='git')
    a=p.parse_args();root=Path(__file__).resolve().parent
    fc=a.formal_conjectures.resolve();lean=a.lean.resolve();out=a.output.resolve()
    assert root not in [out,*out.parents], 'Output must be outside the immutable packet'
    pins=json.loads((root/'RESULT.json').read_text())
    def git_head(where):
        return subprocess.check_output([a.git,'-C',str(where),'rev-parse','HEAD'],text=True,timeout=30).strip()
    assert git_head(fc)==pins['formal_conjectures'],'Wrong formal-conjectures commit'
    assert git_head(fc/'.lake/packages/mathlib')==pins['mathlib'],'Wrong Mathlib commit'
    version=subprocess.check_output([str(lean),'--version'],text=True,timeout=30)
    assert 'version 4.33.1,' in version,version
    prefix=Path(subprocess.check_output([str(lean),'--print-prefix'],text=True,timeout=30).strip())
    order=json.loads((root/'NATIVE-BUILD-ORDER.json').read_text())['modules']
    out.mkdir(parents=True,exist_ok=True)
    assert not list(out.glob('*.olean')),'Use a fresh output directory'
    paths=[out,*sorted((fc/'.lake/packages').glob('*/.lake/build/lib/lean')),fc/'.lake/build/lib/lean',prefix/'lib/lean']
    env=dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,paths)));records=[]
    sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
    for index,row in enumerate(order):
        src=root/row['source'];assert sha(src)==row['sha256']
        name=row['module'];log=out/(name+'.log');target=out/(name+'.olean');start=time.monotonic()
        with log.open('wb') as handle:
            result=subprocess.run([str(lean),'-DwarningAsError=true','-R',str(root/'native'),'-o',str(target),str(src)],cwd=fc,env=env,stdout=handle,stderr=subprocess.STDOUT,timeout=600)
        entry=dict(module=name,source_sha256=sha(src),exit_code=result.returncode,seconds=time.monotonic()-start,log_sha256=sha(log),output_sha256=sha(target) if result.returncode==0 else None)
        records.append(entry);(out/'REPLAY.json').write_text(json.dumps(dict(lean=version,records=records,complete=len(records)==len(order) and result.returncode==0),indent=2)+'\n')
        print(f'{index+1}/{len(order)} {name}: '+('PASS' if result.returncode==0 else 'FAIL'),flush=True)
        if result.returncode:raise SystemExit(result.returncode)
    print('Complete modular source replay passed. This is not a site CI result.')
if __name__=='__main__':main()
