#!/usr/bin/env python3
"""Optional mathematical rebuild; NOT invoked by integrity verification/builder.

Requires an already built Formal Conjectures environment at the exact pins.
Every Lean invocation uses an explicit -o in the separate --output directory.
"""
import argparse,json,os,pathlib,shutil,subprocess
r=pathlib.Path(__file__).resolve().parent
p=argparse.ArgumentParser(description=__doc__);p.add_argument('--formal-conjectures',type=pathlib.Path,required=True);p.add_argument('--output',type=pathlib.Path,required=True);p.add_argument('--group',choices=['standalone','editable','research'],default='standalone');p.add_argument('--family',help='One isolated research family; omit to build all separately');a=p.parse_args()
formal=a.formal_conjectures.resolve();out=a.output.resolve();pins=json.loads((r/'PINS.json').read_text())
if out==r or r in out.parents:raise SystemExit('Use a separate build directory outside the integrity packet')
def capture(args,cwd=formal):return subprocess.check_output(args,cwd=cwd,text=True).strip()
assert capture(['git','rev-parse','HEAD'])==pins['formal_conjectures_commit'],'Formal Conjectures pin differs'
assert capture(['git','rev-parse','HEAD'],formal/'.lake/packages/mathlib')==pins['mathlib_commit'],'Mathlib pin differs'
lean=shutil.which('lean',path=capture(['lake','env','printenv','PATH']));assert lean,'Pinned Lean executable not found'
assert 'version 4.33.1,' in capture([lean,'--version']),'Lean pin differs'
base=capture(['lake','env','printenv','LEAN_PATH']);plans=json.loads((r/'REBUILD-PLAN.json').read_text());plan=plans[a.group]
if a.family:
 if a.group!='research' or a.family not in plans['research_families']:p.error('--family needs one listed research family with --group research')
 plan=[row for row in plan if row.get('family')==a.family]
for row in plan:
 source=r/row['source'];target=out/row['output'];target.parent.mkdir(parents=True,exist_ok=True)
 env=dict(os.environ,LEAN_PATH=os.pathsep.join([str(out/x) for x in row['search_roots']]+[base]))
 cmd=[lean]+(['-DwarningAsError=true'] if row.get('strict') else [])+['--root='+str(r/row['root']),'-o',str(target),str(source)]
 print('Building '+row['source'],flush=True);subprocess.run(cmd,cwd=formal,env=env,check=True)
print('Completed '+a.group+' rebuild. Consult the preserved exact source/replay/type-audit reports for theorem scope and expected axioms.')
