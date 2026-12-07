from pathlib import Path
import os, subprocess, sys, time

here = Path(__file__).resolve().parent
repo = here.parents[2]
formal = repo / '.oma/formal-conjectures'
source = here / sys.argv[1]
assert source.parent == here and source.suffix == '.lean'
base = subprocess.check_output(['lake', 'env', 'printenv', 'LEAN_PATH'], cwd=formal, text=True).strip()
search = [here, here.parent / 'theta2', repo / '.oma/erdos64-round5/overlap',
          repo / '.oma/erdos64-round4/girth12-q2', repo / '.oma/erdos64-round4/girth12-unique-two']
env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, search)) + os.pathsep + base)
started = time.monotonic()
result = subprocess.run(['lean', '-R', str(here), '-o', str(source.with_suffix('.olean')), str(source)],
                        cwd=formal, env=env, text=True, capture_output=True, timeout=1200)
output = result.stdout + result.stderr
source.with_suffix('.log').write_text(output)
print(output[-22000:], end='')
print(f'COMPILE {source.name} {result.returncode} {time.monotonic()-started:.2f}s', flush=True)
raise SystemExit(result.returncode)
