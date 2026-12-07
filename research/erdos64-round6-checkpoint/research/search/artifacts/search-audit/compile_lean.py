"""Strict compile of one audit-owned Lean module using pinned checked helpers."""
from pathlib import Path
import json
import os
import subprocess
import sys
import time

here = Path(__file__).resolve().parent
repo = here.parents[2]
formal = repo / ".oma/formal-conjectures"
toolchain = repo.parent / ".oma-tools/elan-home/toolchains/leanprover--lean4---v4.33.1/bin"
base = json.loads((here.parent / "theta2/THETA-TWO-REPLAY.json").read_text())["LEAN_PATH"].split(os.pathsep)[1:]
bridge_helpers = Path(os.environ.get("OMA_HELPER_DIR", str(here.parent / "full-turns/fresh-bridge-replay-20261207-115439")))
assert (bridge_helpers / "ThetaPublic.olean").is_file()
env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(here), str(bridge_helpers), str(here.parent / "full-turns"), str(repo / ".oma/erdos64-round5/overlap"), *base]))
for name in sys.argv[1:]:
    src = here / (name + ".lean")
    assert src.parent == here and src.is_file()
    start = time.monotonic()
    proc = subprocess.run([str(toolchain / "lean"), "-DwarningAsError=true", "-R", str(here), "-o", str(src.with_suffix(".olean")), str(src)], cwd=formal, env=env, text=True, capture_output=True, timeout=240)
    src.with_suffix(".log").write_text(proc.stdout + proc.stderr)
    print((proc.stdout + proc.stderr)[-18000:], flush=True)
    print(json.dumps({"module": src.stem, "exit_code": proc.returncode, "seconds": time.monotonic() - start}), flush=True)
    if proc.returncode:
        raise SystemExit(proc.returncode)
