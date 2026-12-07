"""Rebuild a frozen source packet using an already installed pinned Mathlib.

No network setup is attempted. Supply the Lean executable and package-only
LEAN_PATH; all non-Mathlib helper modules are rebuilt from packet sources.
"""
from pathlib import Path
import argparse
import json
import os
import subprocess
import time


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--checkpoint", type=Path, required=True)
    parser.add_argument("--lean", type=Path, required=True)
    parser.add_argument("--lean-path", required=True)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    manifest = json.loads((args.checkpoint / "MANIFEST.json").read_text())
    args.output.mkdir(parents=True, exist_ok=False)
    env = dict(os.environ, LEAN_PATH=str(args.output)+os.pathsep+args.lean_path)
    report = {"success": False, "checks": [], "lean_version": subprocess.check_output([str(args.lean), "--version"], text=True).strip()}
    assert "4.33.1" in report["lean_version"]
    for module in manifest["lean_module_order"]:
        src = args.checkpoint / "lean" / (module+".lean")
        log = args.output / (module+".log")
        start = time.monotonic()
        with log.open("w") as handle:
            proc = subprocess.run([str(args.lean), "-DwarningAsError=true", "-R", str(args.checkpoint / "lean"),
                "-o", str(args.output / (module+".olean")), str(src)], env=env,
                stdout=handle, stderr=subprocess.STDOUT, timeout=240)
        row = {"module": module, "exit_code": proc.returncode, "seconds": time.monotonic()-start}
        report["checks"].append(row)
        print(json.dumps(row), flush=True)
        if proc.returncode:
            break
    report["success"] = len(report["checks"])==len(manifest["lean_module_order"]) and all(x["exit_code"]==0 for x in report["checks"])
    (args.output / "REPLAY.json").write_text(json.dumps(report, indent=2)+"\n")
    if not report["success"]:
        raise SystemExit(1)


if __name__ == "__main__":
    main()
