"""Fresh strict backend replay with one exact frozen helper module root.

Writes only search-audit. No live overlap/helper directory enters LEAN_PATH.
The checked result is a partial backend checkpoint, never a closure claim.
"""
from pathlib import Path
import hashlib
import json
import os
import shutil
import subprocess
import time

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[2]
FORMAL = REPO / ".oma/formal-conjectures"
TOOLCHAIN = REPO.parent / ".oma-tools/elan-home/toolchains/leanprover--lean4---v4.33.1/bin"
BRIDGE = HERE.parent / "full-turns/checkpoint-bridge-20261207-115439"


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main():
    fresh = HERE / ("fresh-backend-replay-" + time.strftime("%Y%m%d-%H%M%S"))
    fresh.mkdir()
    base_report = json.loads((HERE.parent / "full-turns/BRIDGE-REPLAY.json").read_text())
    base = base_report["LEAN_PATH"].split(os.pathsep)[1:]
    env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(fresh), *base]))
    foundation = ["ThetaPublic", "ThetaSixNoFourth", "FullTurnPatchBridge",
                  "FullTurnContactIntervals", "FullTurnCoverageBridge", "FullTurnPatternMerge",
                  "FullTurnEnumeration", "FullTurnPruning", "FullTurnNatAdapter", "FullTurnWitnesses"]
    backend = ["FullTurnWitnessSemantics", "FullTurnWitnessParser", "FullTurnNextPatch",
               "FullTurnNextParser", "FullTurnPatchData", "FullTurnRawCatalog",
               "FullTurnRawNextChecks", "FullTurnDecodedMilestone", "FullTurnFastWitness",
               "FullTurnBackendIntegration"]
    root = ["FullTurnRawPatchBridge", "FullTurnRawPatchStatementAudit"]
    sources = [(name, BRIDGE / (name+".lean")) for name in foundation]
    sources += [(name, HERE / (name+".lean")) for name in backend]
    sources += [(name, HERE.parent / "raw-patch-bridge" / (name+".lean")) for name in root]
    report = {"status": "Fresh partial backend replay; complete rejecting-leaf coverage is NOT established",
              "success": False, "fresh_directory": str(fresh),
              "helper_checkpoint": str(BRIDGE), "LEAN_PATH": env["LEAN_PATH"],
              "lean_version": subprocess.check_output([str(TOOLCHAIN / "lean"), "--version"], text=True).strip(),
              "formal_conjectures": base_report["formal_conjectures"], "mathlib": base_report["mathlib"],
              "strict_warningAsError": True, "checks": [], "source_map": []}
    for name, source in sources:
        assert source.is_file(), source
        target = fresh / (name+".lean")
        shutil.copy2(source, target)
        report["source_map"].append({"module": name, "original": str(source),
            "snapshot": str(target), "bytes": target.stat().st_size, "sha256": digest(target)})
    (fresh / "REPLAY.json").write_text(json.dumps(report, indent=2)+"\n")
    for name, source in sources:
        snapshot = fresh / (name+".lean")
        log = fresh / (name+".log")
        start = time.monotonic()
        command = [str(TOOLCHAIN / "lean"), "-DwarningAsError=true", "-R", str(fresh),
                   "-o", str(fresh / (name+".olean")), str(snapshot)]
        with log.open("w") as handle:
            proc = subprocess.run(command, cwd=FORMAL, env=env, stdout=handle,
                                  stderr=subprocess.STDOUT, timeout=240)
        output = log.read_text()
        check = {"module": name, "exit_code": proc.returncode,
                 "seconds": round(time.monotonic()-start, 3), "source_sha256": digest(snapshot),
                 "log": str(log), "log_sha256": digest(log),
                 "axiom_lines": [line for line in output.splitlines() if "axiom" in line],
                 "original_unchanged": digest(source)==digest(snapshot)}
        report["checks"].append(check)
        (fresh / "REPLAY.json").write_text(json.dumps(report, indent=2)+"\n")
        print(json.dumps(check), flush=True)
        if proc.returncode:
            print(output[-14000:], flush=True)
            break
    report["success"] = len(report["checks"])==len(sources) and all(x["exit_code"]==0 and x["original_unchanged"] for x in report["checks"])
    report["source_lean_bytes"] = sum(x["bytes"] for x in report["source_map"])
    (fresh / "REPLAY.json").write_text(json.dumps(report, indent=2)+"\n")
    (HERE / "BACKEND-FRESH-REPLAY.json").write_text(json.dumps(report, indent=2)+"\n")
    print(json.dumps({"success": report["success"], "checks": len(report["checks"]),
                      "fresh_directory": str(fresh), "source_lean_bytes": report["source_lean_bytes"]}), flush=True)
    if not report["success"]:
        raise SystemExit(1)


if __name__ == "__main__":
    main()
