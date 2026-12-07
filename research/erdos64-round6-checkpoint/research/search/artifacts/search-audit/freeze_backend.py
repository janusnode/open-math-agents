"""Freeze the successful partial backend replay and exact portable inventory."""
from pathlib import Path
import hashlib
import json
import shutil
import time

HERE = Path(__file__).resolve().parent


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main():
    replay = json.loads((HERE / "BACKEND-FRESH-REPLAY.json").read_text())
    assert replay["success"] and len(replay["checks"])==22
    original = json.loads((HERE / "MANIFEST.json").read_text())
    for name, meta in original["files"].items():
        assert sha(HERE / name)==meta["sha256"], name
    checkpoint = HERE / ("checkpoint-backend-"+time.strftime("%Y%m%d-%H%M%S"))
    checkpoint.mkdir()
    rows = []

    def copy(source, rel, role):
        target = checkpoint / rel
        target.parent.mkdir(parents=True, exist_ok=True)
        shutil.copy2(source, target)
        rows.append({"path": str(rel), "role": role, "bytes": target.stat().st_size,
                     "sha256": sha(target), "original_source": str(source)})

    for source in replay["source_map"]:
        snap = Path(source["snapshot"])
        assert sha(snap)==source["sha256"]
        copy(snap, Path("lean") / snap.name, "strict_checked_lean_source")
    audit_names = set(original["files"]) | {"MANIFEST.json"}
    audit_names |= {"compile_lean.py", "replay_backend.py", "rebuild_checkpoint.py", "freeze_backend.py",
                    "align_stream.py", "generate_raw_certificates.py", "emit_raw_lean.py",
                    "CHECKPOINT-STATUS.txt", "BACKEND-FRESH-REPLAY.json", "RAW-LEAN-EMISSION.json",
                    "ALIGNED-STREAM-RESULT.json", "DECODED-MILESTONE-SOURCE.json"}
    for name in sorted(audit_names):
        copy(HERE / name, Path("artifacts/search-audit") / name, "audit_or_rebuild_evidence")
    for source in sorted((HERE / "raw-certificates").glob("*.json")):
        copy(source, Path("artifacts/search-audit/raw-certificates") / source.name, "python_leaf_data_not_complete_lean_coverage")
    scout = HERE.parent / "full-turns"
    scout_manifest = json.loads((scout / "MANIFEST.json").read_text())
    for name in sorted(set(scout_manifest["files"]) | {"MANIFEST.json"}):
        if name in scout_manifest["files"]:
            assert sha(scout / name)==scout_manifest["files"][name]["sha256"]
        copy(scout / name, Path("artifacts/full-turns") / name, "frozen_python_scout_input")
    copy(HERE / "rebuild_checkpoint.py", Path("rebuild_checkpoint.py"), "portable_strict_rebuild_driver")
    copy(HERE / "CHECKPOINT-STATUS.txt", Path("STATUS.txt"), "checked_unchecked_boundary")
    copy(HERE / "BACKEND-FRESH-REPLAY.json", Path("REPLAY.json"), "strict_fresh_replay_record")
    manifest = {"status": "FROZEN PARTIAL CHECKPOINT:22 positive patches+14 N embeddings checked; full rejecting-leaf coverage NOT established",
                "dependency_family": "BASELINE full-turns checkpoint-bridge-20261207-115439; later fast/rooted cores need separate coherent replay",
                "original_audit_files_unchanged": len(original["files"]),
                "completed_ground_checks": {"positive_raw_patches": 22, "canonical_next_maps": 14, "decoded_C32": 1,
                    "python_complete_leaf_records": 13527, "complete_lean_rejecting_leaf_coverage": False},
                "lean_module_order": [x["module"] for x in replay["source_map"]],
                "backend_module_sources": [{"module": x["module"], "path": "lean/"+x["module"]+".lean", "sha256": x["sha256"]} for x in replay["source_map"][10:20]],
                "source_lean_bytes": replay["source_lean_bytes"],
                "dependencies": {"lean": replay["lean_version"], "formal_conjectures": replay["formal_conjectures"],
                    "mathlib": replay["mathlib"], "helper_source_map": replay["source_map"][:10]},
                "excluded": ["compiled .olean", "operational .log", "caches", "Current-MRV-stream text (derived, unverified whole stream)"],
                "files": rows}
    (checkpoint / "MANIFEST.json").write_text(json.dumps(manifest, indent=2)+"\n")
    pointer = {"checkpoint": str(checkpoint), "manifest": str(checkpoint / "MANIFEST.json"),
               "manifest_sha256": sha(checkpoint / "MANIFEST.json"), "files": len(rows),
               "source_lean_bytes": replay["source_lean_bytes"], "status": manifest["status"]}
    (HERE / "FROZEN-BACKEND-CHECKPOINT.json").write_text(json.dumps(pointer, indent=2)+"\n")
    print(json.dumps(pointer))


if __name__ == "__main__":
    main()
