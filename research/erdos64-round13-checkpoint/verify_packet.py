"""Check the archived files and receipts. For a fresh Lean build use replay.py."""
from pathlib import Path
import hashlib
import json
import re

if not __debug__:
    raise RuntimeError("Run without Python optimization flags")

root = Path(__file__).resolve().parent
def read(name):
    return json.loads((root / name).read_text())

def digest(data):
    return hashlib.sha256(data).hexdigest()

def file_hash(name):
    return digest((root / name).read_bytes())

manifest = read("PACKET-MANIFEST.json")
assert manifest["author"] == "janusnode"
assert manifest["whole_erdos64_proved"] is False
files = manifest["files"]
for name, row in files.items():
    path = root / name
    assert path.is_file() and path.resolve().is_relative_to(root), name
    assert file_hash(name) == row["sha256"] and path.stat().st_size == row["bytes"], name
assert set(p.stem for p in (root / 'lean').glob('*.lean')) == {
    Path(name).stem for name in files if name.startswith("lean/") and name.endswith(".lean")
}
sums = {k: v["sha256"] for k, v in files.items()}
sums["PACKET-MANIFEST.json"] = file_hash("PACKET-MANIFEST.json")
expected = "".join(f"{h}  {n}\n" for n, h in sorted(sums.items()))
assert (root / "SHA256SUMS.txt").read_text() == expected

receipts = read("lean-receipts.json")
keys = {}
allowed = {"propext", "Classical.choice", "Quot.sound"}
reports = {}
def verify(n):
    if n in keys:
        return keys[n]
    filename = f"lean/{n}.lean"
    src = (root / filename).read_text()
    row = receipts[n]
    assert row["module"] == n and row["source"] == files[filename]["sha256"], n
    assert "4.33.1" in row["lean"] and re.fullmatch("[0-9a-f]{64}", row["object"])
    assert not re.search(r"\b(sorry|sorryAx|axiom|unsafe|native_decide|admit)\b", src), n
    children = [d for d in re.findall(r"^import (\S+)", src, re.M) if d.split(".")[0] != "Mathlib"]
    dep_keys = [verify(d) for d in children]
    key = digest(json.dumps([row["lean"], row["source"], dep_keys]).encode())
    assert key == row["key"], n
    assert digest(row["output"].encode()) == row["log"], n
    for line in row["output"].splitlines():
        m = re.fullmatch(r"'(.*)' depends on axioms: \[(.*)\]", line)
        assert m and set(m[2].split(", ")) <= allowed, (n, line)
        reports[n, m[1]] = m[2]
    keys[n] = key
    return key

verify("Complete22")
assert len(keys) == manifest["required_modules"] == 1041
assert ("Complete22", "TwentyTwo.common_length") in reports
assert ("Complete22", "TwentyTwo.girth_twenty_two") in reports
for n in manifest["other_targets"]:
    verify(n)
assert set(keys) == set(receipts) == {p.stem for p in (root / 'lean').glob('*.lean')}
print(f"Verified {len(keys)} source receipts, {len(reports)} axiom reports, {len(files)} packaged files.")
print("Theorem uses", reports["Complete22", "TwentyTwo.girth_twenty_two"])

if "held.json" in files:
    held = read("held.json")
    assert held["submitted"] is False
    for name, d in held["files"].items():
        r = read(d["receipt"])
        v = read(d["verdict"])
        assert r["file"] == v["file"] == name and r["exit_code"] == 0
        assert file_hash("held/" + name) == r["source_sha256"]
        assert (root / "held" / name).stat().st_size == r["source_bytes"] <= 512 * 1024
        assert file_hash(d["verdict"]) == r["verdict_sha256"]
        assert r["guard_ok"] and "OMA guard: ok" in v["log"]
        assert not r["timeout"] and not r.get("memory_limited", False)
        assert r["verdict"] == v["verdict"] == "accepted" and v["ok"]
        assert v["prerequisite"] == d["prerequisite"]
    print("Verified local project checker receipts for", len(held["files"]), "held proposals.")
if "kernel.json" in files:
    kernel = read("kernel.json")
    assert kernel["object"] == receipts["Complete22"]["object"]
    assert kernel["command"][-1] == "Complete22" and "--fresh" in kernel["command"]
    assert kernel["code"] == 0 and kernel["hit_limit"] is None
    print("Fresh kernel replay receipt matches the recorded build.")
