#!/usr/bin/env python3
"""Prepare/seal the round6 portable checkpoint from explicit frozen allowlists.

Preflight does not write a packet or ZIP. Sealing is an explicit later action
requiring the actual public readback and all three frozen research inventories.
This builder never invokes Lean, Git, a network client, or a publication tool.
"""
from __future__ import annotations

import argparse
import datetime
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import re
import shutil
import subprocess
import sys
import tempfile
import zipfile


ROOT = Path(__file__).resolve().parent
REPO = ROOT.parents[1]
WORKSPACE = REPO.parent
PRIOR = ROOT.parent / "erdos64-round5/submission"
RID = "Erdos64.erdos_64.R4.H2.R1.H1.R1.H2.R1.H2.R2"
RED = "reductions/" + RID + ".lean"
REMOVED = "reductions/" + RID + ".H3.R1.lean"
SHA_RED = "052cac7227a238f85ea1cfe072a5db39eee31c05c5f428b6e2ae0b8f8e31241e"
OLD_HEAD = "4e235468f63ae96b2351d39b24b6a5c3e5417c5c"
PR_URL = "https://github.com/lefttosolve2/open-math-agents/pull/202097"
PIN_LEAN = "leanprover/lean4:v4.33.1"
PIN_FC = "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
PIN_MATHLIB = "0df444a360eaa60ab8c11dca51a86af692955474"
HISTORY = WORKSPACE / "audits/erdos64-december7-verified.zip"
HISTORY_SHA = "24763d0bfb512b681c893690b8ed2f7a1ce1d620160df107141e713d46f801b4"
HISTORY_ROOT = "erdos64-december7-verified"
CANDIDATES = (
    "proofs/Erdos64.erdos_64.R4.H2.R1.H1.R1.H2.R1.H1.R1.H2.lean",
    "proofs/Erdos64.erdos_64.R4.H2.R1.H1.R1.H2.R1.H2.R1.H2.lean",
    "proofs/" + RID + ".H1.lean", "proofs/" + RID + ".H2.lean", "proofs/" + RID + ".H4.lean",
    "reductions/Erdos64.erdos_64.R4.H2.R1.H1.R1.H2.R1.H1.R1.lean",
    "reductions/Erdos64.erdos_64.R4.H2.R1.H1.R1.H2.R1.H2.R1.lean", RED,
    "reductions/Erdos64.erdos_64.R4.H2.R1.H1.R1.H2.R1.H1.R2.lean",
    "proofs/Erdos64.erdos_64.R4.H2.R1.H1.R1.H2.R1.H1.R2.H1.lean",
)
FRESH = (RED,) + tuple("proofs/" + RID + "." + h + ".lean" for h in ("H1", "H2", "H4"))
PARENTS = tuple("reductions/" + s + ".lean" for s in (
    "Erdos64.erdos_64.R4", "Erdos64.erdos_64.R4.H2.R1",
    "Erdos64.erdos_64.R4.H2.R1.H1.R1", "Erdos64.erdos_64.R4.H2.R1.H1.R1.H2.R1"))
EDITABLE = (
    ".oma/erdos64-round5/overlap/ThetaPublic.lean",
    ".oma/erdos64-round5/overlap/ThetaSixNoFourth.lean",
    ".oma/erdos64-round6/theta2/ThetaTwoCoverage.lean",
    ".oma/erdos64-round6/theta2/ThetaTwoFourSupports.lean",
    ".oma/erdos64-round4/girth12-q2/DodecagonArcs.lean",
    ".oma/erdos64-round4/girth12-q2/ShortDetourCycle.lean",
    ".oma/erdos64-round4/girth12-q2/DodecagonSupport.lean",
    ".oma/erdos64-round4/girth12-q2/CleanDodecagonChain.lean",
    ".oma/erdos64-round6/theta3/ThetaThreeMatching.lean",
    ".oma/erdos64-round6/theta3/ThetaThreeGeometry.lean",
    ".oma/erdos64-round6/theta3/ThetaThreeSelection.lean",
    ".oma/erdos64-round6/theta3/ThetaThreeUncovered.lean",
    ".oma/erdos64-round6/theta3/ThetaTripleMissing.lean",
)
BUNDLES = (
    "theta2/ThetaTwoPublic.lean", "theta2/ThetaTwoInline.lean",
    "theta3/ThetaThreePublic.lean", "theta3/ThetaThreeInline.lean",
    "theta3/ThetaTripleMissingPublic.lean", "theta3/ThetaTripleMissingInline.lean",
)
TYPE_AUDITS = (
    "theta2/ThetaTwoStatementAudit.lean", "theta2/ThetaTwoInlineStatementAudit.lean",
    "theta3/ThetaThreeStatementAudit.lean", "theta3/ThetaThreeInlineStatementAudit.lean",
    "theta3/ThetaTripleMissingPublicStatementAudit.lean", "theta3/ThetaTripleMissingInlineStatementAudit.lean",
)
THETA2_REPORTS = (
    "BUNDLE-MANIFEST.json", "INLINE-VERIFICATION.json", "INLINE-SOURCE-AUDIT.json",
    "THETA-TWO-INLINE-REPLAY.json", "THETA-TWO-REPLAY.json", "VERIFICATION.json",
    "SOURCE-AUDIT.json", "REPORT.md", "INLINE-RESULT.md",
)
THETA3_REPORTS = (
    "BUNDLE-MANIFEST.json", "INLINE-BUNDLE-MANIFEST.json", "INLINE-REPLAY.json",
    "INLINE-SOURCE-AUDIT.json", "REPLAY.json", "SOURCE-AUDIT.json", "VERIFICATION.json",
    "FORMAL-RESULT.md", "TRIPLE-BUNDLE-MANIFEST.json", "TRIPLE-REPLAY.json",
    "TRIPLE-SOURCE-AUDIT.json", "TRIPLE-INLINE-SOURCE-AUDIT.json",
    "TRIPLE-BROADENING-FROZEN-INPUTS.json", "TRIPLE-FROZEN-COMPARISON.json",
    "TRIPLE-VERIFICATION.json", "TRIPLE-SEALED-HASHES.json", "TRIPLE-RESULT.md",
)
THETA2_METHODS = (
    "audit_theta_two.py", "audit_theta_two_inline.py", "bundle_theta_two.py",
    "bundle_theta_two_inline.py", "replay_theta_two.py", "replay_theta_two_inline.py",
)
THETA3_METHODS = (
    "bundle.py", "bundle_inline.py", "bundle_triple.py", "audit_source.py",
    "audit_triple.py", "replay.py", "replay_inline.py", "replay_triple.py", "compile.py",
)
REVIEWS = (
    "GLOBAL-PRESERVED-SOURCE-REVIEW.json", "GLOBAL-PRESERVED-SOURCE-REVIEW.md",
    "GLOBAL-PRESERVED-SOURCE-REVIEW.diff", "review_global_preservation.py",
    "PUBLISHER-PREPUBLICATION-REVIEW.json", "PUBLISHER-PREPUBLICATION-REVIEW.md",
    "UNIVERSAL-FINITE-ARCHITECTURE-REVIEW.json", "UNIVERSAL-FINITE-ARCHITECTURE-REVIEW.md",
    "UNIVERSAL-FINITE-REVIEW-INPUTS.json",
)
METHODS = ("build_global_reduction.py", "prepare_checker.py", "verify_one.py", "publish_current.py")
CHECKER_TOOLS = (
    "tools/check.sh", "tools/lint.py", "tools/oma_audit.lean", "tools/oma_stage.lean",
    "tools/proof_checkout.py", "tools/prooflen.py", "tools/large_proofs.txt",
)
REPLAY_GROUPS = (
    ("theta2/THETA-TWO-REPLAY.json", ("ThetaTwoPublic", "ThetaTwoStatementAudit"), "exit_code"),
    ("theta2/THETA-TWO-INLINE-REPLAY.json", ("ThetaTwoInline", "ThetaTwoInlineStatementAudit"), "exit_code"),
    ("theta3/REPLAY.json", ("ThetaThreePublic", "ThetaThreeStatementAudit"), "exitCode"),
    ("theta3/INLINE-REPLAY.json", ("ThetaThreeInline", "ThetaThreeInlineStatementAudit"), "exitCode"),
    ("theta3/TRIPLE-REPLAY.json", ("ThetaTripleMissingPublic", "ThetaTripleMissingPublicStatementAudit",
                                 "ThetaTripleMissingInline", "ThetaTripleMissingInlineStatementAudit"), "exitCode"),
)
REQUIRED_RESEARCH = ("formal", "search", "initial", "rooted", "raw-bridge", "initial-enumeration", "consumer", "raw0-diagnostic")


def digest(raw):
    return hashlib.sha256(raw).hexdigest()


def git_blob(raw):
    return hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()


def plain(path):
    path = Path(path)
    if path.is_symlink() or not path.is_file() or any(p.is_symlink() for p in path.parents):
        raise ValueError("Expected an ordinary explicit input file: " + str(path))
    return path.read_bytes()


def load(path):
    return json.loads(plain(path))


def safe_member(name):
    p = PurePosixPath(name)
    if (not name or p.is_absolute() or ".." in p.parts or "\\" in name or
        any(x in ("", ".") for x in name.split("/")) or
        re.search(r"(?i)(?:\.(?:olean|ilean|c|o|so|dylib|pyc)(?:\.|$)|(?:^|/)(?:\.git|\.lake|__pycache__)(?:/|$)|"
                  r"(?:^|[-_/])(?:assignment|lease|auth|credentials?|cookies?|tokens?)(?:[._/-]|$))", name)):
        raise ValueError("Unsafe/excluded packet member: " + name)
    return name


def normalize(raw, *, pr_body=False):
    """Portable evidence copy; preserve the original evidence hash separately."""
    text = raw.decode("utf-8")
    transforms = []
    if pr_body:
        updated = re.sub(r"(?m)^Tracking:.*(?:\n(?!\n).*)*\n?", "", text)
        if updated != text:
            transforms.append("removed operational tracking paragraph from public PR body copy")
            text = updated
    replacements = ((str(ROOT), "<round6>"), (str(REPO), "<repository>"), (str(WORKSPACE), "<workspace>"))
    for before, after in replacements:
        if before in text:
            transforms.append("normalized local path prefix to " + after)
            text = text.replace(before, after)
    if re.search(r"(?i)(?:gh[pousr]_[A-Za-z0-9_]{20,}|github_pat_[A-Za-z0-9_]{20,}|-----BEGIN .*PRIVATE KEY-----)", text):
        raise ValueError("Credential-like text in explicit evidence")
    if re.search(r'(?im)^\s*Lease\s*:\s*\S+|"(?:lease|assignment|auth(?:entication|orization)?|(?:access|refresh)_token|api_key|password|secret|cookie|credentials?)"\s*:', text):
        raise ValueError("Operational state in explicit evidence")
    if "/Users/" in text or re.search(r"(?:^|[\s\"'])/private/(?:tmp|var/folders)/", text):
        raise ValueError("Unnormalized machine-specific path in explicit evidence")
    return text.encode(), transforms


def history_check(raw):
    """Validate the old ZIP in memory; do not extract, rebuild or execute it."""
    import io
    if digest(raw) != HISTORY_SHA:
        raise ValueError("Historical 137-file archive hash changed")
    with zipfile.ZipFile(io.BytesIO(raw)) as z:
        names = z.namelist()
        if len(names) != 137 or len(set(names)) != 137 or z.testzip() is not None:
            raise ValueError("Historical archive inventory or CRC changed")
        prefix = HISTORY_ROOT + "/"
        if any(not n.startswith(prefix) for n in names):
            raise ValueError("Unexpected historical archive root")
        members = {n[len(prefix):]: z.read(n) for n in names}
        for name in members:
            safe_member(name)
        manifest = json.loads(members["PACKET-MANIFEST.json"])
        if set(members) != set(manifest["files"]) | {"PACKET-MANIFEST.json", "SHA256SUMS.txt"}:
            raise ValueError("Historical manifest inventory differs")
        if manifest["head"] != OLD_HEAD or len(manifest["files"]) != 135:
            raise ValueError("Historical public checkpoint differs")
        for name, rec in manifest["files"].items():
            data = members[name]
            if digest(data) != rec["sha256"] or len(data) != rec["bytes"]:
                raise ValueError("Historical inner member differs: " + name)
        sums = {name: rec["sha256"] for name, rec in manifest["files"].items()}
        sums["PACKET-MANIFEST.json"] = digest(members["PACKET-MANIFEST.json"])
        if members["SHA256SUMS.txt"].decode() != "".join(sums[n] + "  " + n + "\n" for n in sorted(sums)):
            raise ValueError("Historical checksum index differs")
    return {"sha256": HISTORY_SHA, "members": 137, "head": OLD_HEAD,
            "scope": "Historical eleven-candidate checkpoint, preserved byte for byte; not the current delta"}


class Packet:
    def __init__(self):
        self.files = {}
        self.evidence = {}
        self.sources = {}

    def add(self, target, raw, *, origin, portable=False, pr_body=False, expected=None, source_name=None):
        safe_member(target)
        if target in self.files:
            raise ValueError("Duplicate packet path: " + target)
        if expected is not None and digest(raw) != expected:
            raise ValueError("Frozen source/evidence hash changed: " + origin)
        copied, transforms = normalize(raw, pr_body=pr_body) if portable else (raw, [])
        self.files[target] = copied
        self.evidence[target] = {"origin": origin, "original_sha256": digest(raw), "original_bytes": len(raw),
                                 "packet_sha256": digest(copied), "packet_bytes": len(copied), "transforms": transforms}
        if source_name is not None:
            if portable or source_name in self.sources:
                raise ValueError("Source must be unique and copied byte for byte: " + source_name)
            self.sources[source_name] = {"packet_path": target, "sha256": digest(raw), "bytes": len(raw),
                                         "git_blob": git_blob(raw)}
        return copied

    def copy(self, path, target, **kwargs):
        try:
            origin = str(Path(path).relative_to(REPO))
        except ValueError:
            origin = str(Path(path).relative_to(WORKSPACE))
        return self.add(target, plain(path), origin=origin, **kwargs)

    def json(self, target, obj):
        safe_member(target)
        if target in self.files:
            raise ValueError("Duplicate generated path: " + target)
        self.files[target] = (json.dumps(obj, indent=2, ensure_ascii=False) + "\n").encode()


def explicit_inventory(manifest):
    """Accept only an explicit unique name->record map or path-record list."""
    value = manifest.get("files") or manifest.get("inventory")
    if isinstance(value, list):
        inventory = {}
        for rec in value:
            if not isinstance(rec, dict) or not isinstance(rec.get("path"), str):
                raise ValueError("Research inventory list needs explicit path records")
            name = safe_member(rec["path"])
            if name in inventory:
                raise ValueError("Duplicate frozen inventory path: " + name)
            inventory[name] = rec
    elif isinstance(value, dict):
        inventory = value
    else:
        raise ValueError("Research manifest needs an explicit files/inventory map or path-record list")
    if not inventory:
        raise ValueError("Research inventory is empty")
    return inventory


def research_checkpoint(packet, path, expected, family):
    path = path.resolve()
    allowed_root = ROOT / {"formal": "full-turns", "consumer": "full-turns", "search": "search-audit",
                           "initial": "initial-patch", "rooted": "rooted-patterns", "raw-bridge": "raw-patch-bridge",
                           "initial-enumeration": "initial-enumeration", "raw0-diagnostic": "raw0-diagnostic"}[family]
    owned = {"initial", "rooted", "raw-bridge", "initial-enumeration", "raw0-diagnostic"}
    is_root_frozen = family in owned and path == allowed_root / "FROZEN-MANIFEST.json"
    is_agent_checkpoint = (family in ("formal", "consumer", "search") and path.parent.parent == allowed_root and
                           path.parent.name.startswith("checkpoint-") and path.name == "MANIFEST.json")
    if not (is_root_frozen or is_agent_checkpoint):
        raise ValueError("Research input must be an explicit immutable checkpoint-*/MANIFEST.json under " + str(allowed_root))
    if not re.fullmatch(r"[0-9a-f]{64}", expected or ""):
        raise ValueError("Frozen research manifest needs its explicit SHA256")
    raw = plain(path)
    if digest(raw) != expected:
        raise ValueError("Frozen research manifest changed")
    manifest = json.loads(raw)
    inventory = explicit_inventory(manifest)
    target_root = "research/" + family
    packet.copy(path, target_root + "/MANIFEST.json", portable=True, expected=expected)
    modules = []
    for name, rec in inventory.items():
        safe_member(name)
        extensions = {".lean", ".json", ".txt", ".py", ".md", ".diff"} | ({".log"} if family in owned else set())
        if Path(name).suffix not in extensions:
            raise ValueError("Research checkpoint extension is excluded: " + name)
        if not isinstance(rec, dict) or not re.fullmatch(r"[0-9a-f]{64}", rec.get("sha256", "")):
            raise ValueError("Research member lacks exact hash/size: " + name)
        data = plain(path.parent / name)
        if len(data) != rec.get("bytes"):
            raise ValueError("Research size changed: " + name)
        target = target_root + "/" + name
        if family == "raw0-diagnostic" and name.endswith(".lean"):
            raise ValueError("Unfinished diagnostic code must remain .lean.txt, outside checked/rebuild groups")
        packet.copy(path.parent / name, target, portable=not name.endswith((".lean", ".py", ".lean.txt")), expected=rec["sha256"],
                    source_name=("research/" + family + "/" + name) if name.endswith(".lean") else None)
        if name.endswith(".lean"):
            modules.append(target)
    result = {"manifest_sha256": expected, "packet_manifest": target_root + "/MANIFEST.json",
            "status": manifest.get("status", "Frozen component checkpoint; whole implication unfinished"),
            "dependency_family": manifest.get("dependency_family", "BASELINE" if family != "consumer" else "FAST"),
            "completed_ground_checks": manifest.get("completed_ground_checks", {}),
            "whole_theta2_closure_complete": False, "members": len(inventory) + 1, "lean_sources": modules}
    if family == "raw0-diagnostic":
        result.update(rebuild_excluded=True, checked_Lean_family=False,
                      dependency_family="DIAGNOSTIC TEXT; not a checked module family",
                      rebuild_exclusion_reason="Diagnostic source text and bounded status only; no raw0 transition theorem")
    return result


def core(packet, *, public_receipt=None):
    prior = load(PRIOR / "public-receipt.json")
    if prior["head"] != OLD_HEAD or len(prior["source_sha256"]) != 11:
        raise ValueError("Prior exact public receipt differs")
    frozen = dict(prior["source_sha256"])
    del frozen[REMOVED]
    frozen[RED] = SHA_RED
    if set(frozen) != set(CANDIDATES):
        raise ValueError("Current ten-file path set differs")
    reviewed = load(ROOT / "review/GLOBAL-PRESERVED-SOURCE-REVIEW.json")
    if reviewed["sha256"] != SHA_RED or reviewed["proposed_local_publication_plan"]["source_sha256"] != frozen:
        raise ValueError("Current exact-source review differs")
    checker = load(ROOT / "checker-manifest.json")
    if checker["formal_conjectures"] != PIN_FC:
        raise ValueError("Formal Conjectures pin differs")
    fresh = load(ROOT / "submission/acceptance-bindings.json")
    earlier = load(PRIOR / "combined-acceptance-bindings.json")
    if set(fresh) != set(FRESH):
        raise ValueError("Fresh binding set differs")
    checked = {}
    for index, name in enumerate(CANDIDATES, 1):
        raw = packet.copy(ROOT / "submission" / name, "candidates/" + name, expected=frozen[name], source_name=name)
        if name != RED and (raw != plain(PRIOR / name) or git_blob(raw) != prior["git_blobs"][name]):
            raise ValueError("Retained public source changed: " + name)
        binding = fresh[name] if name in FRESH else earlier[name]
        verdict_path = ROOT / "submission" / binding["verdict"] if name in FRESH else REPO / binding["verdict_path"]
        # Never follow a binding into an arbitrary path.
        if verdict_path.resolve().parent not in {(ROOT / "submission").resolve(), PRIOR.resolve(),
                                                  (ROOT.parent / "erdos64-round4/submission").resolve()}:
            raise ValueError("Verdict path outside exact submission roots")
        if not re.fullmatch(r"[A-Za-z0-9_.-]+-verdict\.json", verdict_path.name):
            raise ValueError("Unexpected verdict filename")
        original = plain(verdict_path)
        verdict = json.loads(original)
        if (binding["source_sha256"] != frozen[name] or digest(original) != binding["verdict_sha256"] or
            verdict.get("file") != name or verdict.get("ok") is not True or verdict.get("verdict") != "accepted" or
            "sorryAx" in verdict.get("log", "")):
            raise ValueError("Exact accepted binding differs: " + name)
        axiom_rows = re.findall(r"depends on axioms:\s*\[([^\]]*)\]", verdict.get("log", ""))
        if not axiom_rows or any(not {a.strip() for a in row.split(",") if a.strip()} <=
                                  {"propext", "Classical.choice", "Quot.sound"} for row in axiom_rows):
            raise ValueError("Accepted verdict lacks its standard-axiom audit: " + name)
        if name in FRESH:
            if not (binding.get("checker_returncode") == 0 and binding.get("fresh_output") is True and
                    binding.get("post_source_hash_verified") is True):
                raise ValueError("Missing fresh successful acceptance provenance")
            if binding.get("checker_sha256") != checker["files"]["tools/check.sh"]:
                raise ValueError("Fresh check used another checker")
            if binding.get("checker_manifest_sha256") != digest(plain(ROOT / "checker-manifest.json")):
                raise ValueError("Fresh check used another checker input manifest")
            if name != RED and binding["dependency_source_hashes"][RED] != SHA_RED:
                raise ValueError("Dependent proof checked against another R2")
            if name != RED and any(binding["dependency_source_hashes"].get(p) != checker["files"][p] for p in PARENTS):
                raise ValueError("Dependent proof checked against another merged parent snapshot")
        target = "verdicts/" + str(index).zfill(2) + "-" + verdict_path.name
        normalized = packet.copy(verdict_path, target, portable=True, expected=binding["verdict_sha256"])
        checked[name] = {"source_sha256": frozen[name], "original_verdict_sha256": digest(original),
                         "packet_verdict": target, "packet_verdict_sha256": digest(normalized),
                         "provenance": "fresh exact accepted run" if name in FRESH else "retained exact prior accepted bytes"}
    for name in PARENTS:
        packet.copy(ROOT / "client-snapshot" / name, "parents/" + name,
                    expected=checker["files"][name], source_name="parent/" + name)
    # Bundling/replay records bind every new source and exact editable input.
    expected_sources = {}
    triple_base = load(ROOT / "theta3/BUNDLE-MANIFEST.json")
    if {r["path"] for r in triple_base["sources"]} != set(EDITABLE) - {
        ".oma/erdos64-round6/theta2/ThetaTwoFourSupports.lean", ".oma/erdos64-round6/theta3/ThetaTripleMissing.lean"}:
        raise ValueError("Theta3 editable input allowlist differs")
    expected_sources.update({r["path"]: r["sha256"] for r in triple_base["sources"]})
    two_bundle = load(ROOT / "theta2/BUNDLE-MANIFEST.json")
    expected_sources[".oma/erdos64-round6/theta2/ThetaTwoFourSupports.lean"] = two_bundle["modules"]["ThetaTwoFourSupports.lean"]
    triple_hashes = load(ROOT / "theta3/TRIPLE-SEALED-HASHES.json")
    expected_sources[".oma/erdos64-round6/theta3/ThetaTripleMissing.lean"] = triple_hashes["ThetaTripleMissing.lean"]["sha256"]
    for name in EDITABLE:
        packet.copy(REPO / name, "editable/theta/" + Path(name).name, expected=expected_sources[name], source_name=name)
    expected_public = {}
    replay_logs = []
    for name, modules, code_key in REPLAY_GROUPS:
        receipt = load(ROOT / name)
        checks = receipt["checks"]
        if receipt.get("success") is not True or {c["module"] for c in checks} != set(modules):
            raise ValueError("Replay receipt module set/success differs: " + name)
        # The older intermediate public receipt predates the explicit strict flag.
        if name != "theta3/REPLAY.json" and receipt.get("strict") is not True:
            raise ValueError("Fresh replay is not strict: " + name)
        for check in checks:
            if check[code_key] != 0:
                raise ValueError("Replay failed: " + check["module"])
            rel = str(Path(name).parent / (check["module"] + ".lean"))
            expected_public[rel] = check["sha256"]
            log_path = Path(check["log"])
            if log_path.parent.parent != ROOT / Path(name).parent or not log_path.parent.name.startswith("fresh-"):
                raise ValueError("Replay log outside frozen replay roots")
            replay_logs.append(log_path)
    if set(expected_public) != set(BUNDLES) | set(TYPE_AUDITS):
        raise ValueError("Replay-bound public/type-audit allowlist differs")
    for name in BUNDLES:
        packet.copy(ROOT / name, "standalone/" + name, expected=expected_public[name], source_name=name)
    for name in TYPE_AUDITS:
        packet.copy(ROOT / name, "type-audits/" + name, expected=expected_public[name], source_name=name)
    for name in THETA2_REPORTS:
        packet.copy(ROOT / "theta2" / name, "evidence/theta2/" + name, portable=True)
    for name in THETA3_REPORTS:
        packet.copy(ROOT / "theta3" / name, "evidence/theta3/" + name, portable=True)
    for path in replay_logs:
        packet.copy(path, "evidence/replay-logs/" + path.name, portable=True)
    for folder, names in (("theta2", THETA2_METHODS), ("theta3", THETA3_METHODS)):
        for name in names:
            packet.copy(ROOT / folder / name, "methods/original/" + folder + "/" + name)
    for name in METHODS:
        packet.copy(ROOT / name, "methods/original/" + name)
    for name in REVIEWS:
        packet.copy(ROOT / "review" / name, "reviews/" + name, portable=not name.endswith(".py"))
    for name in CHECKER_TOOLS:
        packet.copy(ROOT / "client-snapshot" / name, "checker/" + name, expected=checker["files"][name])
    for path, target in (
        (ROOT / "checker-manifest.json", "provenance/checker-manifest.json"),
        (ROOT / "submission/acceptance-bindings.json", "provenance/fresh-acceptance-bindings.json"),
        (PRIOR / "combined-acceptance-bindings.json", "provenance/prior-acceptance-bindings.json"),
        (PRIOR / "public-receipt.json", "publication/prior-public-receipt.json"),
        (ROOT / "submission/flat-reduction-source-manifest.json", "provenance/flat-reduction-source-manifest.json"),
        (ROOT / "submission/check-source-manifest.json", "provenance/check-source-manifest.json"),
        (ROOT / "submission/global-normal-form-preservation.json", "provenance/global-normal-form-preservation.json"),
    ):
        packet.copy(path, target, portable=True)
    for path, target in (
        (ROOT / "submission/review-status-post-publication.json", "publication/review-status-post-publication.json"),
        (ROOT / "open-rejections-final.json", "publication/site-open-rejections-final.json"),
    ):
        if path.is_file():
            packet.copy(path, target, portable=True)
    gap_report = ROOT / "full-turns/FINAL-CHECKPOINT-REPORT.txt"
    if gap_report.is_file():
        packet.copy(gap_report, "evidence/consumer/FINAL-CHECKPOINT-REPORT.txt", portable=True,
                    expected="353619067603cb40dc9ee3517f490ddb5f30d5d6546cea06272aacc4c1e9bde4")
    packet.copy(ROOT / "submission/PR_TITLE.txt", "publication/PR_TITLE.txt", portable=True)
    body = ROOT / "submission/PR_BODY_FINAL.txt"
    if not body.exists():
        body = ROOT / "submission/PR_BODY.txt"
    packet.copy(body, "publication/PR_BODY_PORTABLE.txt", portable=True, pr_body=True)
    historical = history_check(plain(HISTORY))
    packet.copy(HISTORY, "history/erdos64-december7-verified.zip", expected=HISTORY_SHA)
    for path, target in (
        (REPO / "LICENSE", "LICENSE"), (REPO / "NOTICE", "NOTICE"),
        (REPO / ".oma/formal-conjectures/LICENSE", "licenses/FormalConjectures-LICENSE"),
        (REPO / ".oma/formal-conjectures/.lake/packages/mathlib/LICENSE", "licenses/Mathlib-LICENSE"),
    ):
        packet.copy(path, target)
    publication = None
    if public_receipt is not None and public_receipt.exists():
        receipt = load(public_receipt)
        if (receipt.get("pr_url") != PR_URL or set(receipt.get("source_sha256", {})) != set(CANDIDATES) or
            receipt.get("source_sha256") != frozen or not re.fullmatch(r"[0-9a-f]{40}", receipt.get("head", "")) or
            not re.fullmatch(r"[0-9a-f]{40}", receipt.get("base", ""))):
            raise ValueError("Final actual publication receipt differs")
        for name in CANDIDATES:
            if receipt["git_blobs"][name] != packet.sources[name]["git_blob"]:
                raise ValueError("Public source blob differs: " + name)
        pr = receipt["pull_request"]
        if pr["headRefOid"] != receipt["head"] or pr["author"] != "janusnode" or pr["state"] != "open" or pr["isDraft"]:
            raise ValueError("Actual public author/head/readiness differs")
        if pr["title"] != plain(ROOT / "submission/PR_TITLE.txt").decode().strip():
            raise ValueError("Final public title differs")
        final_body = ROOT / "submission/PR_BODY_FINAL.txt"
        expected_body = plain(ROOT / "submission/PR_BODY.txt").decode().replace("{{HEAD}}", receipt["head"]).replace("{{BASE}}", receipt["base"])
        if body != final_body or plain(final_body).decode() != expected_body:
            raise ValueError("Final public description file differs from the reviewed publisher template/head/base")
        packet.copy(public_receipt, "publication/public-receipt.json", portable=True)
        publication = {"pr_url": PR_URL, "head": receipt["head"], "base": receipt["base"],
                       "tree": receipt["tree"], "source_url": "https://github.com/janusnode/open-math-agents/commit/" + receipt["head"],
                       "status": "Public update read back; upstream review, merge and credit pending", "candidate_files": list(CANDIDATES)}
    packet.json("CHECKED-ACCEPTANCE-BINDINGS.json", checked)
    packet.json("SOURCE-MANIFEST.json", {"candidate_files": list(CANDIDATES), "parent_files": list(PARENTS),
                                        "sources": packet.sources, "current_candidate_sha256": frozen,
                                        "freshly_rechecked_files": list(FRESH), "historical_archive": historical})
    return checker, publication


VERIFY = r'''#!/usr/bin/env python3
"""Offline inventory/hash/provenance checks only. No Lean, Git or network."""
import hashlib,io,json,pathlib,re,zipfile
r=pathlib.Path(__file__).resolve().parent
sha=lambda b:hashlib.sha256(b).hexdigest()
blob=lambda b:hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
m=json.loads((r/'PACKET-MANIFEST.json').read_text())
assert not any(p.is_symlink() for p in r.rglob('*')), 'Unexpected symlink'
assert {p.relative_to(r).as_posix() for p in r.rglob('*') if p.is_file()}==set(m['files'])|{'PACKET-MANIFEST.json','SHA256SUMS.txt'}, 'Inventory differs'
for n,c in m['files'].items():
 b=(r/n).read_bytes();assert sha(b)==c['sha256'] and len(b)==c['bytes'],n
sums={n:c['sha256'] for n,c in m['files'].items()};sums['PACKET-MANIFEST.json']=sha((r/'PACKET-MANIFEST.json').read_bytes())
assert (r/'SHA256SUMS.txt').read_text()==''.join(sums[n]+'  '+n+'\n' for n in sorted(sums)), 'Checksum index differs'
s=json.loads((r/'SOURCE-MANIFEST.json').read_text());e=json.loads((r/'EVIDENCE-MANIFEST.json').read_text())
assert len(s['candidate_files'])==10 and len(s['parent_files'])==4
assert sum(n.startswith('proofs/') for n in s['candidate_files'])==6
checker=json.loads((r/'provenance/checker-manifest.json').read_text())
for n in s['parent_files']:assert s['sources']['parent/'+n]['sha256']==checker['files'][n],n
for n,c in s['sources'].items():
 b=(r/c['packet_path']).read_bytes();assert sha(b)==c['sha256'] and blob(b)==c['git_blob'] and len(b)==c['bytes'],n
for n,c in e.items():
 b=(r/n).read_bytes();assert sha(b)==c['packet_sha256'] and len(b)==c['packet_bytes'],n
 if not c['transforms']:assert c['original_sha256']==c['packet_sha256'] and c['original_bytes']==c['packet_bytes'],n
cur=json.loads((r/'publication/public-receipt.json').read_text());old=json.loads((r/'publication/prior-public-receipt.json').read_text())
checked=json.loads((r/'CHECKED-ACCEPTANCE-BINDINGS.json').read_text())
fresh=json.loads((r/'provenance/fresh-acceptance-bindings.json').read_text());earlier=json.loads((r/'provenance/prior-acceptance-bindings.json').read_text())
assert set(checked)==set(s['candidate_files'])==set(cur['source_sha256'])
for n in s['candidate_files']:
 c=s['sources'][n];b=checked[n];orig=fresh[n] if n in fresh else earlier[n]
 assert cur['source_sha256'][n]==c['sha256']==b['source_sha256']==orig['source_sha256'],n
 assert cur['git_blobs'][n]==c['git_blob'] and orig['verdict_sha256']==b['original_verdict_sha256'],n
 raw=(r/b['packet_verdict']).read_bytes();v=json.loads(raw)
 assert sha(raw)==b['packet_verdict_sha256'] and v['file']==n and v['ok'] is True and v['verdict']=='accepted',n
 assert e[b['packet_verdict']]['original_sha256']==b['original_verdict_sha256'],n
 rows=re.findall(r'depends on axioms:\s*\[([^\]]*)\]',v.get('log',''));assert rows and all({a.strip() for a in row.split(',') if a.strip()}<={'propext','Classical.choice','Quot.sound'} for row in rows),n
 if n in fresh:
  assert orig['checker_returncode']==0 and orig['fresh_output'] is True and orig['post_source_hash_verified'] is True,n
  if n.startswith('proofs/'):assert orig['dependency_source_hashes']['reductions/Erdos64.erdos_64.R4.H2.R1.H1.R1.H2.R1.H2.R2.lean']==s['current_candidate_sha256']['reductions/Erdos64.erdos_64.R4.H2.R1.H1.R1.H2.R1.H2.R2.lean'],n
 if n.startswith('proofs/') or n not in fresh:assert old['source_sha256'][n]==c['sha256'] and old['git_blobs'][n]==c['git_blob'],n
p=json.loads((r/'PUBLICATION.json').read_text());assert (p['head'],p['base'],p['pr_url'])==(cur['head'],cur['base'],cur['pr_url'])==(m['head'],m['base'],m['pr_url'])
red='reductions/Erdos64.erdos_64.R4.H2.R1.H1.R1.H2.R1.H2.R2.lean'
review=json.loads((r/'reviews/GLOBAL-PRESERVED-SOURCE-REVIEW.json').read_text());assert review['sha256']==s['sources'][red]['sha256']=='052cac7227a238f85ea1cfe072a5db39eee31c05c5f428b6e2ae0b8f8e31241e'
for folder,report in [('theta2','THETA-TWO-REPLAY.json'),('theta2','THETA-TWO-INLINE-REPLAY.json'),('theta3','REPLAY.json'),('theta3','INLINE-REPLAY.json'),('theta3','TRIPLE-REPLAY.json')]:
 rp=json.loads((r/'evidence'/folder/report).read_text());assert rp['success'] is True
 for c in rp['checks']:assert c.get('exit_code',c.get('exitCode'))==0 and s['sources'][folder+'/'+c['module']+'.lean']['sha256']==c['sha256']
for family,c in json.loads((r/'RESEARCH-CHECKPOINTS.json').read_text()).items():
 fm=json.loads((r/c['packet_manifest']).read_text());inv=fm.get('files') or fm.get('inventory');root=pathlib.PurePosixPath(c['packet_manifest']).parent
 if isinstance(inv,list):
  assert all(isinstance(x,dict) and isinstance(x.get('path'),str) for x in inv)
  assert len({x['path'] for x in inv})==len(inv),'Duplicate research inventory member'
  inv={x['path']:x for x in inv}
 assert isinstance(inv,dict) and inv
 assert c['whole_theta2_closure_complete'] is False
 assert e[c['packet_manifest']]['original_sha256']==c['manifest_sha256']
 for n,v in inv.items():
  target=str(root/n);ec=e[target];assert ec['original_sha256']==v['sha256'] and ec['original_bytes']==v['bytes'],target
plans=json.loads((r/'REBUILD-PLAN.json').read_text());families=plans['research_families']
assert 'raw0-diagnostic' not in families and not any(x.get('family')=='raw0-diagnostic' for x in plans['research'])
assert len({c['output_root'] for c in families.values()})==len(families),'Research build roots overlap'
for family,c in families.items():
 rows=[x for x in plans['research'] if x['family']==family]
 assert {x['module'] for x in rows}==set(c['module_sources'])==set(c['module_sha256'])
 for x in rows:
  assert x['search_roots']==[c['output_root']] and x['output']==c['output_root']+'/'+x['module']+'.olean','Research families mixed'
  assert x['source']==c['module_sources'][x['module']] and sha((r/x['source']).read_bytes())==x['source_sha256']==c['module_sha256'][x['module']]
h=(r/'history/erdos64-december7-verified.zip').read_bytes();assert sha(h)=='24763d0bfb512b681c893690b8ed2f7a1ce1d620160df107141e713d46f801b4'
with zipfile.ZipFile(io.BytesIO(h)) as z:
 assert len(z.namelist())==137 and len(set(z.namelist()))==137 and z.testzip() is None
 prefix='erdos64-december7-verified/';hm=json.loads(z.read(prefix+'PACKET-MANIFEST.json'));assert hm['head']=='4e235468f63ae96b2351d39b24b6a5c3e5417c5c'
 assert set(z.namelist())=={prefix+n for n in hm['files']}|{prefix+'PACKET-MANIFEST.json',prefix+'SHA256SUMS.txt'}
 for n,c in hm['files'].items():
  b=z.read(prefix+n);assert sha(b)==c['sha256'] and len(b)==c['bytes'],n
print('PASS: round6 exact inventory/hashes,10 candidates,4 parents,accepted bindings,public source blobs,immutable research evidence and historical137-file ZIP. No Lean/network run.')
'''


REBUILD = r'''#!/usr/bin/env python3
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
'''


def rebuild_plan(packet, research):
    plan = {"standalone": [], "editable": [], "research": []}
    for name in BUNDLES + TYPE_AUDITS:
        family = str(Path(name).parent)
        is_audit = name in TYPE_AUDITS
        source = ("type-audits/" if is_audit else "standalone/") + name
        root = ("type-audits/" if is_audit else "standalone/") + family
        output = "standalone/" + str(Path(name).with_suffix(".olean"))
        plan["standalone"].append({"source": source, "root": root, "output": output,
                                    "search_roots": ["standalone/" + family],
                                    "strict": name != "theta3/ThetaThreePublic.lean"})
    for name in EDITABLE:
        stem = Path(name).stem
        plan["editable"].append({"source": "editable/theta/" + stem + ".lean", "root": "editable/theta",
                                 "output": "editable/theta/" + stem + ".olean", "search_roots": ["editable/theta"],
                                 "strict": False})
    # Every research family gets a complete isolated build root. In particular,
    # the BASELINE and FAST versions of PatternMerge/Enumeration are NEVER
    # deduplicated across families, even when many other sources are identical.
    dependencies = {"formal": [], "search": [], "consumer": [], "initial": ["formal"],
                    "rooted": ["formal"], "raw-bridge": ["search"],
                    "initial-enumeration": ["formal", "initial"]}
    plan["research_families"] = {}
    for family, component in research.items():
        if family == "raw0-diagnostic":
            if component["lean_sources"]:
                raise ValueError("Raw0 diagnostic entered checked rebuild sources")
            continue
        required = dependencies[family]
        if any(x not in research for x in required):
            raise ValueError("Frozen dependency family missing for " + family + ": " + ",".join(required))
        candidates = [p for dep in required for p in research[dep]["lean_sources"]]
        if family in {"initial", "initial-enumeration"}:
            candidates.append("editable/theta/ThetaTwoCoverage.lean")
        candidates += component["lean_sources"]
        module_paths = {}
        for name in candidates:
            module = Path(name).stem
            if not re.fullmatch(r"[A-Za-z][A-Za-z0-9_]*", module):
                raise ValueError("Unexpected flat Lean module filename: " + name)
            if module in module_paths and packet.files[name] != packet.files[module_paths[module]]:
                raise ValueError("Conflicting snapshots WITHIN coherent " + family + " family: " + module)
            module_paths[module] = name
        output_root = "research-build/" + family
        snapshot = {m: digest(packet.files[n]) for m, n in sorted(module_paths.items())}
        plan["research_families"][family] = {"output_root": output_root,
            "dependency_families": required, "dependency_family": component["dependency_family"],
            "module_sources": dict(sorted(module_paths.items())), "module_sha256": snapshot}
        component["rebuild_output_root"] = output_root
        component["rebuild_dependency_families"] = required
        todo = dict(module_paths)
        built = set()
        while todo:
            ready = []
            for module, name in todo.items():
                imports = []
                for line in re.findall(r"(?m)^\s*import\s+([^\n]+)", packet.files[name].decode()):
                    imports.extend(line.split("--", 1)[0].split())
                local = [i for i in imports if not (i == "Mathlib" or i.startswith("Mathlib."))]
                missing = set(local) - set(module_paths)
                if missing:
                    raise ValueError("Frozen " + family + " dependency missing for " + module + ": " + ",".join(sorted(missing)))
                if set(local) <= built:
                    ready.append(module)
            if not ready:
                raise ValueError("Research module dependency cycle in " + family)
            for module in sorted(ready):
                name = todo.pop(module)
                plan["research"].append({"family": family, "module": module,
                    "source": name, "source_sha256": snapshot[module], "root": str(Path(name).parent),
                    "output": output_root + "/" + module + ".olean",
                    "search_roots": [output_root], "strict": True})
                built.add(module)
    return plan


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--preflight", action="store_true")
    mode.add_argument("--seal", action="store_true")
    parser.add_argument("--output", type=Path, default=WORKSPACE / "audits/erdos64-december7-round6")
    parser.add_argument("--public-receipt", type=Path, default=ROOT / "submission/public-receipt.json")
    parser.add_argument("--head")
    parser.add_argument("--base")
    parser.add_argument("--formal-checkpoint", type=Path)
    parser.add_argument("--formal-sha256")
    parser.add_argument("--search-checkpoint", type=Path)
    parser.add_argument("--search-sha256")
    parser.add_argument("--initial-checkpoint", type=Path)
    parser.add_argument("--initial-sha256")
    parser.add_argument("--rooted-checkpoint", type=Path)
    parser.add_argument("--rooted-sha256")
    parser.add_argument("--consumer-checkpoint", type=Path)
    parser.add_argument("--consumer-sha256")
    parser.add_argument("--raw-bridge-checkpoint", type=Path)
    parser.add_argument("--raw-bridge-sha256")
    parser.add_argument("--initial-enumeration-checkpoint", type=Path)
    parser.add_argument("--initial-enumeration-sha256")
    parser.add_argument("--raw0-diagnostic-checkpoint", type=Path)
    parser.add_argument("--raw0-diagnostic-sha256")
    args = parser.parse_args()
    dest = args.output.resolve()
    archive, sidecar = dest.with_suffix(".zip"), dest.with_suffix(".zip.sha256")
    if any(p.exists() for p in (dest, archive, sidecar)):
        raise ValueError("Checkpoint output already exists; preserve existing directories/archives")
    packet = Packet()
    checker, publication = core(packet, public_receipt=args.public_receipt)
    research = {}
    for family in ("formal", "search", "initial", "rooted", "consumer", "raw-bridge", "initial-enumeration", "raw0-diagnostic"):
        option = family.replace("-", "_")
        path, expected = getattr(args, option + "_checkpoint"), getattr(args, option + "_sha256")
        if bool(path) != bool(expected):
            raise ValueError("Checkpoint path and its frozen SHA256 must be supplied together")
        if path:
            research[family] = research_checkpoint(packet, path, expected, family)
    if "initial" in research:
        if "formal" not in research:
            raise ValueError("Initial checkpoint requires its frozen formal dependency checkpoint")
        initial_replay = json.loads(packet.files["research/initial/INITIAL-REPLAY.json"])
        if not (initial_replay.get("success") is True and initial_replay.get("strict") is True and
                initial_replay.get("formal_conjectures") == PIN_FC and initial_replay.get("mathlib") == PIN_MATHLIB):
            raise ValueError("Initial patch strict replay/pins differ")
        if {c["module"] for c in initial_replay["checks"]} != {"ThetaTwoCoverage", "InitialThetaTwoPatch", "InitialThetaTwoStatementAudit"}:
            raise ValueError("Initial patch expected three-check replay differs")
        dep_sha = packet.evidence["research/formal/REPLAY.json"]["original_sha256"]
        if (initial_replay["dependency_replay_sha256"] != dep_sha or
                packet.evidence["research/initial/DEPENDENCY-REPLAY.json"]["original_sha256"] != dep_sha):
            raise ValueError("Initial patch consumed dependency receipt differs")
        for module, rec in initial_replay["dependency_modules"].items():
            if rec["exit_code"] != 0 or packet.sources["research/formal/" + module + ".lean"]["sha256"] != rec["source_sha256"]:
                raise ValueError("Initial patch consumed another helper snapshot: " + module)
        for rec in initial_replay["checks"]:
            name = rec["module"]
            source = "editable/theta/ThetaTwoCoverage.lean" if name == "ThetaTwoCoverage" else "research/initial/" + name + ".lean"
            if rec["exit_code"] != 0 or digest(packet.files[source]) != rec["source_sha256"]:
                raise ValueError("Initial patch exact checked source differs: " + name)
            if packet.evidence["research/initial/" + name + ".log"]["original_sha256"] != rec["log_sha256"]:
                raise ValueError("Initial patch exact checked log differs: " + name)
        research["initial"]["editable_dependency_source"] = "editable/theta/ThetaTwoCoverage.lean"
    if "rooted" in research:
        if "formal" not in research:
            raise ValueError("Rooted checkpoint requires its frozen formal dependency checkpoint")
        rooted_replay = json.loads(packet.files["research/rooted/ROOTED-REPLAY.json"])
        if not (rooted_replay.get("success") is True and rooted_replay.get("strict") is True and
                rooted_replay.get("formal_conjectures") == PIN_FC and rooted_replay.get("mathlib") == PIN_MATHLIB):
            raise ValueError("Rooted strict replay/pins differ")
        dep_sha = packet.evidence["research/formal/REPLAY.json"]["original_sha256"]
        if (rooted_replay["dependency_replay_sha256"] != dep_sha or
                packet.evidence["research/rooted/DEPENDENCY-REPLAY.json"]["original_sha256"] != dep_sha):
            raise ValueError("Rooted consumed dependency receipt differs")
        if {c["module"] for c in rooted_replay["checks"]} != {"FullTurnRootedPatterns", "FullTurnRootedStatementAudit"}:
            raise ValueError("Rooted expected two-check replay differs")
        for rec in rooted_replay["checks"]:
            name = rec["module"]
            if (rec["exit_code"] != 0 or digest(packet.files["research/rooted/" + name + ".lean"]) != rec["source_sha256"] or
                packet.evidence["research/rooted/" + name + ".log"]["original_sha256"] != rec["log_sha256"]):
                raise ValueError("Rooted exact checked source/log differs: " + name)
    if "search" in research:
        search_replay = json.loads(packet.files["research/search/REPLAY.json"])
        if not (search_replay.get("success") is True and search_replay.get("strict_warningAsError") is True and
                search_replay.get("formal_conjectures") == PIN_FC and search_replay.get("mathlib") == PIN_MATHLIB):
            raise ValueError("BASELINE backend strict replay/pins differ")
        by_module = {Path(n).stem: n for n in research["search"]["lean_sources"]}
        checks = search_replay["checks"]
        if len(checks) != 22 or len(by_module) != 22 or {c["module"] for c in checks} != set(by_module):
            raise ValueError("BASELINE expected 22-module replay differs")
        for rec in checks:
            if (rec["exit_code"] != 0 or not rec.get("original_unchanged") or
                    rec["source_sha256"] != digest(packet.files[by_module[rec["module"]]])):
                raise ValueError("BASELINE exact checked source differs: " + rec["module"])
        if "raw-bridge" in research:
            if packet.evidence["research/raw-bridge/BACKEND-FRESH-REPLAY.json"]["original_sha256"] != packet.evidence["research/search/REPLAY.json"]["original_sha256"]:
                raise ValueError("Raw bridge did not consume the frozen BASELINE replay")
            for name in ("FullTurnRawPatchBridge", "FullTurnRawPatchStatementAudit"):
                if packet.files["research/raw-bridge/" + name + ".lean"] != packet.files[by_module[name]]:
                    raise ValueError("Raw bridge source differs from frozen BASELINE checked source")
    if "consumer" in research:
        fast_replay = json.loads(packet.files["research/consumer/REPLAY.json"])
        if not (fast_replay.get("success") is True and fast_replay.get("raw0_included") is False and
                fast_replay.get("formal_conjectures") == PIN_FC and fast_replay.get("mathlib") == PIN_MATHLIB):
            raise ValueError("FAST replay/pins/raw0 exclusion differ")
        fast_modules = {Path(n).stem: n for n in research["consumer"]["lean_sources"]}
        if len(fast_modules) != 33 or len(fast_replay["checks"]) != 33 or {c["module"] for c in fast_replay["checks"]} != set(fast_modules):
            raise ValueError("FAST expected33-module replay differs")
        for rec in fast_replay["checks"]:
            if rec["exit_code"] != 0 or rec["source_sha256"] != digest(packet.files[fast_modules[rec["module"]]]):
                raise ValueError("FAST exact checked source differs: " + rec["module"])
        if "search" in research:
            backend_manifest = json.loads(packet.files["research/search/MANIFEST.json"])
            for rec in backend_manifest["backend_module_sources"]:
                if digest(packet.files[fast_modules[rec["module"]]]) != rec["sha256"]:
                    raise ValueError("FAST changed a frozen backend body: " + rec["module"])
            for name in ("FullTurnPatternMerge", "FullTurnEnumeration"):
                if packet.files[fast_modules[name]] == packet.files[by_module[name]]:
                    raise ValueError("FAST core unexpectedly equals BASELINE snapshot: " + name)
    source_manifest = json.loads(packet.files["SOURCE-MANIFEST.json"])
    source_manifest["sources"] = packet.sources
    packet.files["SOURCE-MANIFEST.json"] = (json.dumps(source_manifest, indent=2) + "\n").encode()
    plan = rebuild_plan(packet, research)
    if args.preflight:
        print(json.dumps({"status": "preflight passed; no Lean, network, packet or ZIP write",
                          "candidate_files": 10, "parent_files": 4, "proofs_preserved": 6,
                          "fresh_bound_acceptances": 4, "other_prior_acceptances": 6,
                          "standalone_and_intermediate_bundles": 6, "explicit_type_audits": 6,
                          "editable_modules": len(EDITABLE), "historical_zip_members": 137,
                          "public_readback_present_and_matching": publication is not None,
                          "frozen_research_components": research,
                          "pending_seal_inputs": (["final actual public readback"] if publication is None else []) +
                                                 [f + " immutable checkpoint manifest/hash" for f in REQUIRED_RESEARCH if f not in research],
                          "allowlisted_input_files": len(packet.files),
                          "isolated_rebuild_families": plan["research_families"], "output": str(dest)}, indent=2))
        return
    if publication is None or not set(REQUIRED_RESEARCH) <= set(research):
        raise ValueError("Seal requires the final actual public receipt and ALL requested frozen research families, including FAST consumer")
    if (args.head, args.base) != (publication["head"], publication["base"]):
        raise ValueError("Seal requires explicit actual --head and --base matching public readback")
    packet.json("PUBLICATION.json", publication)
    packet.json("RESEARCH-CHECKPOINTS.json", research)
    packet.json("REBUILD-PLAN.json", plan)
    packet.json("PINS.json", {"lean": PIN_LEAN, "formal_conjectures_commit": PIN_FC, "mathlib_commit": PIN_MATHLIB,
                              "checker_commit": checker["upstream_commit"], "metadata_source_commit": checker["metadata_source_commit"],
                              "metadata_reused_after_429": checker["metadata_reused_after_429"],
                              "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"]})
    packet.files["verify_packet.py"] = VERIFY.encode()
    packet.files["rebuild_lean.py"] = REBUILD.encode()
    packet.copy(Path(__file__), "methods/build_packet.py")
    packet.files["README.txt"] = f'''ERDOS64 — DECEMBER7 ROUND6 PORTABLE CHECKPOINT

Actual public PR: {publication['pr_url']}
Published source: {publication['source_url']}
Head: {publication['head']}
Upstream base used for this update: {publication['base']}
Status: {publication['status']}.

COMPLETE CHECKED RESULTS, WITH THEIR EXACT SCOPE
The current ten-path batch contains four reductions and six case proofs. All
six proof sources are unchanged. The amended C12 R2 and its three retained
dependent proofs have fresh exact-source/dependency-bound accepted verdicts;
the other six files retain earlier exact-byte accepted evidence. Every current
candidate SHA256 and Git blob is bound to the actual public readback receipt.

New conditional supporting results: a clean theta2 in a finite cubic
vertex-transitive bipartite graph with no C4/C6/C8/C10 gives full ordered C12
two-path coverage and at least four C12 supports at every vertex. A triple of
C12 supports plus missing ordered coverage under the same graph conditions
gives clean theta5 or actual C32. The C32 case closes directly. R2.H3 retains
every original premise and conclusion, adding coverage OR clean theta5.
Both residual regimes remain open. The case proofs retained from the prior
batch include unique C10/C12 support, exactly two C12 supports, UniqueTwo
triple support, and the stated involutory action/Cayley families.

UNFINISHED RESEARCH — NOT A FULL THETA2 OR ERDOS64 PROOF
research/ contains only the explicitly frozen checkpoint inventories listed in
RESEARCH-CHECKPOINTS.json, including the initial embedding/normalization proof.
They document checked bridge/parser/enumerator components and finite research
evidence. The whole theta2-to-theta3/theta5/C32 implication and general
coverage/theta5/girth-ten/girth-twelve/root Erdős64 closures remain unfinished.
No finite Python search is presented as an arbitrary-graph Lean theorem.
See RESEARCH-CHECKPOINTS.json and each component's exact architecture/status.

The search family is BASELINE evidence:22 positive raw patches,14 checked
next-patch embeddings and one decoded C32. Its13,527 Python complete-leaf
records do NOT establish Lean rejecting-leaf coverage. The consumer family
is a separately frozen FAST stack with changed PatternMerge/Enumeration
definitions. Its complete generic certificate principle remains conditional
on actual checked finite certificates and next-target closures. A first raw0
ground evaluation timed out after600s; no checked raw0 transition or all22
transition closure is claimed. BASELINE and FAST are separate source snapshots.
The separate raw0-diagnostic inventory records a later neighbor-only prefix
pass in12.47s, a neighbor-plus-Oracle timeout at120s, and the whole-run600s
timeout. It preserves the exact unfinished2379-byte source as .lean.txt,
DIAGNOSTIC TEXT ONLY. These files are excluded from checked/rebuild groups;
no Oracle, complete-leaf consumer or local-transition result is inferred.

HISTORICAL CONTEXT
history/erdos64-december7-verified.zip is the unchanged 137-file earlier
checkpoint at {OLD_HEAD}, SHA256 {HISTORY_SHA}.
It includes the former nested theta reduction and its historical evidence.
It is preserved as a ZIP, not rebuilt, and is not the current ten-file delta.

PORTABILITY AND INTEGRITY
Run python3 verify_packet.py for offline inventory/hash/source/verdict/public
blob checks, including the historical ZIP. It does not run Lean or use network.
Lean, candidate and original method-script bytes are exact. Evidence copies
normalize local path prefixes and remove only the PR tracking paragraph;
EVIDENCE-MANIFEST.json preserves BOTH original evidence hashes and packet hashes.
The portable PR text is an explicitly sanitized copy, not a claim of byte
identity with the live description. Existing archives were not overwritten.

No assignment, lease/authentication state, Git repository, dependency cache or
compiled object is included. Local acceptance/public submission do not establish
upstream merge, review approval or credit. Original source attribution remains:
merged PR174580/RocketGorilla and Jonas Jakob Gebendorfer's dodecagon first-return
mechanism/finite spectrum (DOI10.5281/zenodo.21444606). See source comments,
historical evidence, LICENSE, NOTICE and the two dependency license files.
Retained site/status receipts have their own effective timestamps; a later
retrieval does not advance a server-provided asOf time.
'''.encode()
    packet.files["REBUILD.txt"] = f'''REBUILD / CHECK PROVENANCE

1. python3 verify_packet.py performs offline integrity checks only.

2. Obtain an already built Formal Conjectures checkout at {PIN_FC}, using Lean
   {PIN_LEAN} and Mathlib {PIN_MATHLIB}. Setup may require network; no dependencies
   or compiled caches are shipped. Rebuild outputs must be OUTSIDE this packet.

   python3 rebuild_lean.py --formal-conjectures /ABS/FORMAL --output /ABS/BUILD --group standalone
   python3 rebuild_lean.py --formal-conjectures /ABS/FORMAL --output /ABS/BUILD --group editable
   python3 rebuild_lean.py --formal-conjectures /ABS/FORMAL --output /ABS/BUILD --group research
   python3 rebuild_lean.py --formal-conjectures /ABS/FORMAL --output /ABS/BUILD --group research --family search
   python3 rebuild_lean.py --formal-conjectures /ABS/FORMAL --output /ABS/BUILD --group research --family consumer

   REBUILD-PLAN.json is the exact source/module-root/import-search/output plan.
   Every invocation includes -o. For example, from the pinned environment:
   lake env lean -DwarningAsError=true --root=/ABS/PACKET/standalone/theta2 -o /ABS/BUILD/standalone/theta2/ThetaTwoPublic.olean /ABS/PACKET/standalone/theta2/ThetaTwoPublic.lean
   The final ThetaTwo/triple-missing standalone/type-audit sources and frozen
   research group use warnings-as-errors. The earlier intermediate
   ThetaThreePublic and original editable modules may emit deprecation warnings;
   their original bytes and exact earlier receipt are preserved. Separate module
   roots keep original and rebuilt helper snapshots distinct. Each research
   family has exactly one private output/import root; BASELINE and FAST versions
   of identically named modules are never mixed. The driver resolves the pinned
   Lean executable through lake, then invokes it directly with controlled
   LEAN_PATH and explicit -o. Expected axioms are propext, Classical.choice and
   Quot.sound only. Use --family to rebuild just one coherent frozen component.

3. To reproduce official candidate checking, obtain an isolated checker checkout
   at {checker['upstream_commit']}. checker/tools/ holds the exact checker source
   inputs and provenance/checker-manifest.json records all input hashes. Metadata
   reused after HTTP429 came from {checker['metadata_source_commit']}; fetch these
   exact pinned files rather than silently substituting newer metadata. The
   large catalogs are omitted. Copy parents/reductions/* to reductions/, then
   candidates/ to their original relative paths. Check the four reductions
   against the merged parents, then their dependent proof files under the
   documented same-batch exception. Use tools/check.sh or tools/oma.sh check as
   documented at that checker revision; no official checker is run by this packet.

4. methods/original/ contains exact original scripts for provenance; they expect
   the original repository layout. Use rebuild_lean.py for portable compilation.
   Evidence reports are path-normalized copies with original hash accounting;
   they record completed checks, not new checks performed during packaging.
'''.encode()
    packet.json("EVIDENCE-MANIFEST.json", packet.evidence)
    for name in packet.files:
        safe_member(name)
    dest.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(prefix="erdos64-round6-seal-", dir=dest.parent) as temp:
        stage = Path(temp) / dest.name
        for name, raw in packet.files.items():
            target = stage / name
            target.parent.mkdir(parents=True, exist_ok=True)
            target.write_bytes(raw)
        manifest = {"format": 2, "pr_url": publication["pr_url"], "head": publication["head"], "base": publication["base"],
                    "created_at_utc": datetime.datetime.now(datetime.timezone.utc).isoformat(),
                    "contains_full_erdos64_solution": False,
                    "files": {n: {"bytes": len(b), "sha256": digest(b)} for n, b in sorted(packet.files.items())}}
        raw_manifest = (json.dumps(manifest, indent=2) + "\n").encode()
        (stage / "PACKET-MANIFEST.json").write_bytes(raw_manifest)
        sums = {n: digest(b) for n, b in packet.files.items()}
        sums["PACKET-MANIFEST.json"] = digest(raw_manifest)
        (stage / "SHA256SUMS.txt").write_text("".join(sums[n] + "  " + n + "\n" for n in sorted(sums)))
        subprocess.run([sys.executable, "-B", str(stage / "verify_packet.py")], check=True)
        zipped = Path(temp) / archive.name
        with zipfile.ZipFile(zipped, "x", compression=zipfile.ZIP_DEFLATED, compresslevel=9) as z:
            for name in sorted(set(packet.files) | {"PACKET-MANIFEST.json", "SHA256SUMS.txt"}):
                z.write(stage / name, str(PurePosixPath(dest.name) / name))
        with zipfile.ZipFile(zipped) as z:
            if z.testzip() is not None:
                raise ValueError("Round6 ZIP CRC failure")
        zipped_hash = digest(zipped.read_bytes())
        if any(p.exists() for p in (dest, archive, sidecar)):
            raise ValueError("Output appeared while preparing packet; refusing overwrite")
        # These promotions fail if an output appears concurrently; never replace
        # an existing packet directory, archive or checksum sidecar.
        shutil.copytree(stage, dest)
        os.link(zipped, archive)
        with sidecar.open("x") as handle:
            handle.write(zipped_hash + "  " + archive.name + "\n")
    print(json.dumps({"packet": str(dest), "zip": str(archive), "zip_sha256": zipped_hash,
                      "files": len(packet.files) + 2, "candidates": 10, "parents": 4,
                      "head": publication["head"], "base": publication["base"]}, indent=2))


if __name__ == "__main__":
    main()
