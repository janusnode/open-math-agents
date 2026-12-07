"""Read-only candidate audit; write reports only beside this script.

This does not invoke the candidate builder, a checker, a lease operation, or a
network operation. Git object reads explicitly disable lazy fetching.
"""
from __future__ import annotations

import ast
import difflib
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess


HERE = Path(__file__).resolve().parent
R6 = HERE.parent
REPO = R6.parent.parent
R5 = R6.parent / "erdos64-round5" / "submission"
ID = "Erdos64.erdos_64.R4.H2.R1.H1.R1.H2.R1.H2.R2"
NAME = "reductions/" + ID + ".lean"
CANDIDATE = R6 / "submission" / NAME
EXPECTED_SHA = "052cac7227a238f85ea1cfe072a5db39eee31c05c5f428b6e2ae0b8f8e31241e"
EXPECTED_BYTES = 152013
PARENT = "OMA.R_Erdos64_erdos_64_R4_H2_R1_H1_R1_H2_R1.H2"
NS = "OMA.R_Erdos64_erdos_64_R4_H2_R1_H1_R1_H2_R1_H2_R2"


def sha(raw: bytes) -> str:
    return hashlib.sha256(raw).hexdigest()


def strip_comments(raw: str) -> str:
    """Independent nested-comment scan, retaining newlines for source locations."""
    out = []
    depth = 0
    i = 0
    while i < len(raw):
        if depth:
            if raw.startswith("/-", i):
                depth += 1
                i += 2
            elif raw.startswith("-/", i):
                depth -= 1
                i += 2
            else:
                if raw[i] == "\n":
                    out.append("\n")
                i += 1
        elif raw.startswith("/-", i):
            depth = 1
            i += 2
        elif raw.startswith("--", i):
            end = raw.find("\n", i)
            i = len(raw) if end < 0 else end
        else:
            out.append(raw[i])
            i += 1
    assert depth == 0, "unterminated block comment"
    return "".join(out)


def declaration(raw: str, number: int) -> str:
    """All four H declarations contain no blank lines internally."""
    marker = f"def H{number} : Prop :=\n"
    assert raw.count(marker) == 1
    start = raw.index(marker)
    return raw[start:raw.index("\n\n", start)]


added = """    ((∀ u v w, G.Adj u v → G.Adj v w → u≠w →
        ∃ C : (cycleGraph 12).Copy G, C 0=u ∧ C 1=v ∧ C 2=w) ∨
      ∃ A B : (cycleGraph 12).Copy G,
        (∀ i : Fin 12, A i ∈ Set.range B ↔ i.val≤5) ∧
        (∀ i : Fin 12, i.val≤5 → A i=B i)) →
"""
old_branch = """      · exact hthree V G hconn hbridge hdeg htrans hbip hodd h4 h6 h8 h10 h12 h16 hcover
          hcollar hoverlap heven hsize hpow hprime hinvol htriple hpath"""
new_branch = """      · have hfinish := hthree V G hconn hbridge hdeg htrans hbip hodd h4 h6 h8 h10 h12 h16 hcover
          hcollar hoverlap heven hsize hpow hprime hinvol htriple hpath
        by_cases hall : ∀ u v w, G.Adj u v → G.Adj v w → u≠w →
            ∃ C : (cycleGraph 12).Copy G, C 0=u ∧ C 1=v ∧ C 2=w
        · exact hfinish (Or.inl hall)
        · rcases ThetaTripleMissingInline.triple_missing_data G hdeg htrans hbip h4 h6 h8 h10
              htriple hall with hfive | hc32
          · exact hfinish (Or.inr hfive)
          · exact ⟨5,by decide,by simpa using hc32⟩"""

candidate_bytes = CANDIDATE.read_bytes()
old_bytes = (R5 / NAME).read_bytes()
candidate = candidate_bytes.decode("utf-8")
old = old_bytes.decode("utf-8")
assert sha(candidate_bytes) == EXPECTED_SHA
assert len(candidate_bytes) == EXPECTED_BYTES
assert (R6 / "client-snapshot" / NAME).read_bytes() == candidate_bytes
code = strip_comments(candidate)
old_defs = {n: declaration(old, n) for n in range(1, 5)}
new_defs = {n: declaration(candidate, n) for n in range(1, 5)}
assert all(old_defs[n] == new_defs[n] for n in (1, 2, 4))
assert new_defs[3].count(added) == 1
assert new_defs[3].replace(added, "", 1) == old_defs[3]
conclusion = "    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2 ^ k) ⊑ G"
assert old_defs[3].endswith(conclusion)
assert new_defs[3].endswith(conclusion)
prefix = old_defs[3][:-len(conclusion)]
assert new_defs[3] == prefix + added + conclusion

embedded = []
source_specs = [
    ("theta2/ThetaTwoInline.lean", "ThetaTwoInline", "theta_two_rich_data",
     "fff5e79a574658f5fa51fd924fe186aac032d5f5ecefdd2d7ed614ea84ccfb69"),
    ("theta3/ThetaTripleMissingInline.lean", "ThetaTripleMissingInline", "triple_missing_data",
     "73aaaea57d12383167c73339c812219207a1016356e7b189f9cc291db6f5eb40"),
]
blocks = []
for name, namespace, lemma, expected in source_specs:
    raw_bytes = (R6 / name).read_bytes()
    assert sha(raw_bytes) == expected
    raw = raw_bytes.decode("utf-8")
    # Independently authorize the exact two removed command lines per input.
    removed = [line for line in raw.splitlines()
               if line.startswith("import ") or line.lstrip().startswith("#")]
    assert removed == ["import Mathlib", "#print axioms " + lemma]
    stripped = "\n".join(line for line in raw.splitlines()
                         if line not in removed)
    # The checked body, comments, namespace and options are otherwise literal.
    assert candidate.count(stripped) == 1
    core = stripped.strip("\n")
    start = candidate.index("namespace " + namespace + "\n")
    end_marker = "end " + namespace
    end = candidate.index(end_marker, start) + len(end_marker)
    assert candidate[start:end] == core
    statement = core[core.index("lemma " + lemma):core.index(" := by")]
    blocks.append(stripped)
    embedded.append({
        "source": name,
        "source_sha256": expected,
        "source_bytes": len(raw_bytes),
        "removed_lines": removed,
        "embedded_core_sha256": sha(core.encode()),
        "embedded_core_bytes": len(core.encode()),
        "statement_sha256": sha(statement.encode()),
        "byte_exact_after_authorized_line_removal": True,
        "candidate_lines": [candidate[:start].count("\n") + 1,
                            candidate[:end].count("\n") + 1],
    })
helper_start = candidate.index("namespace ThetaTwoInline\n")
oma_start = candidate.index("namespace " + NS + "\n")
assert candidate[helper_start:oma_start].strip("\n") == (
    blocks[0] + "\n\n" + blocks[1]).strip("\n")

old_namespace = old[old.index("namespace " + NS + "\n"):]
new_namespace = candidate[oma_start:]
assert new_namespace.count(new_branch) == 1
restored = new_namespace.replace(added, "", 1).replace(new_branch, old_branch, 1)
assert strip_comments(restored) == strip_comments(old_namespace)
assert candidate.count("ThetaTripleMissingInline.triple_missing_data G") == 1
assert candidate.count("theorem main : H1 → H2 → H3 → H4 → " + PARENT + " := by") == 1

scanner = R6 / "client-snapshot/tools/lint.py"
tree = ast.parse(scanner.read_text())
banned_node = next(n.value for n in tree.body if isinstance(n, ast.Assign)
                   and any(isinstance(t, ast.Name) and t.id == "BANNED" for t in n.targets))
banned = ast.literal_eval(banned_node)
hits = [{"pattern": p, "match": m.group(0)} for p in banned
        if (m := re.search(p, code))]
assert not hits
assert '"' not in code and "\0" not in code and "#" not in code
definitions = re.findall(
    r"(?m)^\s*(?:noncomputable\s+)?(def|abbrev|structure|inductive|class|instance)\s+(\S+)", code)
assert definitions == [("def", "H1"), ("def", "H2"), ("def", "H3"), ("def", "H4")]
imports = re.findall(r"(?m)^import .*$", code)
assert imports == [
    "import OMAReductions.R_Erdos64_erdos_64_R4_H2_R1_H1_R1_H2_R1", "import Mathlib"]
options = []
for match in re.finditer(r"\bset_option\b\s+(\S+)\s+(\S+)(\s+in\b)?", code):
    name, value, scoped = match.groups()
    assert name in {"maxHeartbeats", "maxRecDepth", "synthInstance.maxHeartbeats", "synthInstance.maxSize"}
    assert value.isdigit() and scoped
    options.append({"name": name, "value": value, "scoped": True})
attributes = re.findall(r"@\[([^\]]*)\]", code)
assert not attributes

# Bind prior helper replay receipts to these exact sources and their logs.
replays = []
for rel, module, expected, keys in [
    ("theta2/THETA-TWO-INLINE-REPLAY.json", "ThetaTwoInline", source_specs[0][3],
     ("exit_code", "sha256")),
    ("theta3/TRIPLE-REPLAY.json", "ThetaTripleMissingInline", source_specs[1][3],
     ("exitCode", "sha256")),
]:
    receipt = json.loads((R6 / rel).read_text())
    assert receipt["strict"] and receipt["success"]
    main = next(c for c in receipt["checks"] if c["module"] == module)
    audit = next(c for c in receipt["checks"] if c["module"] == module + "StatementAudit")
    assert main[keys[0]] == 0 and main[keys[1]] == expected and audit[keys[0]] == 0
    audit_path = R6 / ("theta2" if module == "ThetaTwoInline" else "theta3") / (module + "StatementAudit.lean")
    assert sha(audit_path.read_bytes()) == audit[keys[1]]
    audit_text = audit_path.read_text()
    audit_type = audit_text[audit_text.index("example ") + len("example "):audit_text.index(" :=")]
    source_rel = "theta2/ThetaTwoInline.lean" if module == "ThetaTwoInline" else "theta3/ThetaTripleMissingInline.lean"
    source_text = (R6 / source_rel).read_text()
    lemma_name = "theta_two_rich_data" if module == "ThetaTwoInline" else "triple_missing_data"
    lemma_marker = "lemma " + lemma_name + " "
    source_type = source_text[source_text.index(lemma_marker) + len(lemma_marker):source_text.index(" := by")]
    if module == "ThetaTwoInline":
        for before, after in {"degree": "hdeg", "transitive": "hvt", "bipartite": "hbip",
                              "four": "h4", "six": "h6", "eight": "h8", "ten": "h10",
                              "theta": "htheta"}.items():
            audit_type = re.sub(r"(?<![\w.])" + before + r"\b", after, audit_type)
    assert re.sub(r"\s+", "", audit_type) == re.sub(r"\s+", "", source_type)
    log = Path(main["log"]).read_text()
    axiom_lists = re.findall(r"depends on axioms:\s*\[([^\]]*)\]", log)
    assert axiom_lists
    axioms = sorted({x.strip() for row in axiom_lists for x in row.split(",")})
    assert set(axioms) == {"propext", "Classical.choice", "Quot.sound"}
    replays.append({"receipt": rel, "receipt_sha256": sha((R6 / rel).read_bytes()),
                    "source_sha256": expected, "strict": True,
                    "statement_audit_source_hash_verified": True,
                    "statement_audit_expanded_type_exact_up_to_binder_names_and_whitespace": True,
                    "axioms": axioms})

# Verify a proposed local ten-file plan against the *frozen* public head.
# This is not a fresh remote check and does not perform publication.
state = json.loads((R5 / "publication-state.json").read_text())
old_manifest = json.loads((R5 / "candidate-manifest.json").read_text())
assert state["head"] == "4e235468f63ae96b2351d39b24b6a5c3e5417c5c"
assert state["source_sha256"] == old_manifest
git_env = dict(os.environ, GIT_NO_LAZY_FETCH="1", GIT_TERMINAL_PROMPT="0")
head_object = subprocess.run(["git", "cat-file", "-t", state["head"]],
                             cwd=REPO, env=git_env, capture_output=True, check=False)
objects_available = head_object.returncode == 0
frozen = []
for name, expected in old_manifest.items():
    raw = (R5 / name).read_bytes()
    assert sha(raw) == expected
    if objects_available:
        obj = subprocess.run(["git", "cat-file", "blob", state["head"] + ":" + name],
                             cwd=REPO, env=git_env, capture_output=True, check=False)
        assert obj.returncode == 0, "local frozen git object unavailable: " + name
        assert obj.stdout == raw
    blob = hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()
    assert blob == state["git_blobs"][name]
    frozen.append({"name": name, "sha256": expected, "git_blob": blob})
removed_name = "reductions/" + ID + ".H3.R1.lean"
proposed_manifest = dict(old_manifest)
del proposed_manifest[removed_name]
proposed_manifest[NAME] = EXPECTED_SHA
assert len(proposed_manifest) == 10
proof_names = sorted(n for n in proposed_manifest if n.startswith("proofs/"))
assert len(proof_names) == 6
assert all(proposed_manifest[n] == old_manifest[n] for n in proof_names)
submitted_proofs = []
for path in sorted((R6 / "submission/proofs").glob("*.lean")):
    name = "proofs/" + path.name
    assert path.read_bytes() == (R5 / name).read_bytes()
    submitted_proofs.append({"name": name, "sha256": sha(path.read_bytes()), "byte_identical": True})
assert len(submitted_proofs) == 3
plan_reductions = []
for name in proposed_manifest:
    if not name.startswith("reductions/"):
        continue
    src = candidate if name == NAME else (R5 / name).read_text()
    actual_imports = re.findall(r"(?m)^import (.*)$", strip_comments(src))
    assert actual_imports[0] == "OMAReductions.R_Erdos64_erdos_64_R4_H2_R1_H1_R1_H2_R1"
    assert all(x == "Mathlib" or x.startswith("Mathlib.") for x in actual_imports[1:])
    plan_reductions.append({"name": name, "imports": actual_imports})
manifest = json.loads((R6 / "submission/check-source-manifest.json").read_text())
assert all(sha((R6 / "submission" / name).read_bytes()) == expected
           for name, expected in manifest.items())

without_helpers = candidate[:helper_start] + candidate[oma_start:]
diff = "".join(difflib.unified_diff(old.splitlines(True), without_helpers.splitlines(True),
                                     fromfile="round5-original", tofile="round6-without-exact-helpers"))
(HERE / "GLOBAL-PRESERVED-SOURCE-REVIEW.diff").write_text(diff)
result = {
    "status": "pass: exact-source and statement review; fresh official full check remains root-owned",
    "candidate": NAME,
    "sha256": EXPECTED_SHA,
    "bytes": len(candidate_bytes),
    "baseline_sha256": sha(old_bytes),
    "checks": {
        "H1_H2_H4_byte_identical": True,
        "H3_entire_original_prefix_byte_identical": True,
        "H3_original_prefix_sha256": sha(prefix.encode()),
        "H3_triple_and_failureUniqueTwo_preserved": True,
        "H3_same_dyadic_conclusion_byte_identical": True,
        "H3_only_addition": added,
        "H3_body_characters": len(new_defs[3].split(":=", 1)[1].strip()),
        "remaining_namespace_code_exact_after_reversing_only_H3_addition_and_main_branch": True,
        "main_same_graph_and_all_original_arguments": True,
        "main_coverage_branch_supplies_Or_inl": True,
        "main_missing_branch_uses_only_generic_triple_missing_data_hypotheses": True,
        "main_theta5_branch_supplies_Or_inr": True,
        "main_C32_branch_closes_with_k_5": True,
        "only_definitions": [name for _, name in definitions],
        "imports": imports,
        "forbidden_hits": hits,
        "lexical_scanner": "client-snapshot/tools/lint.py",
        "lexical_scanner_sha256": sha(scanner.read_bytes()),
        "options": options,
        "attributes": attributes,
        "no_hash_commands_strings_NUL": True,
        "snapshot_byte_identical": True,
        "all_four_checker_manifest_sources_match": True,
    },
    "embedded_sources": embedded,
    "prior_helper_replay_receipts_verified": replays,
    "unchanged_submitted_proofs": submitted_proofs,
    "proposed_local_publication_plan": {
        "frozen_head": state["head"],
        "remote_head_reverified": False,
        "frozen_source_SHA256_and_recorded_git_blob_ids_recomputed": len(frozen),
        "local_frozen_head_git_objects_available_without_lazy_fetch": objects_available,
        "old_files": len(old_manifest),
        "proposed_files": len(proposed_manifest),
        "proposed_reductions": len(plan_reductions),
        "proofs_preserved_byte_for_byte": len(proof_names),
        "removed_nested_candidate": removed_name,
        "changed_existing_paths": [NAME],
        "all_other_old_blob_hashes_match": True,
        "all_reductions_import_only_merged_shared_parent_and_Mathlib": True,
        "source_sha256": proposed_manifest,
    },
    "mathematical_reading": [
        "Coverage quantifies over every ordered nonbacktracking two-edge path in G and demands a C12 copy with exactly those vertices at indices 0,1,2.",
        "The theta5 alternative is two injective C12 copies whose vertex intersection is exactly A[0..5], with the copies aligned there: a shared five-edge path and complementary seven-edge paths. It asserts no inducedness.",
        "H3 keeps connectedness, bridgelessness, cubicity, transitivity, bipartiteness, all original cycle exclusions, coverage/collar/overlap/cardinality/automorphism premises, the original triple, and failure of UniqueTwo.",
        "The generic helper assumes no theta3, no no-C16 premise, and no UniqueTwo premise; its conclusion is theta5 or actual C32.",
        "The theta2 lemma is conditional auxiliary coverage/four-support data and is not used as a closure of the theta2 case.",
    ],
    "limits": [
        "This audit performs no network, Git lazy fetch, lease, publication, or candidate edit.",
        "The full candidate official fresh kernel check is root-owned; this report does not substitute an old verdict for it.",
        "The proposed ten-file delta is verified against frozen source files and their recorded public SHA256/blob IDs, not a newly observed remote head. The frozen-head Git objects are absent locally, and no lazy fetch was permitted.",
        "No full theta2, theta5, coverage-regime, or Erdos64 solution is claimed; the Python redundancy search is not part of these exact embedded sources.",
    ],
}
(HERE / "GLOBAL-PRESERVED-SOURCE-REVIEW.json").write_text(json.dumps(result, indent=2, ensure_ascii=False) + "\n")
report = f"""# Independent exact-source review

Pass for `{NAME}`, SHA-256 `{EXPECTED_SHA}` ({EXPECTED_BYTES:,} bytes).
The review leaves the fresh official full candidate check to root.

## H3 preservation

H1, H2 and H4 are byte-identical to round5. H3's complete original premise prefix,
including the triple and failure of UniqueTwo, and its dyadic conclusion are
byte-identical. The only new premise is full ordered nonbacktracking two-path
C12 coverage **or** two C12 copies meeting exactly on their aligned indices 0–5.
The latter is a five-edge shared path with two seven-edge complementary paths;
it does not assert an induced union. H3 has 1,774 body characters.

## Main branch

`hthree` receives the same graph and every original argument through `hpath`.
Full coverage supplies `Or.inl`. Otherwise `triple_missing_data` takes only
cubicity, transitivity, bipartiteness, no C4/C6/C8/C10, the original triple and
missing coverage. Its theta5 result supplies `Or.inr`; its C32 result closes the
dyadic conclusion with k = 5. Removing just this branch replacement and H3's
new premise restores all original namespace code, ignoring comments.

## Embedded source fidelity

Both helper blocks equal the exact frozen standalone sources after removal of
only `import Mathlib` and their single `#print axioms` audit command. Their
strict replay receipts, source hashes, independent statement-audit hashes and
logs agree; the logs list only propext, Classical.choice and Quot.sound.
The theta2 helper gives conditional coverage and four-support data. It is not a
proof closing every theta2 case and is not used in the new main branch.

## Definitions and trust

Only H1–H4 are definitions; there are no extra instances or attributes.
The frozen current scanner's forbidden patterns have no hits. All five options
are permitted numeric, scoped resource limits. The only imports are the merged
shared parent and Mathlib; there are no hash commands, strings or NUL bytes.

## Unchanged proofs and proposed delta

All eleven frozen source files have matching SHA-256 hashes and independently
recomputed Git blob IDs from the recorded public-head receipt
`{state['head']}`. That head's Git objects are absent locally; lazy fetch was
disabled and no fetch was attempted. The proposed ten-file plan changes
only R2, removes the nested H3.R1 reduction, and keeps all six proof blobs and
all three other reduction blobs. All four proposed reductions import only the
merged shared parent and Mathlib. The three proof files staged beside this R2
also remain byte-identical. No remote state or publication is asserted.

## Limits

Coverage and theta5 remain open residual regimes. This does not prove the full
theta2 case, theta5 case, coverage regime or Erdős 64. The finite theta2
redundancy experiment is Python only and is not part of the exact candidate.
The audit made no network calls, candidate edits, lease operations or publication.
"""
(HERE / "GLOBAL-PRESERVED-SOURCE-REVIEW.md").write_text(report)
print(json.dumps({"status": "pass", "sha256": EXPECTED_SHA, "bytes": EXPECTED_BYTES,
                  "H3_body_characters": result["checks"]["H3_body_characters"],
                  "helper_blocks_exact": len(embedded), "frozen_sources_and_recorded_blob_ids_verified": len(frozen),
                  "proposed_files": len(proposed_manifest), "unchanged_proofs": len(proof_names),
                  "reports": ["GLOBAL-PRESERVED-SOURCE-REVIEW.json", "GLOBAL-PRESERVED-SOURCE-REVIEW.md"]},
                 indent=2))
