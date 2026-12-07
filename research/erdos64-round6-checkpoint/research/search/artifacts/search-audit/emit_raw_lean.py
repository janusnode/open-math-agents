"""Emit positive raw-patch and all intermediate next-map ground Lean checks."""
from pathlib import Path
import json

HERE = Path(__file__).resolve().parent
ALPHABET = "0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz-_"


def encode(vs):
    return "".join(ALPHABET[v] for v in vs)


def quote(s):
    return json.dumps(s)


def main():
    data = json.loads((HERE / "raw-certificates/PATCH-CATALOG.json").read_text())
    patches = data["patches"]
    lines = ["import FullTurnPatchData", "", "/-! Positive finite inputs for every raw theta2 extension state. -/", "", "namespace FullTurnCertificate", "open SimpleGraph", ""]
    for p in patches:
        i = p["id"]
        edge_word = encode(v for e in p["edges"] for v in e)
        faces = "[" + ",".join(quote(encode(c)) for c in p["faces"]) + "]"
        turn = "(" + ",".join(map(str, p["turn"])) + ")"
        lines.extend([f"def rawPatch{i} : RawPatchData :=", f"  mkRawPatch {p['vertex_count']} {quote(edge_word)} {faces} {turn}", f"    {quote(p['next_hop'])}", f"    {quote(p['neighbor_table'])}", "", "set_option maxRecDepth 100000 in", "set_option maxHeartbeats 10000000 in", f"theorem rawPatch{i}_positive : PatchPositive rawPatch{i} := by decide", ""])
    names = ",".join("rawPatch" + str(p["id"]) for p in patches)
    lines.extend([f"def rawPatches : List RawPatchData := [{names}]", "", "def rawTargets : List NextTarget := rawPatches.map (fun p => p.target)", "", "theorem rawPatches_positive : ∀ p∈rawPatches, PatchPositive p := by", "  intro p hp", "  simp only [rawPatches,List.mem_cons,List.not_mem_nil,or_false] at hp", "  rcases hp with " + " | ".join("rfl" for _ in patches)])
    lines.extend("  · exact rawPatch" + str(p["id"]) + "_positive" for p in patches)
    lines.extend(["", "#print axioms rawPatches_positive", "end FullTurnCertificate", ""])
    catalog_text = "\n".join(lines)
    (HERE / "FullTurnRawCatalog.lean").write_text(catalog_text)

    lines = ["import FullTurnRawCatalog", "", "/-! Every intermediate N leaf is checked against its actual source extension", "and canonical dense next patch. This does not assume enumeration completeness. -/", "", "namespace FullTurnCertificate", "open SimpleGraph", "", "structure RawNextCase where", "  source : RawPatchData", "  key : String", "  targetIndex : ℕ", "  code : String", "", "def RawNextChecked (c : RawNextCase) : Prop :=", "  checkNext rawTargets (patchExtensionEdges c.source c.key.toList) c.code.toList =", "    some (c.targetIndex,[])", "", "instance (c : RawNextCase) : Decidable (RawNextChecked c) := by", "  unfold RawNextChecked", "  infer_instance", "", "def rawNextCases : List RawNextCase := ["]
    next_rows = []
    for p in patches:
        state = json.loads((HERE / f"raw-certificates/STATE-{p['id']:02}.json").read_text())
        for key, leaf in state["leaves"].items():
            if leaf["kind"] != "next_patch":
                continue
            target = leaf["target"]
            next_rows.append((p["id"], key, target, leaf["code"]))
            lines.append(f"  ⟨rawPatch{p['id']},{quote(key)},{target},{quote(leaf['code'])}⟩,")
    assert len(next_rows) == 14
    lines[-1] = lines[-1][:-1] + "]"
    lines.extend(["", "set_option maxRecDepth 100000 in", "set_option maxHeartbeats 10000000 in", "theorem rawNextCases_checked : ∀ c∈rawNextCases, RawNextChecked c := by decide", "", "theorem rawNext_copy {V : Type*} {G : SimpleGraph V}", "    (c : RawNextCase) (hc : c∈rawNextCases)", "    (F : ℕ → V) (hF : Set.InjOn F (Vertices (patchExtensionEdges c.source c.key.toList)))", "    (hadj : ∀ u v, (u,v)∈patchExtensionEdges c.source c.key.toList → G.Adj (F u) (F v))", "    {target : NextTarget} (ht : rawTargets[c.targetIndex]?=some target) :", "    Nonempty ((natEdgeGraph target.vertexCount target.edges).Copy G) :=", "  target_copy_of_checked_next F hF hadj ht (rawNextCases_checked c hc)", "", "#print axioms rawNextCases_checked", "#print axioms rawNext_copy", "end FullTurnCertificate", ""])
    next_text = "\n".join(lines)
    (HERE / "FullTurnRawNextChecks.lean").write_text(next_text)
    (HERE / "RAW-LEAN-EMISSION.json").write_text(json.dumps({"status": "Ground Lean checks emitted; compile logs determine checked status", "catalog_source_bytes": len(catalog_text.encode()), "next_checks_source_bytes": len(next_text.encode()), "next_cases": [{"source": s,"contact": k,"target": t,"code": c} for s,k,t,c in next_rows]}, indent=2) + "\n")
    print(json.dumps({"patches": len(patches), "next_cases": len(next_rows), "catalog_source_bytes": len(catalog_text.encode()), "next_checks_source_bytes": len(next_text.encode())}))


if __name__ == "__main__":
    main()
