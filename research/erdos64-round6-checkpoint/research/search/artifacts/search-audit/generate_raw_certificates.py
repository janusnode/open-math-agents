"""Raw no-isomorphism-quotient finite patches and per-contact leaf witnesses.

Old labels are dense 0..n-1. New source labels are n+i for fresh C12 slot i,
matching FullTurnNatAdapter. A next patch canonically makes those fresh slots
dense, so its label-map certificate is not an isomorphism deduplication.
Graph isomorphism is used only to SELECT a concrete old turn from previously
audited representatives; every raw state is retained and its turn is checked.
"""
from collections import Counter, deque
from pathlib import Path
import hashlib
import json
import sys
import time

sys.dont_write_bytecode = True
from audit import HERE, SOURCE, load, union_edges, adjacency, cycles, check_patch, graph_iso
from witness_sizing import classify, ALPHABET, INDEX
from align_stream import align_theta
sys.path.insert(0, str(SOURCE))
from extend_turn import completions


def encode(vs):
    vs = list(vs)
    assert all(0 <= v < 64 for v in vs)
    return "".join(ALPHABET[v] for v in vs)


def hint_tables(n, edges):
    a = adjacency({tuple(e) for e in edges})
    assert set(a) == set(range(n)) and n < 63
    rows = []
    for root in range(n):
        first, queue = {root: root}, deque([root])
        while queue:
            u = queue.popleft()
            for v in sorted(a[u]):
                if v not in first:
                    first[v] = v if u == root else first[u]
                    queue.append(v)
        assert len(first) == n
        rows.append([first[v] for v in range(n)])
    for u in range(n):
        for v in range(n):
            path = [u]
            while path[-1] != v:
                following = rows[path[-1]][v]
                assert following in a[path[-1]] and following not in path
                path.append(following)
            assert len(path) <= n
    neighbors = []
    for u in range(n):
        ns = sorted(a[u])
        assert len(ns) <= 3
        neighbors.extend(ns + [63] * (3-len(ns)))
    return {"next_hop": encode(v for row in rows for v in row), "neighbor_table": encode(neighbors)}


def translate_rejection(code, mapping):
    tag = code[0]
    if tag == "D":
        return tag + encode(mapping[INDEX[ch]] for ch in code[1:])
    if tag in "SOC":
        return code[:2] + encode(mapping[INDEX[ch]] for ch in code[2:])
    assert tag == "T"
    length = INDEX[code[1]]
    a = [mapping[INDEX[ch]] for ch in code[2:14]]
    b = [mapping[INDEX[ch]] for ch in code[14:26]]
    a, b = align_theta(a, b, length)
    return code[:2] + encode(a + b)


def validate_code(es, code, patches):
    tag = code[0]
    values = [INDEX[ch] for ch in code[1:]]
    active = {v for e in es for v in e}

    def cycle_valid(c):
        assert 3 <= len(c) == len(set(c))
        assert union_edges([c]) <= es

    if tag == "D":
        assert len(values) == 5 and len(set(values[1:])) == 4
        assert all(tuple(sorted((values[0], v))) in es for v in values[1:])
    elif tag in "SOC":
        length, c = values[0], values[1:]
        assert len(c) == length
        cycle_valid(c)
        if tag == "S":
            assert length < 12
        elif tag == "O":
            assert length % 2 == 1
        else:
            assert length in (16, 32)
    elif tag == "T":
        assert len(values) == 25
        length, a, b = values[0], values[1:13], values[13:25]
        assert length in (3, 5)
        cycle_valid(a)
        cycle_valid(b)
        assert all((v in b) == (i <= length) for i, v in enumerate(a))
        assert a[:length+1] == b[:length+1]
    else:
        assert tag == "N"
        target, codes = patches[values[0]], values[1:]
        assert len(codes) == target["vertex_count"] == len(set(codes))
        assert set(codes) <= active
        assert all(tuple(sorted((codes[u], codes[v]))) in es for u, v in target["edges"])


def main():
    started = time.monotonic()
    out = HERE / "raw-certificates"
    out.mkdir(exist_ok=True)
    simultaneous = load("SIMULTANEOUS-MIDDLE.json")
    fifth = load("FIFTH-TURN-3_5-0.json")
    iterated = load("ITERATED-TURNS.json")
    seeds = [r for r in simultaneous["survivors"] if not r["contains_C32"] and not set(r["all_C12_pair_shared_edges"]) & {3, 5}]
    final_lookup = {}
    for i in range(2):
        data = json.loads((HERE / f"FINAL-INCREMENTAL-{i}.json").read_text())
        final_lookup[i] = {tuple(INDEX[ch] for ch in d): [INDEX[ch] for ch in c] for d, c in data["records"]}
    patches, states = [], []

    def add_patch(cs, turn, depth, origin, representative=None, representative_map=None):
        ee = union_edges(cs)
        vertices = set(v for e in ee for v in e)
        n = len(vertices)
        assert vertices == set(range(n))
        checked = check_patch(cs, turn=turn)
        assert checked["vertices"] == n
        patch = {"id": len(patches), "depth": depth, "vertex_count": n,
                 "edges": [list(e) for e in sorted(ee)], "faces": [list(c) for c in cs],
                 "turn": list(turn), "origin": origin,
                 "representative": representative,
                 "representative_map": representative_map}
        patch.update(hint_tables(n, patch["edges"]))
        patches.append(patch)
        return patch

    for source in fifth["rows"]:
        i = source["source_index"]
        cs = [c for c in seeds[i]["all_cycles"] if len(c) == 12]
        add_patch(cs, source["required_turn"], 0, {"seed_index": i, "parameters": source["source_parameters"]})

    def select_turn(cs, depth):
        assert 1 <= depth <= 3
        matches = []
        for rep in iterated["layers"][depth - 1]["states"]:
            phi = graph_iso(cs, rep["C12_cycles"])
            if phi is not None:
                inverse = {v: u for u, v in phi}
                turn = [inverse[v] for v in rep["turns"][0]]
                matches.append((turn, rep["state"], phi))
        assert len(matches) == 1
        return matches[0]

    index = 0
    while index < len(patches):
        patch = patches[index]
        n, cs, turn, depth = patch["vertex_count"], patch["faces"], patch["turn"], patch["depth"]
        old_edges = union_edges(cs)
        by_contact, counts, stream = {}, Counter(), []
        canonical_final_lookup = None
        if depth == 3:
            phi = dict(patch["representative_map"])
            inverse = {v: u for u, v in phi.items()}
            rep = patch["representative"]
            canonical_final_lookup = {}
            for d, witness in final_lookup[rep].items():
                raw_d = tuple(inverse[v] if v < n else v for v in d)
                canonical_final_lookup[raw_d] = [inverse[v] if v < n else v for v in witness]
        patch_start = time.monotonic()
        for leaf_index, dense_cycle in enumerate(completions(cs, turn, (1, 2, 6))):
            contact = [v if v < n else None for v in dense_cycle]
            key = "".join("." if v is None else ALPHABET[v] for v in contact)
            assert key not in by_contact
            slot_cycle = [v if v < n else n+i for i, v in enumerate(dense_cycle)]
            mapping = dict(zip(dense_cycle, slot_cycle))
            mapping.update({i: i for i in range(n)})
            source_edges = old_edges | union_edges([slot_cycle])
            reason, dense_code = classify(cs, dense_cycle, canonical_final_lookup)
            record = {"leaf_index": leaf_index, "kind": reason}
            if reason == "next_patch":
                ac = cycles(union_edges(cs + [dense_cycle]))
                next_cs = [list(c) for c in ac if len(c) == 12]
                next_turn, rep, phi = select_turn(next_cs, depth+1)
                target = add_patch(next_cs, next_turn, depth+1,
                    {"parent": patch["id"], "contact": key}, rep, phi)
                target_map = [mapping[i] for i in range(target["vertex_count"])]
                assert len(target_map) == len(set(target_map))
                active = set(v for e in source_edges for v in e)
                assert set(target_map) <= active
                assert all(tuple(sorted((target_map[u], target_map[v]))) in source_edges for u, v in target["edges"])
                code = "N" + ALPHABET[target["id"]] + encode(target_map)
                record.update({"target": target["id"], "label_map": target_map})
            else:
                code = translate_rejection(dense_code, mapping)
            validate_code(source_edges, code, patches)
            record["code"] = code
            by_contact[key] = record
            counts[reason] += 1
            stream.append(code)
        state_data = {"patch_id": patch["id"], "depth": depth,
                      "leaf_key": "12 characters in new-cycle order: alphabet old label, dot for fresh slot",
                      "encoding": "N + target digit + one label per target vertex; rejection format from FullTurnWitnessParser",
                      "leaves": by_contact}
        name = f"STATE-{patch['id']:02}.json"
        (out / name).write_text(json.dumps(state_data, separators=(",", ":")) + "\n")
        (out / f"CURRENT-MRV-STREAM-{patch['id']:02}.txt").write_text("".join(stream))
        row = {"patch_id": patch["id"], "depth": depth, "leaves": len(by_contact),
               "counts": dict(counts), "stream_ascii_bytes": sum(map(len, stream)),
               "seconds": time.monotonic()-patch_start}
        states.append(row)
        print(json.dumps(row), flush=True)
        index += 1
    depth_counts = dict(Counter(p["depth"] for p in patches))
    assert depth_counts == {0: 8, 1: 6, 2: 5, 3: 3}, depth_counts
    assert sum(s["leaves"] for s in states) == 13527
    catalog = {"status": "Positive raw patches and per-contact COMPLETE-leaf witnesses; partial enumeration completeness not certified here",
               "alphabet": ALPHABET, "new_vertex_scheme": "old labels0..n-1; fresh new-cycle slot i has source label n+i; next targets relabel fresh slots densely",
               "patches": patches}
    (out / "PATCH-CATALOG.json").write_text(json.dumps(catalog, separators=(",", ":")) + "\n")
    summary = {"status": catalog["status"], "raw_depth_counts": depth_counts,
               "total_complete_leaves": sum(s["leaves"] for s in states),
               "total_stream_ascii_bytes": sum(s["stream_ascii_bytes"] for s in states),
               "states": states, "seconds": time.monotonic()-started}
    (out / "GENERATION-SUMMARY.json").write_text(json.dumps(summary, indent=2) + "\n")
    files = sorted(p for p in out.iterdir() if p.is_file() and p.name != "MANIFEST.json")
    (out / "MANIFEST.json").write_text(json.dumps({"files": {p.name: {"bytes": p.stat().st_size, "sha256": hashlib.sha256(p.read_bytes()).hexdigest()} for p in files}}, indent=2) + "\n")
    print(json.dumps({k: v for k, v in summary.items() if k != "states"}))


if __name__ == "__main__":
    main()
