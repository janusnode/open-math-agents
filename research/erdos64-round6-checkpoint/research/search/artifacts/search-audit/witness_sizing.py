"""Measure a compact real-witness stream for the current CSP leaf order.

This is sizing data and independently checked finite witnesses, not a
completeness certificate. Rejected partial CSP domains are not encoded here.
"""
from collections import Counter, deque
import json
import sys
import time

sys.dont_write_bytecode = True
from audit import HERE, SOURCE, load, union_edges, adjacency, cycles, cycle_edges
sys.path.insert(0, str(SOURCE))
from extend_turn import completions

ALPHABET = "0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz-_"
INDEX = {ch: i for i, ch in enumerate(ALPHABET)}


def encode(vs):
    assert all(0 <= v < 64 for v in vs)
    return "".join(ALPHABET[v] for v in vs)


def tree_cycle(u, v, parent):
    left = [u]
    while parent[left[-1]] is not None:
        left.append(parent[left[-1]])
    right = [v]
    while right[-1] not in left:
        right.append(parent[right[-1]])
    return left[:left.index(right[-1]) + 1] + list(reversed(right[:-1]))


def short_cycle(a):
    for root in a:
        parent, distance, queue = {root: None}, {root: 0}, deque([root])
        while queue:
            u = queue.popleft()
            if distance[u] > 5:
                continue
            for v in a[u]:
                if v not in parent:
                    parent[v] = u
                    distance[v] = distance[u] + 1
                    queue.append(v)
                elif parent[u] != v and parent[v] != u:
                    c = tree_cycle(u, v, parent)
                    if len(c) < 12:
                        return c
    return None


def odd_cycle(a):
    parent, colors = {}, {}
    for root in a:
        if root in parent:
            continue
        parent[root], colors[root], queue = None, 0, deque([root])
        while queue:
            u = queue.popleft()
            for v in a[u]:
                if v not in parent:
                    parent[v] = u
                    colors[v] = 1 - colors[u]
                    queue.append(v)
                elif colors[u] == colors[v]:
                    return tree_cycle(u, v, parent)
    return None


def cycle_code(tag, c, ee):
    assert len(c) == len(set(c)) and cycle_edges(c) <= ee
    return tag + ALPHABET[len(c)] + encode(c)


def classify(cs, d, final_lookup):
    ee = union_edges(cs + [d])
    a = adjacency(ee)
    for v, ns in sorted(a.items()):
        if len(ns) > 3:
            neighbors = sorted(ns)[:4]
            assert len(set(neighbors + [v])) == 5 and all(tuple(sorted((v, x))) in ee for x in neighbors)
            return "degree4", "D" + encode([v] + neighbors)
    c = short_cycle(a)
    if c:
        assert 3 <= len(c) < 12
        return "short_cycle", cycle_code("S", c, ee)
    c = odd_cycle(a)
    if c:
        assert len(c) % 2 == 1
        return "odd_cycle", cycle_code("O", c, ee)
    if final_lookup is not None:
        c = final_lookup[tuple(d)]
        return "C" + str(len(c)), cycle_code("C", c, ee)
    ac = cycles(ee)
    assert min(map(len, ac)) >= 12
    for target in (16, 32):
        candidates = [c for c in ac if len(c) == target]
        if candidates:
            return "C" + str(target), cycle_code("C", candidates[0], ee)
    c12 = [c for c in ac if len(c) == 12]
    for i, c in enumerate(c12):
        for other in c12[i + 1:]:
            shared = cycle_edges(c) & cycle_edges(other)
            if len(shared) in {3, 5}:
                vertices = set(c) & set(other)
                sa = adjacency(shared)
                assert set(sa) == vertices and len(shared) + 1 == len(vertices)
                assert sorted(map(len, sa.values())).count(1) == 2 and max(map(len, sa.values())) == 2
                reached, queue = set(), [next(iter(sa))]
                for v in queue:
                    if v in reached:
                        continue
                    reached.add(v)
                    queue.extend(sa[v] - reached)
                assert reached == vertices
                return "theta" + str(len(shared)), "T" + ALPHABET[len(shared)] + encode(c) + encode(other)
    # A next-patch embedding still needs its own finite verification; the
    # stream reserves sixty-four chars, exceeding every current patch map.
    return "next_patch", "N" + "0" * 64


def main():
    simultaneous = load("SIMULTANEOUS-MIDDLE.json")
    fifth = load("FIFTH-TURN-3_5-0.json")
    iterated = load("ITERATED-TURNS.json")
    seeds = [r for r in simultaneous["survivors"] if not r["contains_C32"] and not set(r["all_C12_pair_shared_edges"]) & {3, 5}]
    patches = [(["seed", r["source_index"]], [c for c in seeds[r["source_index"]]["all_cycles"] if len(c) == 12], r["required_turn"], 1) for r in fifth["rows"]]
    multiplicities = ([2, 1, 1, 1, 1], [1, 2, 1, 1], [2, 1])
    for layer in iterated["layers"]:
        patches.extend((["layer", layer["layer"], r["state"]], r["C12_cycles"], r["turns"][0], multiplicities[layer["layer"]][r["state"]]) for r in layer["states"])
    final = {}
    for i in range(2):
        cert = json.loads((HERE / f"FINAL-INCREMENTAL-{i}.json").read_text())
        final[i] = {tuple(INDEX[ch] for ch in d): [INDEX[ch] for ch in c] for d, c in cert["records"]}
    report = {"description": __doc__, "witness_stream_encoding": {"D": "center + four distinct neighbors", "S": "length + short simple cycle", "O": "length + odd simple cycle", "C": "length + simple C16/C32", "T": "shared length + two C12 lists", "N": "65-char placeholder, including tag, for a next-patch embedding"}, "patches": []}
    total_bytes, raw_bytes, total_leaves, raw_leaves = 0, 0, 0, 0
    for label, cs, turn, multiplicity in patches:
        started, counts, encoded = time.monotonic(), Counter(), []
        lookup = final[label[2]] if label[0] == "layer" and label[1] == 2 else None
        for d in completions(cs, turn, (1, 2, 6)):
            reason, code = classify(cs, d, lookup)
            counts[reason] += 1
            encoded.append(code)
        stream = "".join(encoded)
        (HERE / ("WITNESS-STREAM-" + "-".join(map(str, label)) + ".txt")).write_text(stream)
        row = {"label": label, "raw_no_iso_multiplicity": multiplicity, "leaf_count": sum(counts.values()),
               "counts": dict(counts), "encoded_ascii_bytes": len(stream), "seconds": time.monotonic() - started}
        report["patches"].append(row)
        total_bytes += len(stream)
        raw_bytes += len(stream) * multiplicity
        total_leaves += sum(counts.values())
        raw_leaves += sum(counts.values()) * multiplicity
        print(json.dumps(row), flush=True)
    report["representative_totals"] = {"leaves": total_leaves, "witness_ascii_bytes": total_bytes}
    report["raw_no_iso_totals"] = {"leaves": raw_leaves, "witness_ascii_bytes": raw_bytes, "stage_counts_after_seeds": [6, 5, 3, 0]}
    (HERE / "CERTIFICATE-SIZING.json").write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps({k: v for k, v in report.items() if k.endswith("totals")}))


if __name__ == "__main__":
    main()
