"""Independent read-only audit of the round-six scout JSON and exact iso links.

Does not import any scout module. Writes only inside search-audit.
"""
from collections import Counter, deque
from itertools import combinations
from pathlib import Path
import hashlib
import json
import networkx as nx

HERE = Path(__file__).resolve().parent
SOURCE = HERE.parent / "full-turns"


def load(name):
    return json.loads((SOURCE / name).read_text())


def cycle_edges(c):
    return {tuple(sorted((c[i - 1], c[i]))) for i in range(len(c))}


def union_edges(cs):
    return set().union(*(cycle_edges(c) for c in cs))


def adjacency(ee):
    a = {}
    for u, v in ee:
        assert u != v
        a.setdefault(u, set()).add(v)
        a.setdefault(v, set()).add(u)
    return a


def cycles(ee, limit=None):
    """Minimum-vertex DFS, one orientation per simple cycle."""
    a = adjacency(ee)
    out = []
    for root in sorted(a):
        def visit(path, used):
            for nxt in sorted(a[path[-1]]):
                if nxt == root:
                    if len(path) >= 3 and path[1] < path[-1]:
                        out.append(tuple(path))
                elif nxt > root and nxt not in used and (limit is None or len(path) < limit):
                    visit(path + [nxt], used | {nxt})
        visit([root], {root})
    return out


def bipartite(ee):
    a = adjacency(ee)
    colors = {}
    for start in a:
        if start in colors:
            continue
        colors[start] = 0
        todo = deque([start])
        while todo:
            v = todo.popleft()
            for w in a[v]:
                if w in colors:
                    if colors[v] == colors[w]:
                        return False
                else:
                    colors[w] = 1 - colors[v]
                    todo.append(w)
    return True


def support_keys(cs):
    return {frozenset(c) for c in cs}


def theta_lengths(cs):
    return sorted(len(cycle_edges(a) & cycle_edges(b)) for a, b in combinations(cs, 2))


def check_patch(cs, spectrum=None, turn=None):
    assert all(len(c) == 12 and len(set(c)) == 12 for c in cs)
    ee = union_edges(cs)
    a = adjacency(ee)
    assert max(map(len, a.values())) <= 3
    ac = cycles(ee)
    lens = Counter(map(len, ac))
    assert min(lens) >= 12 and bipartite(ee)
    assert 16 not in lens and 32 not in lens
    c12 = [c for c in ac if len(c) == 12]
    assert len(cs) == len(support_keys(cs)) == len(c12)
    assert support_keys(cs) == support_keys(c12)
    assert not set(theta_lengths(c12)) & {3, 5}
    if spectrum is not None:
        assert dict(lens) == {int(k): v for k, v in spectrum.items()}
    # Every supplied C12 must be induced in the union, and every meeting
    # distinct C12 pair really has the advertised single common path.
    for c in c12:
        assert {e for e in ee if set(e) <= set(c)} == cycle_edges(c)
    for c, d in combinations(c12, 2):
        shared_vertices = set(c) & set(d)
        if not shared_vertices:
            continue
        shared_edges = cycle_edges(c) & cycle_edges(d)
        shared = adjacency(shared_edges)
        assert set(shared) == shared_vertices
        assert len(shared_edges) + 1 == len(shared_vertices)
        assert sum(len(ns) == 1 for ns in shared.values()) == 2
        assert all(len(ns) <= 2 for ns in shared.values())
        todo, seen = [next(iter(shared))], set()
        for v in todo:
            if v in seen:
                continue
            seen.add(v)
            todo.extend(shared[v] - seen)
        assert seen == shared_vertices
        assert len(shared_edges) in {1, 2, 6}
    if turn is not None:
        x, v, y = turn
        assert len({x, v, y}) == 3 and {x, y} <= a[v] and len(a[v]) == 3
        assert all(not (v in c and {c[c.index(v) - 1], c[(c.index(v) + 1) % 12]} == {x, y}) for c in c12)
    return {"vertices": len(a), "edges": len(ee), "cycle_rank": len(ee) - len(a) + 1,
            "C12_count": len(c12), "degree_histogram": dict(Counter(map(len, a.values()))),
            "spectrum": dict(sorted(lens.items()))}


def initial_union(L, side, M, c):
    A = list(range(12))
    B = [0, 1, 2] + list(range(12, 21))
    C = [None] * 12
    for j in range(L + 1):
        C[(1 - j) % 12] = A[(1 - j) % 12]
    fresh = 21
    for i in range(12):
        if C[i] is None:
            C[i] = fresh
            fresh += 1
    D = [None] * 12
    lengths = (M, 1, c) if side == "A" else (1, M, c)
    for old, length, direction in zip((A, B, C), lengths, (-1, -1, 1)):
        for j in range(length + 1):
            position, value = (1 + direction * j) % 12, old[(1 + j) % 12]
            if D[position] not in (None, value):
                return None, "assignment_conflict"
            D[position] = value
    for i in range(12):
        if D[i] is None:
            D[i] = fresh
            fresh += 1
    if len(set(D)) != 12:
        return None, "not_injective"
    for old, length in zip((A, B, C), lengths):
        if set(D) & set(old) != {old[(1 + j) % 12] for j in range(length + 1)}:
            return None, "extra_pair_intersection"
    return [A, B, C, D], None


def audit_initial():
    stored = load("SIMULTANEOUS-MIDDLE.json")
    lookup = {(r["L"], r["D_long_side"], r["M"], r["C_D_overlap"]): r for r in stored["survivors"]}
    rejections, checked, survivors, seeds = Counter(), 0, 0, []
    for L in (2, 3, 5, 6):
        for side in ("A", "B"):
            for M in (2, 3, 5, 6):
                for c in (1, 2, 3, 5, 6):
                    checked += 1
                    cs, why = initial_union(L, side, M, c)
                    if not why:
                        ee = union_edges(cs)
                        a = adjacency(ee)
                        if max(map(len, a.values())) > 3:
                            why = "degree_above_three"
                        else:
                            ac = cycles(ee)
                            lens = Counter(map(len, ac))
                            if min(lens) < 12:
                                why = "girth_below_twelve"
                            elif not bipartite(ee):
                                why = "not_bipartite"
                            elif 16 in lens:
                                why = "contains_C16"
                    key = (L, side, M, c)
                    if why:
                        rejections[why] += 1
                        assert key not in lookup
                        continue
                    r = lookup[key]
                    survivors += 1
                    assert ee == {tuple(e) for e in r["edges"]}
                    assert dict(lens) == {int(k): v for k, v in r["spectrum"].items()}
                    assert support_keys(ac) == support_keys(r["all_cycles"])
                    assert len(ac) == len(r["all_cycles"])
                    c12 = [x for x in ac if len(x) == 12]
                    assert theta_lengths(c12) == r["all_C12_pair_shared_edges"]
                    if 32 not in lens and not set(theta_lengths(c12)) & {3, 5}:
                        seeds.append({"parameters": key, **check_patch(c12)})
    assert checked == stored["cases_checked"] == 160
    assert dict(rejections) == stored["rejections"]
    assert survivors == len(lookup) == 98
    assert len(seeds) == 8
    return {"cases": checked, "rejections": dict(rejections), "survivors": survivors, "seeds": seeds}


def graph_iso(source_cs, target_cs):
    a, b = nx.Graph(), nx.Graph()
    a.add_edges_from(union_edges(source_cs))
    b.add_edges_from(union_edges(target_cs))
    matcher = nx.algorithms.isomorphism.GraphMatcher(a, b)
    if not matcher.is_isomorphic():
        return None
    mapping = matcher.mapping
    assert set(mapping) == set(a) and set(mapping.values()) == set(b)
    assert {tuple(sorted((mapping[u], mapping[v]))) for u, v in a.edges()} == union_edges(target_cs)
    return sorted(mapping.items())


def audit_layers():
    fifth, data = load("FIFTH-TURN-3_5-0.json"), load("ITERATED-TURNS.json")
    initial = load("SIMULTANEOUS-MIDDLE.json")
    seeds = [r for r in initial["survivors"] if not r["contains_C32"] and not set(r["all_C12_pair_shared_edges"]) & {3, 5}]
    raw, checks, links = [], [], []
    for source in fifth["rows"]:
        seed = seeds[source["source_index"]]
        assert source["source_parameters"] == [seed["L"], seed["D_long_side"], seed["M"], seed["C_D_overlap"]]
        cs = [c for c in seed["all_cycles"] if len(c) == 12]
        turn = source["required_turn"]
        checks.append({"label": ["initial", source["source_index"]], **check_patch(cs, seed["spectrum"], turn)})
        assert source["stats"].get("survivors", 0) == len(source["survivor_examples"])
        for i, survivor in enumerate(source["survivor_examples"]):
            d = survivor["D"]
            assert d[:3] == turn and len(set(d)) == 12
            assert union_edges(cs + [d]) == union_edges(survivor["C12_cycles"])
            check_patch(survivor["C12_cycles"], survivor["spectrum"])
            raw.append((["fifth", source["source_index"], i], survivor["C12_cycles"]))
    for layer in data["layers"]:
        reps = layer["states"]
        assert len(reps) == layer["starting_states"]
        hit = set()
        for label, cs in raw:
            found = []
            for rep in reps:
                mapping = graph_iso(cs, rep["C12_cycles"])
                if mapping is not None:
                    found.append((rep["state"], mapping))
            assert len(found) == 1
            hit.add(found[0][0])
            links.append({"source": label, "target_layer": layer["layer"], "target_state": found[0][0], "bijection": found[0][1]})
        assert hit == set(range(len(reps)))
        new_raw = []
        for row in reps:
            assert row["reason"] == "full_turn_coverage" and not row.get("stalled")
            assert len(row["turns"]) == len(row["extensions"]) == 1
            cs, turn = row["C12_cycles"], row["turns"][0]
            checks.append({"label": ["layer", layer["layer"], row["state"]], **check_patch(cs, turn=turn)})
            extension = row["extensions"][0]
            assert extension["turn"] == turn
            assert extension["stats"].get("survivors", 0) == len(extension["survivors"])
            for i, survivor in enumerate(extension["survivors"]):
                d = survivor["D"]
                assert d[:3] == turn and len(set(d)) == 12
                assert union_edges(cs + [d]) == union_edges(survivor["C12_cycles"])
                check_patch(survivor["C12_cycles"], survivor["spectrum"])
                new_raw.append((["layer", layer["layer"], row["state"], i], survivor["C12_cycles"]))
        if layer is data["layers"][-1]:
            assert not new_raw and layer["next_isomorphism_types"] == 0
        else:
            assert layer["next_isomorphism_types"] == data["layers"][layer["layer"] + 1]["starting_states"]
        raw = new_raw
    return {"patch_checks": checks, "exact_isomorphisms": links}


def main():
    manifest = load("MANIFEST.json")
    for name, metadata in manifest["files"].items():
        payload = (SOURCE / name).read_bytes()
        assert len(payload) == metadata["bytes"]
        assert hashlib.sha256(payload).hexdigest() == metadata["sha256"]
    report = {"manifest_verified": True, "initial": audit_initial(), "stored_layers": audit_layers()}
    (HERE / "AUDIT-RESULT.json").write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps({"manifest_verified": True, "initial_survivors": report["initial"]["survivors"],
                      "initial_seeds": len(report["initial"]["seeds"]),
                      "stored_patch_checks": len(report["stored_layers"]["patch_checks"]),
                      "exact_isomorphism_links": len(report["stored_layers"]["exact_isomorphisms"])}))


if __name__ == "__main__":
    main()
