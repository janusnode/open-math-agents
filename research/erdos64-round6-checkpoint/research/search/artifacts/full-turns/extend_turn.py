"""Enumerate exact new C12 support overlaps through a required old turn.

Every pair intersection is empty or a path of 1,2,3,5,6 edges.  Existing
support equality is impossible for a turn absent from all existing C12s.
This finite enumeration is exhaustive for the minimal union with one new
cycle once the shortest-cycle intersection theorem is supplied.  It does
not assert that a surviving partial graph has a finite cubic VT completion.
"""
from collections import Counter
from itertools import combinations
from pathlib import Path
import argparse
import json
import time

from simultaneous_middle import graph, edges, all_cycles, turn_counts, bipartite


def overlap_patterns(old, allowed):
    patterns = [dict()]
    for length in allowed:
        for t in range(12):
            for s in range(12):
                for direction in (1, -1):
                    patterns.append({(t + j) % 12: old[(s + direction * j) % 12]
                                     for j in range(length + 1)})
    return patterns


def merge(current, pattern, support, processed):
    # The pattern gives EXACT intersection with this old support.
    for i, v in current.items():
        if v in support and pattern.get(i) != v:
            return None
        if i in pattern and pattern[i] != v:
            return None
    out = dict(current)
    positions = {v: i for i, v in current.items()}
    for i, v in pattern.items():
        if v in positions and positions[v] != i:
            return None
        for supp, pat in processed:
            if v in supp and pat.get(i) != v:
                return None
        out[i] = v
        positions[v] = i
    return out


def completions_reference(old_cycles, turn, allowed):
    supports = [set(C) for C in old_cycles]
    patterns = [overlap_patterns(C, allowed) for C in old_cycles]
    root = dict(enumerate(turn))
    fresh = max(v for C in old_cycles for v in C) + 1

    def rec(current, remaining, processed):
        if not remaining:
            D = [current.get(i) for i in range(12)]
            nxt = fresh
            for i in range(12):
                if D[i] is None:
                    D[i] = nxt
                    nxt += 1
            yield D
            return
        # A cycle containing known forced vertices is far more restrictive.
        ix = max(remaining, key=lambda j: len(set(current.values()) & supports[j]))
        rest = tuple(j for j in remaining if j != ix)
        for pat in patterns[ix]:
            combined = merge(current, pat, supports[ix], processed)
            if combined is not None:
                yield from rec(combined, rest, processed + [(supports[ix], pat)])
    yield from rec(root, tuple(range(len(old_cycles))), [])


def completions(old_cycles, turn, allowed):
    """The same exact intersections, solved by forward-checking a CSP.

    Pairwise consistency is enough: it makes all old vertices have one E
    index, all E indices have one old vertex, and includes a shared old
    vertex in BOTH selected intersections whenever it is included in one.
    """
    supports = [set(C) for C in old_cycles]
    root = dict(enumerate(turn))
    domains = [[p for p in overlap_patterns(C, allowed)
                if merge(root, p, supports[ix], []) is not None]
               for ix, C in enumerate(old_cycles)]
    fresh = max(v for C in old_cycles for v in C) + 1
    adj = graph(old_cycles)
    distances, shortest_paths = {}, {}
    for root_vertex in adj:
        paths = {root_vertex: [root_vertex]}
        queue = [root_vertex]
        for v in queue:
            for w in adj[v]:
                if w not in paths:
                    paths[w] = paths[v] + [w]
                    queue.append(w)
        distances[root_vertex] = {v: len(p) - 1 for v, p in paths.items()}
        shortest_paths[root_vertex] = paths

    def compatible(i, p, j, q):
        for k, v in p.items():
            if k in q and q[k] != v:
                return False
            if v in supports[j] and q.get(k) != v:
                return False
        for k, v in q.items():
            if v in supports[i] and p.get(k) != v:
                return False
        return True

    def partial_degree_ok(current):
        for i, v in current.items():
            added = sum(j in current and current[j] not in adj[v]
                        for j in ((i - 1) % 12, (i + 1) % 12))
            if len(adj[v]) + added > 3:
                return False
        # Distinct paths of total length below twelve cannot coexist.
        # A short E arc and any old shortest path must therefore coincide
        # whenever their length sum is below twelve.
        for i, j in combinations(current, 2):
            u, v = current[i], current[j]
            delta = (j - i) % 12
            direction, d = (1, delta) if delta <= 6 else (-1, 12 - delta)
            s = distances[u][v]
            if s + d < 12:
                if s != d:
                    return False
                path = shortest_paths[u][v]
                for step, w in enumerate(path):
                    k = (i + direction * step) % 12
                    if k in current and current[k] != w:
                        return False
        return True

    def rec(current, remaining):
        if not remaining:
            D = [current.get(i) for i in range(12)]
            nxt = fresh
            for i in range(12):
                if D[i] is None:
                    D[i] = nxt
                    nxt += 1
            yield D
            return
        ix = min(remaining, key=lambda j: len(remaining[j]))
        rest = {j: ps for j, ps in remaining.items() if j != ix}
        for p in remaining[ix]:
            combined = current | p
            if not partial_degree_ok(combined):
                continue
            narrowed = {j: [q for q in qs if compatible(ix, p, j, q)]
                        for j, qs in rest.items()}
            if all(narrowed.values()):
                yield from rec(combined, narrowed)
    yield from rec(root, dict(enumerate(domains)))


def choose_turn(adj, cs):
    counts = turn_counts(adj, cs)
    candidates = []
    for v in adj:
        if len(adj[v]) != 3:
            continue
        for x, y in combinations(sorted(adj[v]), 2):
            used = any(v in C and {C[C.index(v) - 1], C[(C.index(v) + 1) % 12]} == {x, y}
                       for C in cs)
            if not used:
                candidates.append((sum(v in C for C in cs), sum(x in C or y in C for C in cs),
                                   -v, (x, v, y)))
    return max(candidates)[-1] if candidates else None


def canonical_edges(adj):
    return tuple(sorted((v, w) for v in adj for w in adj[v] if v < w))


def extend(cs, turn, allowed, forbidden_theta=(), keep_limit=10):
    stats = Counter()
    surviving = []
    seen = set()
    for D in completions(cs, turn, allowed):
        stats["completed_overlap_patterns"] += 1
        adj = graph(cs + [D])
        ee = canonical_edges(adj)
        if ee in seen:
            stats["duplicate_union"] += 1
            continue
        seen.add(ee)
        if max(map(len, adj.values())) > 3:
            stats["degree_above_three"] += 1
            continue
        if not bipartite(adj):
            stats["not_bipartite"] += 1
            continue
        ac = all_cycles(adj)
        spectrum = Counter(map(len, ac))
        if min(spectrum) < 12:
            stats["girth_below_twelve"] += 1
            continue
        if 16 in spectrum:
            stats["contains_C16"] += 1
            continue
        if 32 in spectrum:
            stats["contains_C32"] += 1
            continue
        c12 = [C for C in ac if len(C) == 12]
        pair_shared = [len(edges(A) & edges(B)) for A, B in combinations(c12, 2)]
        if any(l in pair_shared for l in forbidden_theta):
            stats["forbidden_theta"] += 1
            continue
        stats["survivors"] += 1
        if len(surviving) < keep_limit:
            surviving.append({"D": D, "edges": ee, "spectrum": dict(sorted(spectrum.items())),
                              "degree_histogram": dict(sorted(Counter(map(len, adj.values())).items())),
                              "C12_count": len(c12), "C12_pair_shared_edges": sorted(pair_shared),
                              "next_missing_turn": choose_turn(adj, c12), "C12_cycles": c12})
    return dict(stats), surviving


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--forbid", default="3,5")
    ap.add_argument("--start", type=int, default=0)
    ap.add_argument("--limit", type=int, default=1000)
    args = ap.parse_args()
    forbidden = tuple(int(x) for x in args.forbid.split(",") if x)
    allowed = tuple(l for l in (1, 2, 3, 5, 6) if l not in forbidden)
    source = json.loads(Path(__file__).with_name("SIMULTANEOUS-MIDDLE.json").read_text())
    rows = [r for r in source["survivors"] if not r["contains_C32"]
            and not any(l in r["all_C12_pair_shared_edges"] for l in forbidden)]
    report = {"forbidden_theta": forbidden, "source_count": len(rows), "rows": []}
    for index, r in enumerate(rows):
        if index < args.start or index >= args.start + args.limit:
            continue
        cs = [C for C in r["all_cycles"] if len(C) == 12]
        adj = graph(cs)
        turn = choose_turn(adj, cs)
        started = time.monotonic()
        if turn is None:
            stats, survivors = {"all_existing_turns_covered": 1}, []
        else:
            stats, survivors = extend(cs, turn, allowed, forbidden)
        result = {"source_index": index,
                  "source_parameters": [r["L"], r["D_long_side"], r["M"], r["C_D_overlap"]],
                  "required_turn": turn, "stats": stats,
                  "seconds": time.monotonic() - started, "survivor_examples": survivors}
        report["rows"].append(result)
        print({k: v for k, v in result.items() if k != "survivor_examples"}, flush=True)
        suffix = "_".join(map(str, forbidden)) or "none"
        Path(__file__).with_name(f"FIFTH-TURN-{suffix}-{args.start}.json").write_text(json.dumps(report, indent=2) + "\n")


if __name__ == "__main__":
    main()
