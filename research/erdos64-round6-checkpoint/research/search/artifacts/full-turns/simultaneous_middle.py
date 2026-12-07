"""Exhaustive minimal unions for both uncovered theta2-middle turns.

The starting cycles A,B agree on A[0:3]=B[0:3].  C is aligned
C0=A0, C1=A1, C2=w, and D is aligned D0=A2, D1=A1, D2=w.
Girth twelve and cubic degree make each pair of distinct meeting C12s
intersect in one path of one to six edges.  The no-C16 hypothesis excludes
four.  Cubic degree at A0,A2 forces C and D to continue on one of the two
long arms.  Thus all possible unions occur in the finite cases below.

This is an exact Python diagnostic, not a kernel-checked graph theorem.
All vertices not forced into A|B|C are new and distinct, as exact support
intersections require.  No full global coverage or vertex transitivity
is assumed of these nonregular finite patches.
"""
from collections import Counter, defaultdict
from itertools import combinations
from pathlib import Path
import json

ALLOWED = (1, 2, 3, 5, 6)
LONG = (2, 3, 5, 6)


def edges(c):
    return {tuple(sorted((c[i], c[(i + 1) % len(c)]))) for i in range(len(c))}


def graph(cs):
    adj = defaultdict(set)
    for c in cs:
        for u, v in edges(c):
            adj[u].add(v)
            adj[v].add(u)
    return dict(adj)


def all_cycles_reference(adj):
    out = []
    for root in sorted(adj):
        def rec(path, used):
            for v in sorted(adj[path[-1]]):
                if v == root and len(path) >= 3 and path[1] < path[-1]:
                    out.append(path)
                elif v > root and v not in used:
                    rec(path + [v], used | {v})
        rec([root], {root})
    return out


def all_cycles(adj):
    """Enumerate the binary cycle space and retain connected 2-regular sets.

    A spanning forest's fundamental cycles are a basis for every even edge
    set.  Each simple cycle occurs exactly once among their XOR sums.
    """
    ee = sorted((v, w) for v in adj for w in adj[v] if v < w)
    edge_index = {e: i for i, e in enumerate(ee)}
    parent, depth, parent_edge, tree_edges = {}, {}, {}, set()
    for root in sorted(adj):
        if root in parent:
            continue
        parent[root], depth[root] = root, 0
        queue = [root]
        for v in queue:
            for w in sorted(adj[v]):
                if w not in parent:
                    parent[w], depth[w] = v, depth[v] + 1
                    e = edge_index[tuple(sorted((v, w)))]
                    parent_edge[w] = e
                    tree_edges.add(e)
                    queue.append(w)
    basis = []
    for e, (u, v) in enumerate(ee):
        if e in tree_edges:
            continue
        mask = 1 << e
        while u != v:
            if depth[u] >= depth[v]:
                mask ^= 1 << parent_edge[u]
                u = parent[u]
            else:
                mask ^= 1 << parent_edge[v]
                v = parent[v]
        basis.append(mask)
    masks = [0] * (1 << len(basis))
    out = []
    for subset in range(1, len(masks)):
        bit = subset & -subset
        mask = masks[subset ^ bit] ^ basis[bit.bit_length() - 1]
        masks[subset] = mask
        sub = defaultdict(list)
        todo = mask
        while todo:
            bit = todo & -todo
            u, v = ee[bit.bit_length() - 1]
            sub[u].append(v)
            sub[v].append(u)
            todo ^= bit
        if any(len(ns) != 2 for ns in sub.values()):
            continue
        root = min(sub)
        C, previous, v = [root], root, min(sub[root])
        while v != root:
            C.append(v)
            a, b = sub[v]
            previous, v = v, b if a == previous else a
        if len(C) == len(sub):
            out.append(C)
    return sorted(out)


def bipartite(adj):
    col = {}
    for root in adj:
        if root in col:
            continue
        col[root] = 0
        queue = [root]
        for v in queue:
            for w in adj[v]:
                if w not in col:
                    col[w] = 1 - col[v]
                    queue.append(w)
                elif col[w] == col[v]:
                    return False
    return True


def triple(L):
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
    return A, B, C, fresh


def fourth(A, B, C, fresh, a, b, c):
    D = [None] * 12
    def assign(i, x):
        i %= 12
        if D[i] is not None and D[i] != x:
            return False
        D[i] = x
        return True
    for old, length, sign in ((A, a, -1), (B, b, -1), (C, c, 1)):
        for j in range(length + 1):
            if not assign(1 + sign * j, old[(1 + j) % 12]):
                return None, "assignment_conflict"
    for i in range(12):
        if D[i] is None:
            D[i] = fresh
            fresh += 1
    if len(set(D)) != 12:
        return None, "not_injective"
    for old, length in ((A, a), (B, b), (C, c)):
        expected = {old[(1 + j) % 12] for j in range(length + 1)}
        if set(D) & set(old) != expected:
            return None, "extra_pair_intersection"
    return D, None


def turn_counts(adj, cycles):
    turns = Counter()
    for C in cycles:
        for i, v in enumerate(C):
            turns[(v, *sorted((C[i - 1], C[(i + 1) % len(C)])))] += 1
    return {v: sorted(turns[(v, *sorted(pair))] for pair in combinations(adj[v], 2))
            for v in sorted(adj) if len(adj[v]) == 3}


def main():
    rejects = Counter()
    rows = []
    triples = []
    for L in LONG:
        A, B, C, fresh = triple(L)
        ac = all_cycles(graph([A, B, C]))
        triples.append({"L": L, "spectrum": dict(sorted(Counter(map(len, ac)).items()))})
        for long_side in ("A", "B"):
            for M in LONG:
                a, b = (M, 1) if long_side == "A" else (1, M)
                for c in ALLOWED:
                    D, reason = fourth(A, B, C, fresh, a, b, c)
                    if reason:
                        rejects[reason] += 1
                        continue
                    adj = graph([A, B, C, D])
                    if max(map(len, adj.values())) > 3:
                        rejects["degree_above_three"] += 1
                        continue
                    cs = all_cycles(adj)
                    spectrum = Counter(map(len, cs))
                    if min(spectrum) < 12:
                        rejects["girth_below_twelve"] += 1
                        continue
                    if not bipartite(adj):
                        rejects["not_bipartite"] += 1
                        continue
                    if 16 in spectrum:
                        rejects["contains_C16"] += 1
                        continue
                    c12 = [z for z in cs if len(z) == 12]
                    counts = turn_counts(adj, c12)
                    rows.append({
                        "L": L, "D_long_side": long_side, "M": M, "C_D_overlap": c,
                        "vertices": len(adj),
                        "degree_histogram": dict(sorted(Counter(map(len, adj.values())).items())),
                        "spectrum": dict(sorted(spectrum.items())),
                        "contains_C32": 32 in spectrum,
                        "all_cycles": cs,
                        "all_C12_pair_shared_edges": sorted(len(edges(X) & edges(Y)) for X, Y in combinations(c12, 2)),
                        "turn_counts_at_degree_three": counts,
                        "all_existing_degree_three_turns_covered": all(all(q > 0 for q in qs) for qs in counts.values()),
                        "cycles": {"A": A, "B": B, "C": C, "D": D},
                        "edges": sorted(tuple(sorted((v, w))) for v in adj for w in adj[v] if v < w),
                    })
    report = {
        "description": __doc__, "cases_checked": 4 * 2 * 4 * 5,
        "triple_spectra": triples,
        "rejections": dict(rejects), "survivors": rows,
        "no_C16_survivor_count": len(rows),
        "no_C16_no_C32_survivor_count": sum(not r["contains_C32"] for r in rows),
    }
    Path(__file__).with_name("SIMULTANEOUS-MIDDLE.json").write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps({k: v for k, v in report.items() if k not in ("description", "survivors")}, indent=2))
    for r in rows:
        print({k: v for k, v in r.items() if k not in ("all_cycles", "cycles", "edges", "turn_counts_at_degree_three")})


if __name__ == "__main__":
    main()
