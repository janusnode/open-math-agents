"""Independent extension enumeration by old-edge walks and outside gaps.

This does not assume the shortest-C12 pair intersection classification.
At an old degree-three vertex every new-cycle edge is old.  At an old
degree-two vertex at most one incident new-cycle edge can be new.  Thus
a new simple C12 alternates old paths and internally fresh outside gaps.
Every possible old contact is retained, including direct new edges between
old vertices.  Exact girth is checked on the resulting finite union.
"""
from collections import Counter
from itertools import combinations
from pathlib import Path
import argparse
import json
import time

from simultaneous_middle import graph, all_cycles, edges, bipartite


def walk_extensions(cs, turn):
    adj = graph(cs)
    fresh = max(adj) + 1
    old = set(adj)
    root = turn[0]
    paths = {}
    for source in adj:
        pp = {source: [source]}
        queue = [source]
        for v in queue:
            for w in adj[v]:
                if w not in pp:
                    pp[w] = pp[v] + [w]
                    queue.append(w)
        paths[source] = pp
    boundary = [v for v in adj if len(adj[v]) == 2]

    def metric_ok(D):
        old_positions = [(i, v) for i, v in enumerate(D) if v in old]
        for (i, u), (j, v) in combinations(old_positions, 2):
            delta = (j - i) % 12
            direction, d = (1, delta) if delta <= 6 else (-1, 12 - delta)
            pp = paths[u][v]
            s = len(pp) - 1
            if s + d < 12:
                if s != d:
                    return False
                for t, w in enumerate(pp):
                    k = (i + direction * t) % 12
                    if k < len(D) and D[k] != w:
                        return False
        return True

    def canonical_fresh(D):
        mapping = {}
        return [v if v in old else mapping.setdefault(v, fresh + len(mapping)) for v in D]

    def rec(D, used_old, previous_was_old):
        cur = D[-1]
        remaining = 13 - len(D)  # number of edges still needed, including closing edge
        for v in adj[cur]:
            if v == root:
                if remaining == 1:
                    yield canonical_fresh(D)
                continue
            if remaining <= 1 or v in used_old:
                continue
            DD = D + [v]
            if metric_ok(DD):
                yield from rec(DD, used_old | {v}, True)
        if len(adj[cur]) != 2 or not previous_was_old:
            return
        for v in boundary:
            closing = v == root
            if v in used_old and not closing:
                continue
            distance = len(paths[cur][v]) - 1
            # The outside gap and an old shortest path are distinct.
            minimum = max(1, 12 - distance)
            for length in range(minimum, remaining + 1):
                if (length - distance) % 2:
                    continue  # old graph's bipartition also colors the new gap
                if length == 1 and v in adj[cur]:
                    continue  # it is an old edge, already enumerated above
                if closing != (length == remaining):
                    continue
                gap = [fresh + len(D) + k for k in range(length - 1)]
                if closing:
                    DD = D + gap
                    if metric_ok(DD):
                        yield canonical_fresh(DD)
                else:
                    DD = D + gap + [v]
                    if metric_ok(DD):
                        yield from rec(DD, used_old | {v}, False)
    yield from rec(list(turn), set(turn), True)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--layer", type=int, default=2)
    ap.add_argument("--state", type=int, default=-1)
    args = ap.parse_args()
    source = json.loads(Path(__file__).with_name("ITERATED-TURNS.json").read_text())
    layer = next(r for r in source["layers"] if r["layer"] == args.layer)
    report = {"layer": args.layer, "states": []}
    for row in layer["states"]:
        if args.state >= 0 and row["state"] != args.state:
            continue
        cs = row["C12_cycles"]
        for turn in row["turns"]:
            stats, seen, survivors = Counter(), set(), []
            started = time.monotonic()
            for D in walk_extensions(cs, turn):
                stats["gap_walk_completions"] += 1
                key = tuple(D)
                if key in seen:
                    stats["duplicate_copy"] += 1
                    continue
                seen.add(key)
                adj = graph(cs + [D])
                if max(map(len, adj.values())) > 3:
                    stats["degree_above_three"] += 1
                    continue
                if not bipartite(adj):
                    stats["not_bipartite"] += 1
                    continue
                ac = all_cycles(adj)
                lens = Counter(map(len, ac))
                if min(lens) < 12:
                    stats["girth_below_twelve"] += 1
                    continue
                stats["girth_valid_unions"] += 1
                if 16 in lens:
                    stats["contains_C16"] += 1
                    continue
                if 32 in lens:
                    stats["contains_C32"] += 1
                    continue
                c12 = [C for C in ac if len(C) == 12]
                shared = [len(edges(A) & edges(B)) for A, B in combinations(c12, 2)]
                if any(l in shared for l in (3, 5)):
                    stats["contains_theta3_or5"] += 1
                    continue
                stats["survivors"] += 1
                survivors.append({"D": D, "spectrum": dict(lens)})
            rr = {"state": row["state"], "turn": turn, "stats": dict(stats),
                  "seconds": time.monotonic() - started, "survivors": survivors}
            report["states"].append(rr)
            print(rr, flush=True)
            Path(__file__).with_name(f"GAP-WALK-LAYER-{args.layer}.json").write_text(json.dumps(report, indent=2) + "\n")


if __name__ == "__main__":
    main()
