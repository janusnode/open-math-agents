"""Independent final C12 enumeration by adding single edges with exact girth.

Unlike the scout enumerators this uses neither pair intersections nor
shortest-C12 interval consistency nor an old-gap decomposition. Fresh
vertices are introduced one at a time, with canonical consecutive names.
Every new edge to an old vertex is checked immediately against the actual
partial union by BFS. A novel edge closes no cycle below 12 iff its endpoints
have distance at least 11 before insertion. This is an exact, monotone test.
"""
from collections import Counter, deque
from pathlib import Path
import argparse
import json
import time

from audit import HERE, load, adjacency, union_edges, cycles


def enumerate_extensions(cs, turn, stats, node_cap):
    ee = union_edges(cs)
    adj = adjacency(ee)
    old = set(adj)
    fresh_start = max(old) + 1
    root = turn[0]
    colors = {root: 0}
    todo = [root]
    for v in todo:
        for w in adj[v]:
            if w not in colors:
                colors[w] = 1 - colors[v]
                todo.append(w)
            else:
                assert colors[w] != colors[v]
    boundary = sorted(v for v in old if len(adj[v]) == 2)

    def novel_edge_allowed(u, v):
        if len(adj[u]) >= 3 or len(adj[v]) >= 3 or colors[u] == colors[v]:
            return False
        # Stop at distance ten: a shorter connection forbids the edge.
        reached = {u}
        frontier = [u]
        for distance in range(1, 11):
            following = []
            for a in frontier:
                for b in adj[a]:
                    if b == v:
                        stats["short_cycle_prunes"] += 1
                        return False
                    if b not in reached:
                        reached.add(b)
                        following.append(b)
            frontier = following
            if not frontier:
                break
        return True

    def visit(path, used, next_fresh):
        stats["recursion_nodes"] += 1
        if stats["recursion_nodes"] > node_cap:
            raise RuntimeError("independent node cap exceeded")
        u = path[-1]
        if len(path) == 12:
            if root in adj[u]:
                stats["extensions"] += 1
                yield path
            elif novel_edge_allowed(u, root):
                stats["extensions"] += 1
                yield path
            return
        for v in sorted(adj[u]):
            if v in old and v not in used:
                yield from visit(path + [v], used | {v}, next_fresh)
        if len(adj[u]) >= 3:
            return
        for v in boundary:
            if v in used or v in adj[u] or not novel_edge_allowed(u, v):
                continue
            adj[u].add(v)
            adj[v].add(u)
            yield from visit(path + [v], used | {v}, next_fresh)
            adj[u].remove(v)
            adj[v].remove(u)
        v = next_fresh
        adj[v] = {u}
        adj[u].add(v)
        colors[v] = 1 - colors[u]
        yield from visit(path + [v], used | {v}, next_fresh + 1)
        del colors[v]
        del adj[v]
        adj[u].remove(v)

    yield from visit(list(turn), set(turn), fresh_start)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--state", type=int, default=-1)
    parser.add_argument("--node-cap", type=int, default=20_000_000)
    args = parser.parse_args()
    data = load("ITERATED-TURNS.json")
    layer = data["layers"][-1]
    report = {"method": __doc__, "states": []}
    alphabet = "0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz-_"
    for row in layer["states"]:
        if args.state >= 0 and row["state"] != args.state:
            continue
        start = time.monotonic()
        stats, records, seen = Counter(), [], set()
        cs, turn = row["C12_cycles"], row["turns"][0]
        for d in enumerate_extensions(cs, turn, stats, args.node_cap):
            key = tuple(d)
            assert len(d) == len(set(d)) == 12 and d[:3] == turn
            assert key not in seen
            seen.add(key)
            ee = union_edges(cs + [d])
            # Independent direct DFS produces actual simple-cycle witnesses.
            ac = cycles(ee)
            assert min(map(len, ac)) >= 12
            targets = [c for c in ac if len(c) == 16]
            if targets:
                witness = targets[0]
                stats["contains_C16"] += 1
            else:
                targets = [c for c in ac if len(c) == 32]
                assert targets, (row["state"], d)
                witness = targets[0]
                stats["contains_C32"] += 1
            assert len(set(witness)) == len(witness)
            # Validate independently of DFS representation/orientation.
            assert all(tuple(sorted((witness[i - 1], witness[i]))) in ee for i in range(len(witness)))
            assert max(d + list(witness)) < 64
            records.append(["".join(alphabet[v] for v in d), "".join(alphabet[v] for v in witness)])
        expected = next(r for r in load("GAP-WALK-LAYER-2.json")["states"] if r["state"] == row["state"])["stats"]
        assert stats["extensions"] == expected["girth_valid_unions"]
        assert stats["contains_C16"] == expected["contains_C16"]
        assert stats["contains_C32"] == expected["contains_C32"]
        out = {"state": row["state"], "turn": turn, "stats": dict(stats),
               "seconds": time.monotonic() - start, "alphabet": alphabet,
               "records": records}
        (HERE / f"FINAL-INCREMENTAL-{row['state']}.json").write_text(json.dumps(out, separators=(",", ":")) + "\n")
        report["states"].append({k: v for k, v in out.items() if k not in ("records", "alphabet")})
        print(json.dumps(report["states"][-1]), flush=True)
    (HERE / f"FINAL-INCREMENTAL-SUMMARY-{args.state}.json").write_text(json.dumps(report, indent=2) + "\n")


if __name__ == "__main__":
    main()
