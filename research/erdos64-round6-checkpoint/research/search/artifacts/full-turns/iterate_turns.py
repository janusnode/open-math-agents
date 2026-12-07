"""Iterate required full-turn/minimum-four-support C12 extensions.

Python-only finite diagnostic.  No surviving patch is claimed to have a
finite cubic vertex-transitive completion.  Every successful closure would
still require a formal completeness proof before theorem use.
"""
from collections import Counter
from itertools import combinations
from pathlib import Path
import argparse
import json
import time

import networkx as nx
from simultaneous_middle import graph, all_cycles
from extend_turn import extend, choose_turn


def nxgraph(cs):
    g = nx.Graph()
    for v, ns in graph(cs).items():
        for w in ns:
            g.add_edge(v, w)
    return g


def dedup(rows):
    out, bins = [], {}
    for row in rows:
        g = nxgraph(row["C12_cycles"])
        key = nx.weisfeiler_lehman_graph_hash(g)
        if any(nx.is_isomorphic(g, old) for old in bins.get(key, [])):
            continue
        bins.setdefault(key, []).append(g)
        out.append(row)
    return out


def choices(cs):
    adj = graph(cs)
    missing = choose_turn(adj, cs)
    if missing is not None:
        return [missing], "full_turn_coverage"
    # Transitivity makes the TOTAL number of C12 supports through each
    # vertex equal, and theta2 guarantees at least four.  Existing cycles
    # certify a lower bound for that common number.
    counts = {v: sum(v in C for C in cs) for v in adj}
    target = max(4, max(counts.values()))
    under = [v for v in adj if len(adj[v]) == 3 and counts[v] < target]
    if under:
        v = min(under, key=lambda z: (counts[z], z))
        return [(x, v, y) for x, y in combinations(sorted(adj[v]), 2)], "support_count_uniformity"
    return [], "needs_new_third_neighbor"


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--layers", type=int, default=8)
    ap.add_argument("--state-limit", type=int, default=100)
    ap.add_argument("--resume", action="store_true")
    args = ap.parse_args()
    seed = json.loads(Path(__file__).with_name("FIFTH-TURN-3_5-0.json").read_text())
    rows = []
    for source in seed["rows"]:
        assert source["stats"].get("survivors", 0) == len(source["survivor_examples"])
        for r in source["survivor_examples"]:
            rows.append({"C12_cycles": r["C12_cycles"], "origin": [source["source_index"]],
                         "spectrum": r["spectrum"]})
    rows = dedup(rows)
    report = {"forbidden_theta": [3, 5], "initial_isomorphism_types": len(rows), "layers": []}
    first_layer = 0
    if args.resume:
        report = json.loads(Path(__file__).with_name("ITERATED-TURNS.json").read_text())
        last = report["layers"][-1]
        rows = dedup([{"C12_cycles": s["C12_cycles"],
                       "origin": r["origin"] + [[last["layer"], r["state"], e["turn"]]],
                       "spectrum": s["spectrum"]}
                      for r in last["states"] for e in r["extensions"] for s in e["survivors"]])
        first_layer = last["layer"] + 1
    for layer in range(first_layer, args.layers):
        next_rows, layer_rows = [], []
        for index, row in enumerate(rows):
            cs = row["C12_cycles"]
            turns, reason = choices(cs)
            print({"layer": layer, "state": index, "C12_count": len(cs), "reason": reason,
                   "turns": turns}, flush=True)
            result = {"state": index, "origin": row["origin"], "C12_cycles": cs,
                      "reason": reason, "turns": turns, "extensions": []}
            if not turns:
                result["stalled"] = True
            for turn in turns:
                started = time.monotonic()
                stats, survivors = extend(cs, turn, (1, 2, 6), (3, 5), keep_limit=1000000)
                for s in survivors:
                    next_rows.append({"C12_cycles": s["C12_cycles"],
                                      "origin": row["origin"] + [[layer, index, turn]],
                                      "spectrum": s["spectrum"]})
                extension = {"turn": turn, "stats": stats,
                             "seconds": time.monotonic() - started,
                             "survivors": survivors}
                result["extensions"].append(extension)
                print({k: v for k, v in extension.items() if k != "survivors"}, flush=True)
            layer_rows.append(result)
        next_rows = dedup(next_rows)
        layer_summary = {"layer": layer, "starting_states": len(rows),
                         "next_isomorphism_types": len(next_rows), "states": layer_rows}
        report["layers"].append(layer_summary)
        Path(__file__).with_name("ITERATED-TURNS.json").write_text(json.dumps(report, indent=2) + "\n")
        if any(r.get("stalled") for r in layer_rows):
            print("STALLED: Some state needs an unexposed third neighbor.", flush=True)
            break
        if not next_rows:
            print("CLOSED: No extension survives this layer.", flush=True)
            break
        if len(next_rows) > args.state_limit:
            print("STOPPED: State cap exceeded.", flush=True)
            break
        rows = next_rows


if __name__ == "__main__":
    main()
