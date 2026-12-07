"""Bounded differential check of scout reference merger versus CSP pruning.

The candidates originate in the two scout functions. Their accept/reject
filter uses the audit's independent graph construction and BFS girth test.
No candidate or generated file is written to the scout directory.
"""
from collections import Counter, deque
import json
import sys
import time

sys.dont_write_bytecode = True
from audit import HERE, SOURCE, load, union_edges, adjacency, bipartite, cycles, theta_lengths
sys.path.insert(0, str(SOURCE))
from extend_turn import completions, completions_reference


def girth_at_least_12(ee):
    a = adjacency(ee)
    for start in a:
        parent, distance = {start: None}, {start: 0}
        todo = deque([start])
        while todo:
            v = todo.popleft()
            for w in a[v]:
                if w not in distance:
                    parent[w] = v
                    distance[w] = distance[v] + 1
                    todo.append(w)
                elif parent[v] != w and parent[w] != v and distance[v] + distance[w] + 1 < 12:
                    return False
    return True


def accepted(cs, turn, enum, cap=100_000):
    stats, out = Counter(), set()
    for d in enum(cs, turn, (1, 2, 6)):
        stats["raw_candidates"] += 1
        if stats["raw_candidates"] > cap:
            raise RuntimeError("per-patch reference/CSP cap exceeded")
        ee = union_edges(cs + [d])
        a = adjacency(ee)
        if max(map(len, a.values())) > 3:
            stats["degree_rejected"] += 1
        elif not bipartite(ee):
            stats["bipartite_rejected"] += 1
        elif not girth_at_least_12(ee):
            stats["girth_rejected"] += 1
        else:
            stats["valid_candidates"] += 1
            out.add(tuple(sorted(ee)))
    stats["distinct_valid_unions"] = len(out)
    return stats, out


def main():
    first = load("FIFTH-TURN-3_5-0.json")
    simultaneous = load("SIMULTANEOUS-MIDDLE.json")
    seeds = [r for r in simultaneous["survivors"] if not r["contains_C32"] and not set(r["all_C12_pair_shared_edges"]) & {3, 5}]
    patches = [(["seed", r["source_index"]], [c for c in seeds[r["source_index"]]["all_cycles"] if len(c) == 12], r["required_turn"], r["survivor_examples"]) for r in first["rows"]]
    for layer in load("ITERATED-TURNS.json")["layers"]:
        patches.extend((["layer", layer["layer"], r["state"]], r["C12_cycles"], r["turns"][0], r["extensions"][0]["survivors"]) for r in layer["states"])
    report = {"description": __doc__, "bounded_reference_stop": {"label": ["layer", 1, 0], "raw_candidates_limit": 100000,
              "explanation": "An earlier differential run reached the deliberate reference cap. This rerun compares all eight seeds and all five layer-zero patches; later patches use CSP only."}, "patches": []}
    for label, cs, turn, expected_survivors in patches:
        started = time.monotonic()
        fs, fast = accepted(cs, turn, completions)
        if label[0] == "seed" or label[1] == 0:
            rs, reference = accepted(cs, turn, completions_reference)
            assert reference == fast, (label, len(reference - fast), len(fast - reference))
            reference_report = dict(rs)
        else:
            reference_report = "not checked beyond the declared bound"
        outcomes, independent_survivors = Counter(), set()
        if label[0] == "seed" or label[1] < 2:
            for ee in fast:
                ac = cycles(set(ee))
                lens = Counter(map(len, ac))
                assert min(lens) >= 12
                if 16 in lens:
                    outcomes["contains_C16"] += 1
                elif 32 in lens:
                    outcomes["contains_C32"] += 1
                elif set(theta_lengths([c for c in ac if len(c) == 12])) & {3, 5}:
                    outcomes["contains_theta3_or5"] += 1
                else:
                    outcomes["survivors"] += 1
                    independent_survivors.add(ee)
            assert independent_survivors == {tuple(sorted(union_edges(r["C12_cycles"]))) for r in expected_survivors}
        else:
            outcomes["classification_delegated_to_independent_edge_enumeration"] = len(fast)
        row = {"label": label, "reference": reference_report, "CSP": dict(fs),
               "independent_DFS_outcomes": dict(outcomes), "seconds": time.monotonic() - started}
        report["patches"].append(row)
        print(json.dumps(row), flush=True)
        (HERE / "ENUMERATOR-COMPARISON.json").write_text(json.dumps(report, indent=2) + "\n")


if __name__ == "__main__":
    main()
