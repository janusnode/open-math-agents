"""Align theta payloads for the Lean ThetaValid checker, preserving old streams.

N payloads remain explicit placeholders. The resulting streams are still
Python data, not complete checked branching certificates.
"""
from pathlib import Path
import json

HERE = Path(__file__).resolve().parent
ALPHABET = "0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz-_"
INDEX = {ch: i for i, ch in enumerate(ALPHABET)}


def edges(c):
    return {tuple(sorted((c[i - 1], c[i]))) for i in range(12)}


def align_theta(a, b, length):
    shared = edges(a) & edges(b)
    vertices = set(a) & set(b)
    assert len(shared) == length and len(vertices) == length + 1
    adjacency = {v: [] for v in vertices}
    for u, v in shared:
        adjacency[u].append(v)
        adjacency[v].append(u)
    endpoints = sorted(v for v, ns in adjacency.items() if len(ns) == 1)
    assert len(endpoints) == 2 and all(1 <= len(ns) <= 2 for ns in adjacency.values())
    path = [endpoints[0]]
    while len(path) <= length:
        candidates = [v for v in adjacency[path[-1]] if v not in path]
        assert len(candidates) == 1
        path.append(candidates[0])
    assert set(path) == vertices

    def align(c):
        start = c.index(path[0])
        choices = [[c[(start + direction * j) % 12] for j in range(12)] for direction in (1, -1)]
        result = [d for d in choices if d[:length + 1] == path]
        assert len(result) == 1
        return result[0]

    aa, bb = align(a), align(b)
    assert set(aa) == set(a) and edges(aa) == edges(a)
    assert set(bb) == set(b) and edges(bb) == edges(b)
    assert all((v in bb) == (i <= length) for i, v in enumerate(aa))
    assert all(aa[i] == bb[i] for i in range(length + 1))
    return aa, bb


def align_stream(stream):
    out, counts, pos = [], {"theta3": 0, "theta5": 0, "next_placeholders": 0}, 0
    while pos < len(stream):
        tag = stream[pos]
        if tag == "D":
            size = 6
        elif tag in "SOC":
            size = 2 + INDEX[stream[pos + 1]]
        elif tag == "N":
            size = 65
            counts["next_placeholders"] += 1
        elif tag == "T":
            size = 26
            length = INDEX[stream[pos + 1]]
            a = [INDEX[ch] for ch in stream[pos + 2:pos + 14]]
            b = [INDEX[ch] for ch in stream[pos + 14:pos + 26]]
            assert length in (3, 5)
            aa, bb = align_theta(a, b, length)
            out.append("T" + ALPHABET[length] + "".join(ALPHABET[v] for v in aa + bb))
            counts["theta" + str(length)] += 1
            pos += size
            continue
        else:
            raise ValueError((pos, tag))
        assert pos + size <= len(stream)
        out.append(stream[pos:pos + size])
        pos += size
    aligned = "".join(out)
    assert len(aligned) == len(stream)
    return aligned, counts


def main():
    out_dir = HERE / "aligned-streams"
    out_dir.mkdir(exist_ok=True)
    rows = []
    for src in sorted(HERE.glob("WITNESS-STREAM-*.txt")):
        stream, counts = align_stream(src.read_text())
        (out_dir / src.name).write_text(stream)
        rows.append({"source": src.name, "bytes": len(stream), **counts})
    report = {"status": "Theta payloads aligned for Lean; next-patch placeholders remain; no completeness claim", "files": rows}
    (HERE / "ALIGNED-STREAM-RESULT.json").write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps({"files": len(rows), "theta3": sum(r["theta3"] for r in rows), "theta5": sum(r["theta5"] for r in rows), "next_placeholders": sum(r["next_placeholders"] for r in rows)}))


if __name__ == "__main__":
    main()
