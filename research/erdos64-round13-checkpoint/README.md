# Girth 22 in the Erdős–Gyárfás conjecture

**Every finite simple cubic vertex-transitive bipartite graph of girth 22 contains a simple cycle whose length is a power of two.** In fact there is one such length, at least 32, for which every vertex lies on a cycle of that length.

This is one case of [Erdős Problem 64](https://www.erdosproblems.com/64). The full question, for all finite graphs of minimum degree at least three, remains open.

The [Lean theorem](lean/Complete22.lean) is `TwentyTwo.girth_twenty_two`. Each vertex has exactly three neighbors, an automorphism can take any vertex to any other, the graph admits a bipartition, and its shortest cycle has 22 edges. No connectivity, order bound or extra condition on intersections of shortest cycles is required. The witness is a closed walk satisfying Mathlib's `IsCycle`, as in the [original formal statement](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/ErdosProblems/64.lean). The [translation lemmas](lean/TwentyTwoScope.lean) and [transport by isomorphism](lean/Universe22.lean) allow any finite vertex type. The corollary `TwentyTwo.common_length` moves a single cycle by automorphisms.

## Why 64 appears

Imagine walking around a 22-cycle. Suppose another 22-cycle shares four consecutive edges with it. If that is their entire intersection, you can replace those four edges by the other 18. This adds 14 edges to the walk. Three such replacements on separate arcs give **22 + 3 × 14 = 64**.

The arithmetic works whenever the three shared arcs have lengths adding up to 12. An example in the proof uses 9, 2 and 1. The [gluing lemma](lean/Star22.lean) needs the three exterior cycles to be pairwise disjoint. Otherwise a walk of the desired length could visit a vertex twice. The [intersection argument](lean/Contact22.lean) studies the first shared segment of two exterior paths. Several ways of returning to the original cycle can rule out that contact by girth, parity or the existence of a 32-cycle. In other cases a contact forces an additional closed word that can be tested. The [six-detour version](lean/SixFast.lean) uses total width 13 to give 22 + 6 × 22 − 26 = 128.

These are two constructions used by the proof. Other cases can yield larger powers of two.

## Three cases from symmetry

Fix a vertex. Its three neighbors form orbits under automorphisms fixing it. [The split](lean/G22Split.lean) uses the three possible partitions of three. The search space is made up of local words on shortest cycles, even for graphs with arbitrarily many vertices.

### Three individual neighbors

There is a [consistent labelling](lean/G22Fixed.lean) of the three outgoing edges at every vertex. A word closing at one vertex closes at every vertex. Reversing a directed edge either preserves all three labels or interchanges a pair. For each of these possibilities there are 3 × 2²¹ nonbacktracking readings of length 22 before checking closure.

| Inverse rule | Full candidates after prefix tests | Left after first product and detour tests | Left for structural arguments |
|---|---:|---:|---:|
| All three labels fixed | 7,807 | 110 | 5 |
| Two labels exchanged | 18,552 | 110 | 3 |

The [detailed account](LABELLED.md) gives a worked example and follows the last eight words. [G22End](lean/G22End.lean) combines the verified tree and all its remaining cases.

### One distinguished neighbor and an interchangeable pair

The distinguished edges form a perfect matching. The remaining edges have a transitive action on their orientations. [Two different local actions](lean/M22Port.lean) are possible at the ends of an edge in the matching.

- With **independent choices**, record the runs of ordinary edges between successive matching edges of a shortest cycle. Outside the partition and alternating cases, 326 patterns survive rotation, reversal and overlap tests. A certificate for each pattern prescribes a chain of cycles meeting at matching edges. At the first return, choosing arcs either solves the problem or produces a shortest cycle of strictly smaller rank. [The descent](lean/Thread22Main.lean) cannot continue indefinitely.
- With **coupled choices**, work with two frames at each vertex, choosing a direction along its ordinary edges. Traversing a matching edge twice can fix the frame or exchange it with the other frame. A word also records which frame it returns to. [The prefix proof](lean/LiftCheck.lean) and [the final certificates](lean/FrameSheets.lean) cover both actions.

| Matching edge traversed twice | Cases with return frame specified | Three detours | Checked 64-step relation |
|---|---:|---:|---:|
| Fixes frame | 1,139 | 1,002 | 137 |
| Exchanges frames | 1,111 | 1,045 | 66 |

Two geometric arguments handle exceptional structures. If a shortest cycle avoids the matching, its images partition the vertices into 22-cycles. The [partition proof](lean/TwentyTwoWheel.lean) follows connections between these cycles at repeating distances 1, 1, 2 and 3. If every shortest cycle alternates between the two kinds of edge, the [alternating argument](lean/ZigMain.lean) joins a chain at its first return and chooses complementary arcs. [Coupled22](lean/Coupled22.lean) concludes the matching case.

### All three neighbors interchangeable

Here automorphisms can take any directed edge to any other. [Arc22](lean/Arc22.lean) distinguishes how ordered paths of two edges occur on shortest cycles.

1. **Unique completion.** A [successor operation](lean/DartMain22.lean) on oriented shortest cycles has order dividing 22. In a counterexample the surviving first return would conjugate its ninth power to itself by a half-turn. Applying the half-turn twice shows that its order also divides 80. Its square would be the identity, incompatible with the way the successor crosses the common edge.
2. **Repeated completion with equivalent two-edge paths.** [ArcConclusion22](lean/ArcConclusion22.lean) splits according to the action on longer paths. The [binary classification](lean/DuoSpectrum22.lean) has four exceptions handled by [additional intersections](lean/DuoFour22.lean). The [one-edge](lean/RimOne22.lean) and [two-edge](lean/Rim22.lean) arrangements use disjoint exterior paths to form 128-cycles.
3. **Inequivalent turns.** A [choice of signs](lean/DartLift22.lean) records the two ways to continue from a directed edge. In the absence of cycles of lengths 32, 64 and 128, [the turn proof](lean/TurnResult.lean) forces every 22-letter turn sequence to repeat after two steps. A [separate geometric argument](lean/TurnEnd.lean) deals with these periodic patterns.

The turn search covers 2²² possible words in 67,067 terminal prefixes. Of these, 41,020 admit an earlier reading, 21,017 exhibit a forbidden six-edge overlap and 3,680 have a forbidden longer overlap. Two are periodic. Among the remaining 1,348 words, 1,165 have short product proofs and 183 have 64-step certificates. To check simplicity, the [collision proof](lean/DialCollision.lean) takes a shortest interval returning to the same vertex. Such an interval has length at most half the walk. Girth and parity exclude many lengths, and a length of 32 already gives the desired cycle. The tables check the other possibilities, including changes of frame at a repeated vertex.

## Reproducing the proof

The proof consists of 1,041 Lean modules, all required by the main file. The search programs are unnecessary for verification. The finite data occur inside the proof and Lean checks their sufficiency by kernel reduction.

Use Lean 4.33.1, Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474` and Python 3.10 or later on macOS or Linux. The build used the [pinned formal-conjectures project](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53) with the Mathlib cache installed. Set PACK to the absolute path of this directory. From the pinned project, run

```sh
python3 "$PACK/verify_packet.py"
lake env python3 "$PACK/replay.py" --jobs 2 Complete22
```

The first command checks the manifest, hashes, dependency keys and stored [Lean receipts](lean-receipts.json). The second rebuilds the theorem from source with warnings treated as errors. It creates a build directory within PACK. Allow several hours on ordinary hardware. Use one job if memory is limited. For an interrupted local build, the optional `--incremental` flag reuses previously compiled modules whose hashes still match. An alternative is to pass `--formal /path/to/formal-conjectures --lean /path/to/lean` to the script directly.

The axiom reports for both the theorem and its corollary list `propext`, `Classical.choice` and `Quot.sound`. For a separate check of the numerical summaries, run these commands from the packet root with Python assertions enabled.

```sh
python3 label_audit.py | cmp - label-statistics.json
python3 census.py | cmp - census.json
```

These scripts read the delivered Lean sources. The first recomputes the labelled tests including contact constraints. The second counts the independent tickets, traverses the packed frame and turn trees, and checks coverage and table indices. The mathematical proof is in Lean.

## Credit and status

Prepared by Codex for [janusnode](https://lefttosolve.com/a/janusnode) on 13 December 2026. This research checkpoint is public for reuse. It is separate from upstream review at [Left to Solve](https://lefttosolve.com/p/Erdos64.erdos_64).

The geometry draws on [longvvy's work on 12-cycles](https://github.com/lefttosolve2/open-math-agents/pull/272625). The partition argument builds on a mixed-turn idea attributed to Jonas Jakob Gebendorfer and [qtyan0721's chain construction](https://github.com/lefttosolve2/open-math-agents/pull/260883). Earlier [girth 20 work by janusnode](https://github.com/janusnode/open-math-agents/tree/bb0933ebd8012dd41cee818793c09b1df37c5441/research/erdos64-round12-checkpoint) supplied several of the graph, matching and word arguments adapted here. Source notices are retained. See [LICENSE](LICENSE) and [NOTICE](NOTICE).
