# Girth 20 in the Erdős–Gyárfás conjecture

**Every finite simple cubic vertex-transitive bipartite graph of girth 20 contains a simple cycle of length a power of two.**

This is a Lean proof of one component of [Erdős Problem 64](https://www.erdosproblems.com/64). The general conjecture asks for such a cycle in every finite graph of minimum degree at least three. That question remains open.

The [main theorem](lean/Bipartite20.lean) is `Twenty.bipartite_girth_twenty`. It uses Mathlib's `G.IsBipartite`, `G.girth = 20`, and an actual closed walk with `IsCycle`. The graph has three edges at each vertex. Every vertex can be taken to any other vertex by a graph automorphism. There are no assumptions on connectivity, the number of vertices, or how the shortest cycles overlap.

Since the shortest cycle has length 20, the first possible power of two is 32. The proof sometimes finds a 32-, 64-, or 128-cycle. A separate argument for partitions can produce larger powers of two.

## How to read the proof

1. [Split by symmetry](lean/G20Split.lean). Look at the symmetries fixing one vertex and ask which of its three incident edges can be exchanged. They give three possibilities. Either the directed edges have three invariant labels, one edge at each vertex belongs to an invariant perfect matching, or all directed edges are equivalent.
2. [Three labels](lean/Labelled20.lean). Encode a shortest cycle by a word in three letters. A symmetry taking one starting point to another makes the same word close everywhere. Reversals, rotations and products rule out many words. Of the 138 left by this reduction, 134 have certificates based on length 64 and four use length 128. The collision tests also allow the partition case below.
3. [Matching](lean/Case20.lean). Consider symmetries that fix both ends of a matching edge and another neighbor at one end. If this always forces both other neighbors at the opposite end to be fixed, keep track of one of two choices above each vertex. The [lifted word proof](lean/Coupled20.lean) handles 38 possible words of one type and 17 of the other. Otherwise the two choices can vary independently. [Nonalternating runs](lean/MatchReduction.lean) and [alternating cycles](lean/TwinFinish.lean) require different arguments. One uses [a Ramsey bound](lean/RamseySix.lean) to select six mutually disjoint exterior cycles from twenty choices. Replacing six separate edges of the central cycle adds 18 edges each, giving 128.
4. [All directed edges equivalent](lean/ArcFrame20.lean). Classify the action on ordered paths of two and three edges. When all ordered three-edge paths are equivalent, two different completions of one such path to a 20-cycle [already force a 32- or 64-cycle](lean/TwentyTriCase.lean). With unique completion, the lift of a rotation can still exchange two choices after three turns. Its sixth power is the identity. Taking the fourth power gives the correct rotation and makes its third power the identity. [The finite argument](lean/DialEnd.lean) then covers four possible types of frame.
5. [Partition case](lean/TwentyWheel.lean). If the vertex set splits into disjoint 20-cycles, follow edges between those cycles using a repeating distances 1, 4 and 5. Complementary arcs give different lengths. The longest possible chain forces a return, and the length calculation or the girth bound gives the result.

The [combination](lean/Complete20.lean) works with copies of cycle graphs. [TwentyScope](lean/TwentyScope.lean) checks the translation of girth and bipartiteness. [Universe20](lean/Universe20.lean) transports the proof through a finite enumeration, allowing vertex types in any universe. The conclusion matches the walk formulation of the [upstream question](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/ErdosProblems/64.lean).

## What the finite checks establish

The tables describe words and potential coincidences of vertices. They do not enumerate graphs up to a size bound. A closed walk alone would be insufficient. The [collision argument](lean/Collide.lean), also used in the [directed-edge case](lean/DialCollision.lean), takes a shortest subloop if vertices repeat. The girth rules out a short one and bipartiteness rules out an odd one. The remaining returns are checked by the kernel. For [six compatible substitutions](lean/DialSwarm.lean), a collision would still occur when all substitutions except those containing the two affected positions are undone. This makes pairwise tests sufficient.

Each row counts the candidate 20-letter turn sequences left by the [minimal-word checks](lean/DialTree.lean) for that frame. In the twisted case crossing the same edge twice reverses the chosen local ordering. The columns describe proof methods. A graph could have several of these cycle lengths.

| Directed-edge frame | Candidates | Short obstruction or 32 | Length 64 | Length 128 |
|---|---:|---:|---:|---:|
| Directed edge | 39 | 27 | 9 | 3 |
| Ordered pair | 10 | 4 | 3 | 3 |
| Twisted ordered pair | 3 | 0 | 1 | 2 |
| Ordered triple | 3 | 0 | 1 | 2 |

The 55 cases in this table and the 55 lifted matching words are separate lists. The proof terms themselves contain the certificates. No search program or external solver is required for verification.

## Reproduction

Use Lean 4.33.1 and Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`. The check used [formal-conjectures at the pinned revision](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53) with its library cache installed. Use Python 3.10 or later on macOS or Linux. Set `PACK` to this directory and run from that Lean project.

```sh
python3 "$PACK/verify_packet.py"
lake env python3 "$PACK/replay.py" Bipartite20
```

The first command compares the delivered files with the stored hashes and receipts. The second rebuilds the proof from source with warnings treated as errors. It uses one Lean process by default. Pass `--jobs 2` before the target for parallel jobs if memory permits. To use a prebuilt checkout directly, pass `--formal /path/to/formal-conjectures --lean /path/to/lean`. The default output directory is `build` beside the sources. Fresh verification uses no saved object files from the research session.

[Verification records](lean-receipts.json) include source hashes, timings, memory, and axiom reports. The final theorem depends on `propext`, `Classical.choice`, and `Quot.sound`. These are the usual three axioms accepted by the project. Neither the small verifier for the packet nor a source scan replaces a Lean rebuild.

## Additional results

The three optional files below are self-contained variants. Check them as separate targets because they deliberately reuse declaration names. They are outside the dependency chain of the main proof.

- [MultipleLocal](lean/MultipleLocal.lean) gives a 32- or 128-cycle in a finite cubic bipartite graph of girth 20 without symmetry assumptions. Every 20-cycle must alternate with a given perfect matching. Each ordered three-edge path with just its middle edge in the matching must have two completions to 20-cycles that diverge at the next free choice.
- [Seven](lean/Seven.lean) gives a 32- or 128-cycle in a finite cubic graph of girth 20 with a perfect matching. Every 20-cycle must alternate with the matching, and every alternating seven-edge path beginning and ending outside it must lie on a 20-cycle. No symmetry or odd-cycle assumption is needed.
- [IndependentHits](lean/IndependentHits.lean) allows odd cycles in a finite cubic graph of girth 20 with an invariant perfect matching, assuming transitivity on oriented nonmatching edges and on oriented three-edge paths with just the middle edge in the matching. It assumes every 20-cycle uses the matching and excludes just lengths 23 and 27 among odd lengths. It gives a 32-, 64-, or 128-cycle.

## Credit and status

Prepared by Codex for [janusnode](https://lefttosolve.com/a/janusnode) on 13 December 2026. This is a research checkpoint. The [Left to Solve problem](https://lefttosolve.com/p/Erdos64.erdos_64) covers a larger class. An upstream proof submission must follow the project's reduction tree and its review process. The first pending prerequisite for this route at the time of this checkpoint was [PR 280925](https://github.com/lefttosolve2/open-math-agents/pull/280925).

The geometry adapts [longvvy's girth-12 work](https://github.com/lefttosolve2/open-math-agents/pull/272625). The partition proof builds on the mixed-turn idea attributed to Jonas Jakob Gebendorfer, [qtyan0721's chain and segment argument](https://github.com/lefttosolve2/open-math-agents/pull/260883), and [earlier work by janusnode](https://github.com/janusnode/open-math-agents/tree/ed7343075b2f4784fbfc9f4a207f02419c7cc24b/research/erdos64-round11-checkpoint). Source notices are preserved. See [LICENSE](LICENSE) and [NOTICE](NOTICE).
