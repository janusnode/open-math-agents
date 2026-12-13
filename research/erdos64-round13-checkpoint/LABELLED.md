# Three equivariant labels at girth 22

## Statement and scope

Let G be a finite simple cubic graph. Assume G contains a 22-cycle, has no shorter cycle and has no odd cycle. Label the three outgoing edges at each vertex by a, b and c. Suppose a vertex-transitive group preserves those labels and there is a fixed inverse map on the labels. Thus traversing an edge labelled x and immediately returning always uses the label x̄ on the return. Then G contains a simple cycle of length 2^k for some k ≥ 2.

The Lean endpoint is `TwentyTwo.Ports.Labelled.solved` in [G22End](lean/G22End.lean). The theorem handles the labelled branch of the girth-22 argument. Vertex transitivity alone does not guarantee this labelling. The other branches use a distinguished matching or transitivity on directed edges.

A **word** lists labels along a walk. A word read around one 22-cycle closes from every vertex, since a label-preserving automorphism can move the starting vertex there. This also transports the entire simple cycle. A **relator** is a word which closes from every vertex. The proof uses this language without assuming that a chosen group acts freely. Throughout the finite search a, b and c correspond to 0, 1 and 2.

## Shortest representatives

There are two cases for the inverse map, up to renaming. In the first all three letters are self-inverse. In the second a is self-inverse and b and c are mutual inverses. In either case choose a least 22-letter word in lexicographic order for each cycle under the following changes.

1. Start at any of the 22 positions and travel in either direction. Reversal reverses the order and inverts each letter.
2. Rename the letters by any permutation commuting with the inverse map. This gives six possible renamings in the first case and two in the second.

A partial word can already have a smaller reading determined entirely by the positions known so far. Another exclusion occurs when two oriented eight-letter windows agree in their middle six letters and disagree at both boundaries. Translating the windows to the same starting vertex of the common six-edge segment forces that overlap. The two outer 16-edge paths give a 32-cycle by the exact-overlap lemma in [TwentyTwoHover](lean/TwentyTwoHover.lean). That lemma uses girth and the short-cycle obstruction to handle potential further intersections.

From one of three first letters there are always two choices at each of the next 21 steps after immediate reversals are removed. The resulting **6,291,456** words per inverse type still include those whose end and start backtrack cyclically. The tree never needs to visit them individually. Each terminal prefix of length j accounts for 2^(22−j) words. The numbers below are counts of terminal prefixes, except where a row explicitly says words.

| Result | Three involutions | One involution |
|---|---:|---:|
| Earlier reading or renaming | 47,075 | 65,996 |
| Exact six-edge overlap | 8,917 | 24,207 |
| Backtracking across the end | 26,656 | 46,625 |
| Full candidate words | 7,807 | 18,552 |
| Total terminal prefixes | 90,455 | 155,380 |
| Binary subtrees checked as packed integers | 459 | 820 |
| Bits in those integers | 2,591,925 | 4,531,133 |

Full candidate words are inputs to further tests. The counts record the first applicable test in the certificate and depend on that order. The two weighted sums over **all** terminal prefixes both equal 6,291,456.

## Products of relators

Relators are closed under rotation, inversion, concatenation and cancellation of adjacent inverse letters. A nonempty reduced relator of length less than 22 is impossible by girth. A cyclically reduced relator of length 32 gives a simple cycle. Otherwise a repeated vertex on the closed walk would provide a nonbacktracking closed segment of length at most 16.

The finite test multiplies the current relator by an oriented copy of the seed at most four times. After each multiplication it freely reduces, rotates by half the current length rounded down and freely reduces again. For example, in the three-involution case, take the seed `ababababababababababac`. A product of the rotations `babababacababababababa` and `ababababababababababac` reduces after the prescribed rotation to `babababacbabababac`, of length 18. The product test therefore rejects this seed.

| Product result | Three involutions | One involution |
|---|---:|---:|
| Too short | 2,647 | 3,193 |
| Length 32 | 2,454 | 4,335 |
| All product exclusions | 5,101 | 7,528 |

The operations used in the proof are the short natural-number instructions in the Lean files. [G22Rules](lean/G22Rules.lean), [G22Sound](lean/G22Sound.lean) and [G22Geometry](lean/G22Geometry.lean) define and justify the operations. Failure to find a product never discards a word.

## Replacing arcs by detours

Align a second 22-cycle with an arc of x edges on the first cycle. Matching labels on the arc and disagreements at both boundaries certify the alignment of a maximal common segment. A detour around the second cycle replaces x edges by 22−x. For pairwise disjoint detours on distinct arcs with positive gaps, the new length is

    22 + 22m − 2(x₁ + ⋯ + xₘ).

Three arcs of total width 12 give 64 and six arcs of total width 13 give 128. For instance, the seed `ababababababacabcacbac` in the three-involution case permits three arcs of widths 9, 2, 1 separated in order by gaps 3, 1, 6. Their starting positions are 0, 12, 15. The outer words are the forward readings beginning at 4 and 17 and the reverse reading beginning with edge 15. Positions are numbered from zero.

Verifying disjointness is essential. The contact lemma considers a possible intersection between two exterior paths. In a cubic graph an intersection forces a shared edge. A maximal common segment has some length t between 1 and 11. Length 6 already gives the previous 32-cycle obstruction. For either relative direction, write p and q for the positive distances to this segment along the two exterior paths, measured from the ends adjacent to the intervening gap. For each choice of one endpoint on each replaced central arc, the exterior connection and either way around the original cycle give eight necessary length tests in all. Each tested length must be even, at least 22 and different from 32. The exact formulas and their proofs are in [ContactSpec](lean/ContactSpec.lean) and the contact lemmas ending in [Contact22](lean/Contact22.lean).

For a contact passing these tests the two exterior label strings would have to agree along the shared segment and disagree just beyond its two ends. The first detour pass rules out every potential contact by these label requirements. In the second pass, a remaining possible contact gives an extra relator. Follow the first outer path from the central arc to the contact, return on the second path and retrace the original gap. The additional product test may use both this relator and the seed. Both passes check every relevant pair of exterior paths.

| Disposition of full candidates | Three involutions | One involution |
|---|---:|---:|
| Products above | 5,101 | 7,528 |
| Three detours with label exclusions | 2,596 | 10,914 |
| Remaining after the first pass | 110 | 110 |
| Three detours with the extra test available | 93 | 90 |
| Six detours with the extra test available | 12 | 17 |
| Left for structural arguments | 5 | 3 |

The first detour pass checks 29,046 and 140,131 potential contact configurations respectively. In the second pass 796 and 895 configurations require an extra product test. These are counts of tests over all word and detour pairs. They need not represent distinct graphs.

## The last eight words

The **three-involution** case leaves these five words.

- `ababababababababababab` avoids c. Deleting the c-matching gives degree two at every vertex. Transporting this shortest cycle gives a partition into 22-cycles, covered by the separate partition theorem in [TwentyTwoWheel](lean/TwentyTwoWheel.lean).
- `abababababacbcbcacbcbc` has an explicit 64-step relator. The proof in [Special22](lean/Special22.lean) excludes shortest collisions of lengths 22, 24, 26, 28 and 30. Smaller collisions violate girth, odd lengths violate parity, and a shortest collision of length 32 already yields a dyadic cycle.
- `abababababacabacacabac`, `ababababacabacacacabac` and `ababababacacabacabacac` realize all four ways to enter and leave an a-edge using b and c. The proof compares each with the other possible 22-cycles in the **same ambient labelling**. Excluding the partition word, there are 3 × 109 × 6 = 1,962 comparisons. Eighteen already alternate with a, and 1,944 give three-detour certificates using both cycles. Thus in a counterexample every shortest cycle would alternate with a. The four turns give the local crossing hypothesis of the alternating-matching theorem in [FourTurns22](lean/FourTurns22.lean) and [ZigMain](lean/ZigMain.lean).

The **one-involution** case leaves these three words.

- `bbbbbbbbbbbbbbbbbbbbbb` avoids a and gives the partition argument.
- `ababbabacccababbabaccc` is handled by the 64-step collision certificate in [SpecialPair22](lean/SpecialPair22.lean).
- `ababababababababababab` alternates with a. In this inverse type all permitted renamings preserve a. If any shortest cycle fails to alternate, choosing that cycle first excludes this word. Otherwise the alternating-matching result applies via [Paired22](lean/Paired22.lean).

The argument uses the full set of shortest cycles when needed. It does not assume that all such cycles belong to one orbit.

## Checking the computation

[G22Block0](lean/G22Block0.lean) through [G22Block47](lean/G22Block47.lean) contain the 1,279 binary subtrees. A fork stores the bit length of its left subtree and both child certificates. A terminal instruction gives the evidence for one test. Theorems in [G22Verified](lean/G22Verified.lean) justify following any least candidate through this tree. [G22Check](lean/G22Check.lean) joins the subtrees into the six roots. The three roots per inverse type correspond to the possible first letters. The residual tests are in the eight `G22Rows*.lean` files and the three `G22CrossCheck*.lean` files. Lean verifies closed finite statements by kernel reduction. The theorem does not trust a search program.

For an independent check of the displayed counts, from the packet root run `python3 label_audit.py` with ordinary Python 3.10 or newer and assertions enabled. It reads the emitted trees, checks the labelled operations, tests all feasible contacts directly against the eight necessary length conditions, and repeats the mixed-word tests. It uses exhaustive enumeration of contact parameters without the slack bounds used by the Lean checker. The resulting data are in `label-statistics.json`. This small script audits the discrete data. The graph lemmas, special collision arguments and final conclusion are proved in Lean.
