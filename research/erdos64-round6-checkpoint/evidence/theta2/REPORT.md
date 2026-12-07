# Theta2 foundation: complete supporting theorems

The following results are kernel checked. They do not close the theta2 Erdős64
case and do not assert C16 or C32.

## Exact results and assumptions

`ThetaTwoCoverage.all_two_paths_of_clean_theta_two` assumes a finite cubic
vertex-transitive simple graph, every simple cycle has length at least twelve,
and the original exact `DodecagonTheta.CleanTheta G 2` definition. It proves:

For every x-v-y with x≠y, there is an actual C12 copy C satisfying
C0=x, C1=v, C2=y.

`ThetaTwoCoverage.four_supports_of_clean_theta_two` uses exactly the same
hypotheses. Through every vertex it displays four C12 copies with all six
pairwise vertex-support inequalities.

Neither result assumes no C16, connectedness, bridgelessness, bipartiteness as
a separate premise, collar data, maximal-overlap data, an order restriction,
an involution exclusion, or a triple-support witness. The parent's bipartite
short-cycle exclusions provide the stated girth premise by the existing
verified adapter.

## Mathematical mechanism

Write the shared path as A0-A1-A2. At A0 the copies A,B realize the turns
(A1,A11) and (A1,B11), and these three neighbors are distinct. At A2 they
similarly realize (A1,A3) and (A1,B3).

Suppose a neighbor-pair type is missing somewhere. Transitivity makes some
neighbor-pair type missing at every vertex. Therefore every C12 through A0
must contain A1: otherwise its two used neighbors would be A11,B11, providing
the third pair. The same argument at A2 says every C12 through A2 contains A1.

For each vertex v, take the finite set I(v) of all labelled C12 copies whose
vertex range contains v. An automorphism mapping v to w gives an explicit
bijection I(v)≃I(w), so their cardinalities agree. The two inclusions just
proved therefore reverse: every C12 through A1 contains both A0 and A2.

Move A1 to A0 by an automorphism g. Both gA0 and gA2 are then distinct neighbors
of A0 contained in both displayed supports A,B. A shortest C12 is induced;
the exact theta2 intersection says their sole common neighbor at A0 is A1.
This is a contradiction. This specialized argument avoids constructing the
general canonical matching.

To obtain four supports, take the third neighbor w of the middle vertex A1.
Coverage supplies C12s on A0-A1-w and A2-A1-w. Inducedness distinguishes their
supports from each other and from A,B. Transitivity moves this four-support
configuration to every vertex.

## Public reusable incidence API

`ThetaTwoCoverage.incidence_reverse` has the type:

    {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hvt : ∀ x y, ∃ g : G ≃g G, g x=y) {v w : V}
    (h : ∀ C : (cycleGraph 12).Copy G, v∈Set.range C → w∈Set.range C) :
    ∀ C : (cycleGraph 12).Copy G, w∈Set.range C → v∈Set.range C

It requires no decidable adjacency, cubic hypothesis, or girth hypothesis.
The supporting `copiesAt`, `mem_copiesAt`, and `copiesAt_card_eq` API is public.
The public local helpers `turnSupport_map`, `neighborFinset_of_three`, and
`common_neighbor_of_missing_turn` were exposed for the parallel theta3 port.
That agent has been notified of the exact signatures and rebuilt olean.

## Kernel and statement checks

- Lean4.33.1, Mathlib0df444a360eaa60ab8c11dca51a86af692955474,
  Formal Conjectures9097e2f90e66d2f6244209cb1c07f7120d17ec53.
- Both original modules compiled; the final coverage API and four-support module
  also compiled with `-DwarningAsError=true`.
- The 501-line standalone `ThetaTwoPublic.lean` imports only Mathlib. Its exact
  helper extraction and module concatenation are recorded in
  `bundle_theta_two.py` and `BUNDLE-MANIFEST.json`.
- Fresh isolated strict compilation of that bundle passed in8.429s.
- The independent expanded public-type audit passed in6.703s. It expands the
  original clean-theta definition and all four-support inequalities in its
  own examples, and checks the incidence lemma without extra typeclasses.
- All ten printed axiom reports contain only propext, Classical.choice,
  and Quot.sound.
- The actual current-client lexical scanner accepted the standalone source:
  no banned tokens, hash commands, unapproved attributes, or unsafe options.
- Replay receipt: `THETA-TWO-REPLAY.json`. Scanner receipt: `SOURCE-AUDIT.json`.
  Consolidated receipt: `VERIFICATION.json`.
- Standalone SHA256:
  `2266e6980b725ef92a8476ee5b5a2abaf4189297d6b8d4c54bbfdcd6880b353b`.

## Short local diagnostic and remaining gap

The new turn coverage supplies a third C12 through the two long-arm neighbors
at a theta2 branch. With prefix lengths k,m on the long arms, the clean local
patch is a K4 subdivision with edges

    (uv,up,vp,uq,vq,pq) = (2,k,10-k,m,10-m,12-k-m).

The three smallest residuals already avoid a local C16/C32 contradiction:

| k,m | Vertices | Complete simple-cycle spectrum | C12 pair overlaps |
| --- | ---: | --- | --- |
|1,1|30|12 three times;20;22 twice;28|1,1,2|
|1,2|29|12 three times;20 twice;22;26|1,2,2|
|2,2|28|12 three times;20 three times;24|2,2,2|

`diagnostic_k4.py` enumerates every simple cycle and retains complete edge lists
and cycle lists in `K4-DIAGNOSTIC.json`. All three graphs have maximum degree
three and girth twelve, but only four vertices have degree three; all other
vertices have degree two. None is cubic or vertex-transitive. These diagnostics
show only that covering one missing branch turn is insufficient locally.

The unresolved next step is to exploit the now-proved coverage at every vertex
(or the stronger four-support property) to force C16/C32 or to reduce to a
separately solved global family. No finite vertex-transitive counterexample,
full theta2 closure, publication, lease mutation, or new goal is asserted here.
