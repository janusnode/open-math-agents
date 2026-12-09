# Exact remaining frontier and route audit

Static local audit, 9 December 2026. No new Lean compilation, search batch,
network mutation, or proof claim. All writes are in this audit directory.
`EXACT-TYPES.json` preserves literal extracted definitions, line numbers,
and source hashes; `SOURCE-MANIFEST.json` binds the main evidence files.

## Current statement check

The retained [round8 R2 reduction](../../erdos64-round8/submission/reductions/Erdos64.erdos_64.R4.H2.R1.H1.R1.H2.R1.H2.R2.lean)
has these hypotheses:

| Current name | Line | Exact role | Remaining? |
| --- | ---: | --- | --- |
| H1 | 3151 | Unique C12 vertex-support case | Retained proof exists |
| H2 | 3165 | Pure theta2, full ordered two-path coverage, no theta3/5, implies C32 | Exact round8 proof checked by root |
| H3 | 3185 | Original global premises, original triple, failure of UniqueTwo, and theta3 OR theta5, imply a dyadic cycle | Yes |
| H4 | 3229 | UniqueTwo plus triple-support case, implies C32 | Retained proof exists |

Thus “theta3/theta5 H1/H3” is not the current name mapping. The historical
[round5 H3.R1 reduction](../../erdos64-round5/submission/reductions/Erdos64.erdos_64.R4.H2.R1.H1.R1.H2.R1.H2.R2.H3.R1.lean)
instead had H1/H2/H3 = theta2/theta3/theta5, at lines1588/1627/1666.
Those historical cases retain the original global prefix and replace failure
of UniqueTwo by their individual clean witness; current H3 also retains
failure of UniqueTwo explicitly.

Current H3 quantifies over Type0 finite decidable simple graphs and retains:
connectedness, no bridges, cubic degree, vertex transitivity, bipartiteness,
odd-cycle exclusions, no C4/6/8/10, C12, no C16, C12 coverage of vertices,
the complete external-collar premise, the five-prefix overlap premise,
even order at least126, order neither a power of two nor twice a prime,
the stated centralizer-transitive involution exclusion, three distinct
C12 supports through a vertex, and failure of UniqueTwo. Its final premise
is the expanded clean theta3/theta5 disjunction. The conclusion is
`∃ k, 2 ≤ k ∧ cycleGraph (2^k) ⊑ G`, not specifically C32.

The clean witness specifies exact common vertices and aligned equality.
It does not assert that the two-cycle union is an induced subgraph.
No full ordered-turn coverage or absence of theta2/3/5 is available in H3.

## Existing normalization check

[ThetaTripleMissing.triple_missing_data](../../erdos64-round6/theta3/ThetaTripleMissing.lean),
line115, already proves, with only cubicity, transitivity, bipartiteness,
no C4/6/8/10, the original triple, and missing ordered-turn coverage:

`CleanTheta5 OR C32`.

Its reduction-compatible source is
[ThetaTripleMissingInline.lean](../../erdos64-round6/theta3/ThetaTripleMissingInline.lean),
line10; checked type/replay evidence is
[TRIPLE-RESULT.md](../../erdos64-round6/theta3/TRIPLE-RESULT.md) and
[TRIPLE-REPLAY.json](../../erdos64-round6/theta3/TRIPLE-REPLAY.json).
The earlier theta3-specific uncovered-turn theorem is strictly subsumed
for this normalization. Re-proving it offers no new frontier progress.

Consequently one useful three-regime view of H3 is:

1. Full ordered-turn coverage, theta3, no theta5.
2. Full ordered-turn coverage, theta5, with theta3 allowed.
3. Missing ordered-turn coverage, theta5, with the checked canonical-matching
   mechanism available from the triple.

The missing-turn theorem does not eliminate regime3; its theta5 alternative
is already present there. A theta3-to-theta5-or-C32 theorem would be real
progress on regime1 but would not alone close current H3.

## Previous negative diagnostics check

The [theta5 scout](../../erdos64-round5/theta5-scout/checkpoint/REPORT.md)
already retained five explicit local residual graphs. All avoid C16/C32
and theta2/theta3, are bipartite of maximum degree3, and have degree2
vertices. They include the rigid K4 patch with opposite lengths5,5 and
remaining lengths1,1,6,6; a same-pair residual; missing-pair prefixes1,1
and1,5; and a33-vertex repeated missing-pair example realizing all three
pair types at its distinguished branch. These are Python-checked partial
graphs, not cubic vertex-transitive counterexamples or Lean classifications.
Do not re-run a one-additional-cycle argument assuming the rigid K4 patch
is the sole residual.

The earlier theta3 scout's counting proposal is historical. Its checked
matching/triple endgame is the completed normalization above. Fully covered
theta3 was explicitly left open. The accepted Cayley(5,5,5)/(5,5,6)/(5,6,6)
theorems apply under their exact group presentations; no theorem found here
identifies every theta5 graph with one of those presentations.

## Round7/8 reuse check

The generic parity and valid-path/rank arguments are useful unchanged in
substance:

- [ParityPrune.lean](../../erdos64-round8/theory/optimization/ParityPrune.lean),
  lines14/57: necessary parity and arc conditions for an actual contact.
- [FastCompatible.lean](../../erdos64-round8/theory/optimization/FastCompatible.lean)
  and [SupportBitsCompatible.lean](../../erdos64-round8/theory/optimization/SupportBitsCompatible.lean):
  proved replacement of compatibility evaluation.
- [CandidateParity.lean](../../erdos64-round8/theory/optimization/CandidateParity.lean),
  lines30/109: candidate filter necessity and equality of folds.
- [DerivedRankHop.lean](../../erdos64-round8/assembly/final-candidate-parity-all/inputs-original/DerivedRankHop.lean),
  lines40/44: adjacency-checked descending ranks give a valid oracle and
  exact positive length summary. Missing ranks remain unknown.
- [WitnessCache.lean](../../erdos64-round8/theory/optimization/WitnessCache.lean):
  witness validity on required edges transports monotonically.

However, [FullTurnContactIntervals.lean](../../erdos64-round8/theory/lean/FullTurnContactIntervals.lean)
line6 fixes lengths1,2,6; its completeness theorem assumes no theta3/5.
[FullTurnWitnessParser.lean](../../erdos64-round8/theory/lean/FullTurnWitnessParser.lean)
lines15–29 rejects theta3/5 using those exact exclusions. The22 concrete
patches, seed classification, witness IDs, and ascending closure order
certify that specialized problem, not the remaining H3.

For regime1, the sound overlap alphabet must allow1,2,3,6:1153 total
oriented patterns and32 rooted candidates, compared with865/24 currently.
For theta5 with theta3 allowed, all1,2,3,5,6 must remain:1441/44.
These are direct counts from the definitions, not new enumeration results.
Existing six-bit label/witness encodings require new data below64 labels;
larger new models require a wider encoding. No old witness stream can be
retained merely by changing the alphabet.

## Independent PR228811 engine check

The exact downloaded [Cameron-Lyons source](../crowd/pr-228811-source.lean)
is290196 bytes, SHA256
`ead6c11f2fa984da0000e0daf663c69e37be253d09db364b33a789827ad50c68`,
Git blob4cad5b3a47f39cf490653f8ad893262f9b3856ff, PR head
077101d55b7ea91089e35f9e65245dc3d82569b5. It is pending and has not been
independently compiled in this audit. Its proof bodies are source evidence,
not usable checked facts yet. Preserve Cameron-Lyons attribution in any reuse.

Its `ModelSpec` (line505) and `resolve_model_extension` (line1237) avoid the
R8 overlap alphabet. They certify arbitrary finite edge models through
parity/short-path filters and the first and last old contacts of a new C12.
This can compress many middle-contact assignments into one pair certificate.
The generic first/last-hit idea is a promising alternative to re-emitting
the R8 full contact tree.

There are important exact restrictions. `GoodG` (line40) includes both
no-theta hypotheses; `PairCert.theta3/5` are discharged by them at
lines1542–1554. To use regime1, remove/parameterize the theta3 rejection;
for a broad theta5 target, both theta arms need replacement or a justified
continuation. `ModelSpec` also needs genuine proofs of a partition into
forbidden/target/three-root/two-optional vertices, with optional hits forced
to C12 indices3 and11. That is geometric input, not supplied by the checker.

The preceding `theta2_turn_structure` (line1810), `TurnData` (line2327),
`EF_disjoint` (line2529), and16-case `main_H2` (line5087) are specialized to
clean theta2 and use the no-theta3/5 exclusions. They do not generalize by
replacing the numeral2 with3 or5. The three ModelSpecs at3901/4091/4279
are endpoint models after this geometry; they replace the specialized
22-case H2 closure, not a general theta3/5 catalogue.

Recommendation: after a fresh check of the exact downloaded source, extract
the graph/path/first-and-last-hit engine with explicit forbidden-pattern
callbacks. Reuse the geometric method, while proving new geometry and
regenerating certificates for the remaining case. Do not replace the already
checked H2 artifact merely to obtain a shorter source during this route audit.

## Concrete next step and stopping boundary

Start with regime1 and the exact20-vertex theta3 seed:

`A=[0,1,2,3,4,5,6,7,8,9,10,11]`

`B=[0,1,2,3,12,13,14,15,16,17,18,19]`.

Full coverage supplies the missing branch turn `(11,0,19)`. Use allowed
overlaps1,2,3,6, and reject only justified degree/short/odd/C16/C32/theta5
witnesses. This is a proposed bounded diagnostic, not a proved theorem.

One immediate saturation risk can be checked by hand: the K4 subdivision
`(uv,up,vp,uq,vq,pq)=(3,6,3,3,6,3)` has22 vertices. Its four triangles
and all-short quadrilateral have length12; the other two quadrilaterals
have length18. C12 overlaps have lengths3 or6; every pair of incident
arms at each old degree3 branch lies on a C12. It thus supplies a local
theta3/no-theta5 residual where a search demanding only missing turns at
old degree3 vertices already stalls. It is not cubic or vertex-transitive.
This paragraph is a hand-derived diagnostic, not a new kernel check.

Its diameter is9. At the first degree2 extension, the ambient third neighbor
cannot be an old vertex: the added edge and an old shortest path would give
a cycle of length at most10. That gives a concrete23-vertex starting model
for a new-neighbor/ModelSpec experiment. For later patches, the third
neighbor must again be allowed anywhere old or fresh unless a fresh-neighbor
lemma is actually proved. This boundary was already explicitly recorded in
the round6 [SCOUT-REPORT](../../erdos64-round6/full-turns/SCOUT-REPORT.txt).

Authorize only a small diagnostic and exact engine replay first. If this
regime closes to a finite acyclic model catalogue, port that catalogue with
the generic valid-rank/parity/first-last-hit proofs. If old turns saturate
and the degree2 extension grows without a decreasing catalogue measure,
report that obstruction before compiling large certificate batches.
The missing-turn theta5 regime will still need a distinct global matching,
transitivity, or first-return argument; full coverage must not be added to
that original remaining case by assumption.
