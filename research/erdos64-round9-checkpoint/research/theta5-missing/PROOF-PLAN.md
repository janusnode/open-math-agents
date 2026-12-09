# Missing ordered-turn coverage, clean theta5

Scope: a finite cubic vertex-transitive bipartite graph of girth at least12,
with the original three-distinct-C12-support premise, missing ordered C12
two-path coverage, and a clean theta5. Work by contradiction to no C16/no C32.
There is no theta3 exclusion in this route.

1. `ThetaFiveMissingMatching.hasMate_of_theta_five_missing` supplies the
canonical matching. Every actual C12 alternates this matching.
2. `InitialThetaFiveGeometry.initial_three_seed_copies` (other agent's
`turn-bridge/initial-theta5/InitialThetaFiveCopy.lean`) supplies one of three
actual canonical copies, with no unproved initial enumeration premise.
3. `RowTargets.targets` contains29 literal graphs. Targets0–2 are the three
seeds,3–15 the first13 residual graphs,16–25 the next10,26–28 three graphs
with checked complete-turn witnesses. The associated JSON is an index only;
the Lean target list is authoritative.
4. Each row uses an actual three-support family at an old patch vertex.
Vertex transitivity forces a fresh support at the selected center, where
there are only one or two recorded supports. Thus no assumption of saturation
at a previously observed turn is used.
5. Orient K with K0=center,K1=mate(center),K11=other. `CycleOrientation`
checks the reversal from the support-choice helper's orientation. Both
nonmatching ports are covered; the unused third neighbor is explicitly absent.
6. Complete odd overlaps of length1/3/5 are enumerated by the checked
`OddContact` core. Matching phases come from shared-label constraints and their
checked uniqueness, not an assumed global table. Necessary filters use old
degree bounds and explicitly witnessed positive old paths. Missing path
entries would pass a filter; they never mean nonadjacency or freshness.
7. `RowData01` through `RowData25` contain actual face copies, the support
family, phase/root/path certificates, exact ordered contact streams, and
empty-tail `checkEnumeration` certificates. The first seed uses frozen
`RowPrefix12Data` and `Prefix12LeafPackets` instead. See live strict receipts.
8. Every next-map uses only active labels, with new labels n+cycle-position,
retaining gaps. No injective map on all n+12 labels or ambient-cardinality
premise is introduced. Packet N indices are relative to
`targets.drop(sourceId+1)`, so every next target strictly advances.
9. `RowInstance01` through25 instantiate the checked `CertifiedRow` actual-G
transition. The first seed transition is
`OddContact.Prefix12ActualFast.next_copy` in the other agent's build.
10. Target10 is the sole old-degree-two case. Its catalogue graph has30
vertices; row10 uses the31-vertex fresh star. The checked old-or-fresh bridge
rules out ALL27 possible old-unlisted third neighbors (22 cycle witnesses,
five degree-four witnesses), then supplies that fresh-star copy. The other
25 row source graphs equal their catalogue targets literally.
11. Close targets26–28 by their checked actual three-turn witnesses, then
close25 down to0 using suffix closure and the actual-G row transitions.
12. Combine the three seed closures with step2. This is the missing-theta5
contradiction. Existing R6 `ThetaTripleMissing.triple_missing_data` then
extends it to the whole original-triple/missing-coverage branch, without a
clean-theta premise, since it already gives clean theta5 or C32.

The direct Python DFS files are diagnostics. Their termination does not supply
any formal exhaustiveness step. The authoritative transition proof must use
the complete OddContact enumeration, necessary-prune proofs, actual root case
coverage, and checked empty-tail certificates.

`CHECKPOINT.json`, the strict receipt files, and the other agents' final
closure receipts determine which steps have been checked. This plan alone
does not claim the aggregate missing-theta5 theorem or full Erdős64 closure.
