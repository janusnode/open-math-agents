# Checked initial theta5 classification

The requested ambient-to-seed theorem is complete. `InitialThetaFiveCopy.lean` exports `initial_three_seed_copies`: finite cubic VT + girth≥12 + missing ordered C12 coverage + clean theta5 + the **original triple-support premise** imply an actual graph copy of one of:

- `ThetaFiveMissing.InitialPatches.Prefix12.graph` (Fin26), weights `(7,1,4,2,5,9)`;
- `Prefix14.graph` (Fin24), weights `(7,1,4,4,3,7)`;
- `Prefix32.graph` (Fin24), weights `(7,3,2,2,5,7)`.

The weight order is `(uv,up,vp,uq,vq,pq)`. These are the scout's exact checked canonical graphs.

# Ready for inlining

`InitialThetaFiveInline.lean` is a **Mathlib-only single file**, 163,708 bytes, protected by the namespace `R9InitialSeedCertificate`. It strictly passed in 59.52 seconds, peak macOS RSS 7.75 GB. For final integration paste its body after the prescribed R2 + Mathlib imports. `INLINE-MANIFEST.json` binds every reused source and preserves Janus round6/round9 attribution.

The unabridged exported theorem is:

```lean
R9InitialSeedCertificate.InitialThetaFiveGeometry.raw_initial_three_seed_copies
```

It explicitly takes cubic degree, VT, girth≥12, the raw negation of ordered coverage, the raw clean theta5 data, and the raw original three-support premise. `forbidden_initial_three_seed_copies` derives girth from bipartiteness and absence of C4/C6/C8/C10. `InitialThetaFiveCompositionAudit.lean` confirms that its namespaced seed graphs are definitionally compatible with the scout's global standalone graph definitions.

# Why the classification is complete

The original triple supplies a third support through a theta5 endpoint distinct from A/B. The checked missing-coverage matching bridge puts its first edge on the common theta arm; cubic degree and symmetry normalize `D0=A1,D1=A0,D2=A11`. General pairwise intersection intervals and the checked odd-overlap lemma force exactly the three prefix pairs `(1,2)`, `(1,4)`, `(3,2)`. Reused bounded alignment proves all old/new vertex identifications. Kernel-checked finite code tables then prove injection and each edge of the actual seed copies.

No theta3 exclusion, theta5 exclusion, full-coverage premise, extra multiplicity hypothesis, or H3 five-prefix premise is used. The original triple is retained explicitly throughout.

# Checks and remaining boundary

All seven modules strictly passed, and all printed theorems use only `propext`, `Classical.choice`, and `Quot.sound`. Three small Lean repair pairs are recorded for root's centralized wiki logging. No remote writes, leases, goals, or background jobs remain.

This closes the **initial geometry gap** only. It does not prove generic DFS contact coverage or seed-to-leaf exhaustion, and it makes no whole Erdős64/H3 claim.
