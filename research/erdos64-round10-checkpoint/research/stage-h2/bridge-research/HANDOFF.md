# Covered-theta3 bridge checkpoint

All three new modules pass strict native Lean with only `propext`, `Classical.choice`, and `Quot.sound`. The source hashes, resources, and theorem summary are bound by `RESULT.json`.

- `ThetaThreeSeed20.lean`: 4489 bytes; SHA-256 `69ad2f121d0ab5506155946aaa5ba6321a5274f7c918cbff30fc7111386ac6c5`; 10.895 seconds, 6.29GB RSS. The literal aligned clean-theta3 witnesses give a copy of their exact 20-vertex union, without any ambient assumptions.
- `ThetaThreeFreshPorts.lean`: 6909 bytes; SHA-256 `1786fb77c850ca9227076acf67f1327d89f89b20a2188afa78178ef538a119c4`; 7.952 seconds, 5.88GB RSS. Cubic degree and girth twelve force a fresh third neighbor at each internal shared-path vertex 1 and 2. Bipartiteness separates the ports. The raw wrapper assumes only cubic degree, bipartiteness, and no C4/C6/C8/C10. `OldOrFresh.freshStarCopy` realizes the two dangling edges `(1,20),(2,21)`.
- `ThetaThreePortStatementAudit.lean`: 1035 bytes; SHA-256 `0b390af7e638800cd6590fadd1e64a95a99440c1021f0f6fe74e79c577ae0e28`; 7.443 seconds, 5.85GB RSS. Both constructions accept the actual named `ThetaThreeCore.CleanTheta G 3` definition.

No vertex transitivity, matching, no C16, no C32, theta5 exclusion, full turn coverage, ambient callback, or K4-copy premise occurs in the new raw result. The 22-vertex output has two dangling vertices; it is **not** the saturated K4 graph, whose extra path is `6–20–21–17`.

The canonical covered-theta3 H1 still has an unproved normalization gap. Its complete retained premises do not supply the `f : k4Graph.Copy G` assumed by all existing R9 K4 transition lemmas. The weaker no-C32-counterexample routing statement into K4 has not been found either. Exact comparison is in `../normalization-audit/CANONICAL-THETA3-TO-K4-AUDIT.json`.

An untrusted, bounded diagnostic for a first new C12 through ports 11–0–19 of the 20-seed leaves 11 labelled finite models (7 weighted subdivision shapes), including two K4 relabellings. It does not prove Lean exhaustion, refute a global normalization theorem, or satisfy the ambient full-turn/vertex-transitivity assumptions by itself.

The original H2 proof candidate remains byte-identical at SHA-256 `6c69ccf304593beb49f14f9786be36c188e82e2598e5cee68416516c38b82458`, awaiting root's official check. No owned compiler or remote write remains. `REPAIR-PAIRS.json` binds one verified Fin-coordinate/omega repair to the exact failed and passing sources. Root owns any publication and wiki records.
