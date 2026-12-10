# A conditional 30-vertex theorem, checked in Lean 4.33.1

This source bundle proves `CoveredThetaThree.retained_false_true_forces_C32` for exactly `ThetaThreeCore.k4NextGraph false true`. It also exposes the weaker raw theorem `source_forces_C32` for the literal 30-vertex graph.

The raw assumptions are finite ambient graph, degree at most 3, girth at least 12, bipartite, no 16-cycle, no clean 5-edge overlap of 12-cycles, and coverage of every ordered two-edge path by a 12-cycle. An injective graph copy of the explicit 30-vertex source forces a 32-cycle. No matching, vertex-transitivity, theta3 exclusion, freshness assumption, or unproved descendant callback appears in that theorem. The copy need not be induced, and the ambient graph need not have 30 vertices.

This is one conditional retained model. It does not prove that an arbitrary clean theta3 yields this model, and it does not solve Erdős 64. The full source closure exceeds the site's 512 KiB plaintext limit; this is a native source bundle, with no submission-eligibility claim.

All finite equalities are checked by Lean's kernel. Closed large equalities use PLift boxes and `decide +kernel`, with ordinary checked projection theorems. There are no new axioms, unsafe declarations, native_decide proofs, or trust-setting overrides. The exported theorem depends only on propext, Classical.choice and Quot.sound; see EXACT-STATEMENTS-AND-AXIOMS.txt.

The sources include reused theory and explicit attribution, including Cameron-Lyons' graph toolkit from PR 228811, and previously checked Janus round 6/9 theory. Preserve those attribution comments.

To rebuild, use Lean 4.33.1 and the mathlib checkout/cache whose commit is recorded in RUNTIME.json. Put this bundle's `build` directory first in LEAN_PATH and retain mathlib's package paths; compile sources serially in build-order.json with `lean -DwarningAsError=true -R sources -o build/MODULE.olean sources/MODULE.lean`. The original bounded serial driver used 600 seconds and 13.5 GB per module. All source hashes are in SOURCE-MANIFEST.json. Original source/receipt/object/log bindings are preserved as audit metadata; absolute paths there describe the original workspace.
