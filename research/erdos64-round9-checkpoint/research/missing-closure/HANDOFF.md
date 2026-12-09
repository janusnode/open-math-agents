# Concrete missing-coverage closure: frozen PASS

Import `MissingClosurePublic` with this directory's `build` on LEAN_PATH (see compile.py for all dependencies).

`MissingSeedClosure.missing_forces_16_or_32` proves the actual raw missing-coverage case: finite cubic vertex-transitive bipartite G, no C4/C6/C8/C10, the original three pairwise distinct C12 vertex-supports through one vertex, and failure of ordered two-path C12 coverage imply C16 or C32. No extra theta, matching, phase, transition, or terminal-rejection premise occurs. Its fully expanded type is in build/MissingClosurePublic.log.

All four modules passed strict native Lean with the standard three axioms. `ConcreteTransitions` binds all 26 actual row theorems to their strictly later catalogue suffixes. Target10 uses the checked Fin30 old-or-fresh bridge before the Fin31 fresh-star row; all 27 old-unlisted possibilities and both nonmate root ports are covered. Terminal26..28 use the already checked actual full-turn outcomes. `MissingSeedClosure` performs the concrete backwards DAG closure and exports all three initial seed NoCopies.

For staged packaging, import `MissingSeedClosure`: `incidence_suffix_closed` closes drop16; `stage2_closed_of_suffix16` propagates a closed drop16 to drop3; `seed_targets_closed_of_suffix3` propagates a closed drop3 to all targets. These are explicit semantic stage assumptions for the corresponding stage lemmas only; the final raw theorem discharges them all. `context_of_counterexample` derives HasMate from round6 normalization plus no32.

No final single-file inline or public submission was attempted in this block. Root owns packaging/checker/protocol actions. All earlier checkpoints remain immutable. No own processes remain running.
