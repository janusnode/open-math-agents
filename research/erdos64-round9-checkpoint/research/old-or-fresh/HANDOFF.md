# Checked old-or-fresh bridge

This bounded block is complete and frozen. `OldOrFreshInline.lean` combines all seven checked modules (19,730 bytes), importing only OddLeafEvidence and OddRowRoots. Every module passes strict Lean with standard axioms only.

`OldOrFresh.old_or_fresh_extension` starts from ambient cubic degree and two distinct listed old neighbors. It produces either an actual copy of the old graph plus edge `(root,c)` for an old c, or an actual Fin(n+1) fresh-star copy extending f. The old branch is retained; freshness is **proved by the case split**, never assumed.

# Exact sole degree-two source

`OldOrFresh.DegreeTwoCase.seedGraph` is the Fin30 source for incidence1-7, with center4 and old neighbors0/5. All **27** old unlisted candidates are now ruled out by kernel-valid positive certificates: 22 short/odd/C16 cycles and the five degree-four cases skipped syntactically by Python. `no_old_copies` packages them; `fresh_star_of_seed_copy G hdeg avoid f` therefore produces an actual Fin31 `freshGraph` with the edge4–30.

No unused source or fresh-cycle labels are filled to an artificial cardinality. The full Fin31 star copy is legitimate because its one new point is proved outside range f; later cycle-position labels still use the separate active-label realization API.

# Both root rows are required

`both_root_cases_cover` proves generically that an oriented cycle with K0=center and K1=anchor uses either of the other two neighbors at K11, with the opposite neighbor explicitly absent in RootExact. `fresh_star_root_cases` specializes this to:

- K0=4, K1=5, K11=0, unused30;
- K0=4, K1=5, K11=30, unused0.

ROOT-CASE-AUDIT.json checks all 27 complete face packets: both expected port groups are present and nonempty in every packet (54 groups). Selecting only one root row would not be complete.

# Bottom-up attachment points

`no_copy_of_old_and_fresh_closed`, `no_copy_of_target_transition`, and `no_copies_of_ranked_transitions` provide explicit closure scaffolds. Every closing callback must still be proved by concrete row theorems. `DegreeTwoCase.close_seed_from_fresh` is the exact attachment point once both fresh-star rows are closed. **This checkpoint does not claim that the full concrete DAG or missing-coverage case has closed.**

Receipts, data bindings, hashes, and six small Lean repair pairs are preserved in CHECKPOINT.json / MANIFEST.json / REPAIR-PAIRS.json. No jobs, leases, goals, or external mutations remain.
