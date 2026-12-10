# Checked C3 row05 prefix fallback

All six new modules pass strict Lean under the 7.5 GB RSS guard and 600-second
per-module bound. Maximum observed RSS is **6,695,370,752 bytes**. The four
concrete enumeration facts took 8.01, 11.44, 12.74, and 11.62 seconds; final
assembly took 8.78 seconds. Total new Lean source is **4,301 bytes**.

`C3Prefix05Assembly.lean` proves the original, closed theorem
`C3Split05.frontier_checked` with no additional premises. It imports the owner's
checked `C3Split05Data` constants and the already checked
`CoveredContact.enumerateStates_append` theorem. It does not import the failed
full-prefix proof or redefine the original graph, prune, frontier, or state data.

The complete first-six-face enumeration is split after two faces. Its checked
first frontier has three states. Three separately checked four-face continuations
produce exactly 8, 4, and 4 states. A checked list equality identifies their
ordered concatenation with the original 16-state frontier; duplicates and order
are preserved. Every finite enumeration equality is closed and proved with a
synchronous `PLift` definition using `decide +kernel`. No callback or unproved
partial-enumeration condition remains in the final theorem.

The final assembly source SHA256 is
`f0153bab1c5fe8590e2a52d0d1f219e542fda03dd131cb4e9d02c15a3d0b67b6`.
Both the intermediate full-prefix theorem and the final original-name theorem
use only `propext`, `Classical.choice`, and `Quot.sound`.

Files:

- `CHECKED-HANDOFF.json`: exact source/output/log hashes and all six receipts.
- `build/*.receipt.json`: direct bounded-check records.
- `SOURCE-DIAGNOSIS.json`: original source bindings and diagnostic work counts.
- `GENERATED-SOURCE.json`: concrete generated state data and source hashes.
- `generate_prefix.py`: deterministic untrusted source generator. Lean checks,
  rather than its Python assertions, establish the enumeration equations.

The owner's integration is a shim importing `C3Prefix05Assembly`, with this
directory's `build` on `LEAN_PATH`. Do not also import the historical
`C3Split05Boxed` or another declaration of `C3Split05.frontier_checked`.
The crowd agent owns that shim and all subsequent row05 suffix/row checks.

These are modular prefix-proof checks. No flattened whole-C3 resource claim or
full covered-case theorem is asserted. All writes by this subtask were confined
to this directory. H4 staging and earlier sources are unchanged. No compiler is
owned here.
