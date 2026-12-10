# Original C3 case: all prefix equations checked

All original rows 01–09 now have the exact theorem
`C3SplitNN.frontier_checked`, with no additional assumptions. The 132 local
prefix modules pass strict Lean and use only `propext`, `Classical.choice`,
and `Quot.sound`. Maximum observed RSS is **9,879,994,368 bytes**.

| Row | Split after / total prefix faces | Exact frontier | Max RSS (GB) |
|---|---:|---:|---:|
| 01 | 3 / 4 | 78 | 7.108 |
| 02 | 3 / 4 | 78 | 7.097 |
| 03 | 3 / 4 | 78 | 7.105 |
| 04 | 3 / 4 | 44 | 7.061 |
| 05 | 2 / 6 | 16 | 6.695 |
| 06 | 4 / 7 | 151 | 9.877 |
| 07 | 4 / 7 | 151 | 9.880 |
| 08 | 6 / 7 | 43 | 8.406 |
| 09 | 6 / 7 | 43 | 8.406 |

Each proof checks its earlier frontier and every later continuation as closed
concrete equalities, then applies the checked `enumerateStates_append` identity.
A checked list equality preserves the complete original frontier order,
including multiplicity. There is no ambient callback or unproved partial
enumeration condition in the final theorem.

`ALL-PREFIX-CHECKS.json` binds every current source, output object, log, receipt,
axiom audit, and owner data source. These local sources total 153,816 bytes;
this is not the size of a complete self-contained C3 proof. Every needed
larger-cap retry used byte-identical source under the authorized 13.5 GB guard;
preferred 7.5 GB observations remain in `small-cap-observations` and receipt
history directories. No mathematical error or Lean source repair occurred.

## Integration and source preservation

Rows other than 05 are in `rowNN/`; row05 files remain in this directory.
The corresponding import is `C3PrefixNNAssembly` from that row's `build`.
The crowd owner installs canonical one-line `C3SplitNN` shims and owns suffix
checks and actual graph closure. Data-only sources were installed canonically
with identical hashes. Do not import historical full-prefix alternatives
alongside the assembly modules.

The exact old unverified split sources are preserved in each row directory as
`ORIGINAL-SPLIT-UNVERIFIED.lean.txt`, reconstructed from the unchanged data and
verified against their recorded original SHA256. The generator uses these
archives after canonical owner files become import shims.

## Reused Terminal06G00 resource check

The requested largest early terminal fragment was already checked by its owner:
**101 empty-menu leaves**, strict PASS in **33.625918 seconds**, peak
**10,310,631,424 bytes**, 13.5 GB guard. The unchanged 4,760-byte source SHA256 is
`96dddd21bc280c369d121c5e40eac429f5a67ea3975ef105e135d9398e4ac43c`.

The source, object, and log hashes were independently verified and reused;
no duplicate compiler job ran. Byte-identical source, receipt, and log copies
are in `terminal06-g00-reused/`, with `REUSED-PASS-BINDINGS.json` pointing to
the owner's verified `.olean`. Its axiom audit uses the same standard three.

This work covers only the originally retained 30-vertex descendant. It makes
no whole-C3 flattened resource or full Erdős 64 completion claim. H4 staging
was not changed. No compiler is owned here; slot 2 has been released to root.
