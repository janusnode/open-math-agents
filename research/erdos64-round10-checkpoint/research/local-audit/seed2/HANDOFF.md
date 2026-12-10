# Seed2 / H4 final handoff

The final unmarked, self-contained Mathlib-only source passed strict Lean:
291.570055 seconds, peak RSS 11,298,521,088 bytes, exit 0. Its expanded raw
statement and standard three axioms are identical to the previously checked
modular H4 theorem, after removing the outer certificate namespace from the
printed name and normalizing whitespace.

The corresponding site file is copied byte for byte into the canonical staged
`proofs/Erdos64.erdos_64.R4.H2.R1.H1.R1.H2.R1.H2.R2.H3.R1.H3.R1.H4.lean`.
Official checking is pending and belongs to root's central serial queue.

- Site source: **520,731 bytes**, SHA256
  `1ae8b73a87a191f697b3cee9edb7dd2960336eeaddeec53aabb07f410a1dff22`.
- Native source: **520,648 bytes**, SHA256
  `1d6f076e975435001a76126e635b37f8c8d208dd89e029639b5ff5112fc87d96`.
- Both contain the identical proof body, SHA256
  `c2d3a8de070370479428c3b902b2748eda0a0a188a8a0e6be806281b65ecf2bb`.
- Current static lint passes. The site file has **3,557 bytes** below 512 KiB.
- Axioms: `propext`, `Classical.choice`, `Quot.sound`.

Final local files are in `fully-serialized/`:

- `proofs/...H4.lean`: site source importing the prescribed short-seed reduction.
- `Seed2FullySerializedStandalone.lean`: unmarked native source.
- `build/Seed2FullySerializedStandalone.receipt.json`: bounded strict receipt.
- `build/Seed2FullySerializedStandalone.log`: axiom audit and expanded type.
- `FINAL-STATEMENT-AND-SOURCE-AUDIT.json`: common proof-body, source, statement,
  and staged-copy bindings.
- `FLATTENED-SOURCE.json`: all 65 source and sanitized-module hashes, verified
  unchanged after the native pass.

The ten exact-successor rows use only models 2,11,12,13,14,15,22,23,24,25.
There are no global catalogue, terminal-model, or outside-NoCopy callbacks.
`EXACT-DAG-DIAGNOSTIC.json` documents all 140 leaves in 20 streams. Each stream
was reencoded against its exact immediate successor list and checked to have
an empty parser tail. The original ten row data modules, ten actual instances,
forward closure, and faithful raw theorem separately passed strict Lean.

The final source serializes 326 finite metadata proofs, 10 neighbor checks,
20 stream equalities, and 20 internal leaf checks using Type-valued PLift
 definitions. Each proof uses `decide +kernel`. Public neighbor, stream,
enumeration, actual-row, and raw theorem types are preserved; the internal leaf
projections use `.down`. No forbidden elaborator option or new axiom is used.

Earlier candidates remain immutable: the original 468,469-byte source; the
theorem-based RowGood source in `rowgood/`; metadata-only boxes in `boxed/`;
and neighbor/stream boxes in `serialized/`. The RowGood full-file resource
failure is retained exactly: 94.411288 seconds, 13,541,670,912 bytes RSS,
exit -15, source SHA256
`c25ef5624ccb54614de45e9d99ed9690159c03d9dd947a9fc1360ff248cc76db`.
Root posted that resource failure as site entry `3e26e85e7536b6552ed83fef`.

No R9 sources, Git branches, site state, or GitHub state were changed by this
child. The only root staging write was the explicitly requested byte-identical
H4 copy. No compiler is owned here. Root owns official checks and publication.
