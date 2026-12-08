The compact API is `PackedSixHybrid.lean`. The five stage files are
`Raw14SixWhole.lean`, `Raw18SixWhole.lean`, `Raw19SixWhole.lean`,
`Raw20SixWhole.lean`, and `Raw21SixWhole.lean`. Each whole file contains its
context, boundary data, opaque ground checks, exhaustive prefix checks, and
actual-G transition theorem. Only the generic API and temporary existing
input modules are imported. The final assembly can inline the API and replace
input aliases without changing the jobs; all resulting ground facts still
require fresh kernel checks.

Each prefix parent owns a `PatternContext`. Its `.c` method independently
checks exact ordered children, `.check` checks all suffix jobs, `.evidence`
supplies evidence for every mapped job tree, and `.step` combines these into
the original `RefinementEvidence`. The root still supplies exact
`SupportPlanValid`, root assignment, and face-function equalities. Every
suffix is checked by exhaustive `foldEnumeration`, then every consumed
witness is rechecked by `sixFoldLeaf` against the actual extension edges.
Unknown partial `none` values keep their original meaning.

A job is one Nat. Its low 10 bits select an overlap pattern; its next six
bits count witness IDs; the remaining bits store IDs in little-endian order
at the per-stage fixed bit width. Decoding is untrusted data processing.
The independent prefix and suffix checks establish all semantic facts.

`SIX-PATTERN-ALL5-BYTES.json` records actual source bytes and a conservative
two-character custom-name/whitespace projection. `V5-SOURCE-FREEZE.json`
binds all five whole sources, the generic API, generators, temporary
six-bit core, and toolchain pins. No Lean source in that freeze contains
single quotes, double quotes, sorry, admit, new axioms, native_decide, or unsafe.

The earlier ASCII `Raw18PackedWhole` is fully kernel checked, including its
actual-G transition, in 316.54 seconds with peak RSS 11263590400 bytes under
the old full imports and length-degree pruning. The newer six-bit stage
sources require their own separate receipts; uncompiled stages receive no
proof credit. `generate_arc_pattern.py` creates separate fresh-check targets
using rank-only input modules and arc pruning; it does not mutate the V5
six-bit sources.
