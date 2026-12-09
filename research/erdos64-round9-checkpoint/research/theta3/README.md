# Checked saturated theta3 K4 transition

This directory contains a complete kernel-checked **intermediate graph transition**.
It does not close the remaining theta3/theta5 obligation or Erdős64.

`ThetaThreeCore.k4_covered_four_transition` assumes a finite cubic bipartite
simple graph with no C4/C6/C8/C10/C16, full ordered two-path C12 coverage,
no clean theta5, and an actual copy of the22-vertex saturated K4 subdivision
with arm lengths `(uv,up,vp,uq,vq,pq)=(3,6,3,3,6,3)`.
It concludes an actual C32 or an actual copy of one of four explicit30/31-vertex
next graphs. No no-theta3, induced-copy, fresh-neighbor, oracle, certificate,
or pre-proved closure premise is imposed on the graph theorem.

The fully expanded statement is independently checked in
[K4StatementAudit.lean](K4StatementAudit.lean).
The main modular theorem is in
[K4CoveredTransition.lean](K4CoveredTransition.lean), line24.
The four resulting models remain **unclosed**. The initial classification from
an arbitrary clean theta3 to this saturated K4 or other seed models also
remains **unproved** here.

## Standalone source and verification

[K4FourTransitionPublic.lean](K4FourTransitionPublic.lean) imports Mathlib only.
Its133490 raw bytes have SHA256
`eaca20f4d1b8cd5dcfb59019bfb8aa0df8aedeb79d364f443597cc9b32215f7d`.
A fresh strict compile passed in46.78 seconds with6.81GB recorded peak RSS.
The final theorem and generalized resolver use only `propext`,
`Classical.choice`, and `Quot.sound`.

All eight modular inputs also have source/output/log-bound strict-pass
receipts under `build/`. `FINAL-HANDOFF.json`, `CHECKED-MODULES.json`,
`SOURCE-MANIFEST.json`, and `TRUST-AUDIT.json` distinguish checked proofs
from generated diagnostics.

Pins: Lean4.33.1; Mathlib0df444a360eaa60ab8c11dca51a86af692955474;
FormalConjectures9097e2f90e66d2f6244209cb1c07f7120d17ec53.
All proof processes had a600-second wall limit.

For a local rebuild, run `python3 compile.py K4FourTransitionPublic`.
For a different machine, use the equivalent portable driver:

```sh
OMA_FORMAL_ROOT=/path/to/formal-conjectures OMA_LEAN=/path/to/lean python3 replay.py K4FourTransitionPublic
```

Use the pinned Mathlib dependency checkout/cache. `bundle_public.py` recreates
exact standalone bytes from the hash-matching strictly checked modular inputs.
No upstream proof-file acceptance or site credit is claimed for this new
intermediate theorem.

## Method and attribution

The graph/path toolkit and first/last-contact certificate method derive from
**Cameron-Lyons**, [PR228811](https://github.com/lefttosolve2/open-math-agents/pull/228811),
downloaded source SHA256
`ead6c11f2fa984da0000e0daf663c69e37be253d09db364b33a789827ad50c68`.
Every reused statement in these modules was independently kernel-checked;
no claim depends on importing the pending external proof.

The new `GoodG` omits both theta exclusions and turn coverage. `ModelSpec`
explicitly enables theta3/theta5 certificate tags, and the resolver requires
an exclusion only for an enabled tag. The new continuation form additionally
handles coincident first/last contacts and one-edge endpoint arcs. Those
cases are checked with explicit positive pair certificates instead of the
original specialized margin/four-neighbor argument.

At old degree2 vertex1,22 positive old-path certificates show every ambient
third neighbor is outside the entire K4 copy; the actual maximum certified
path length from1 is6. Cubicity therefore gives an injective23-vertex star
extension, and full turn coverage supplies an actual C12 through0–1–22.
The predecessor at0 must be11 or19. Reorienting the new C12 makes the
first/last-hit resolver classify the two possible optional final old hits.
The only nontrivial pair certificates reject actual theta5 witnesses;
theta3 is allowed throughout.

## Canonical labels and four models

The original C12 faces are `A=[0,1,...,11]` and
`B=[0,1,2,3,12,13,14,15,16,17,18,19]`.
The path `6–20–21–17` completes the22-vertex K4.
The23-vertex star adds edge `1–22`.

Each next graph retains every star edge and adds a fresh path beginning
at22. In `k4NextGraph branch hit`:

| branch | hit | Added path endpoint | Added path length | Vertices |
| --- | --- | ---: | ---: | ---: |
| false | false | 11 | 9 | 31 |
| false | true | 10 | 8 | 30 |
| true | false | 19 | 9 | 31 |
| true | true | 18 | 8 | 30 |

Internal vertices are23 upward in path order. The labels are exactly those
in the retained bounded diagnostic, whose leaves0/1/2/3 correspond to
`(true,false)/(true,true)/(false,false)/(false,true)`.

`K4-EXTENSION-SCOUT.json` records an untrusted Python diagnostic with24 nodes,
23060 candidate patterns and four surviving leaves. Its spectra and survivor
counts are diagnostic, not additional Lean theorems. The actual graph
transition is proved separately by the finite ModelSpec checks and generic
soundness theorem. No next-model exclusion or growing search loop was run.

`REPAIR-PAIRS.json` records actual local elaboration repairs and the original
margin-checker limitation. Root owns any public wiki POST. No network mutation,
lease mutation, PR change, or immutable round7/8 source edit was performed here.
