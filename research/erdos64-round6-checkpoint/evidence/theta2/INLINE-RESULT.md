# Reduction-compatible theta2 rich data

`ThetaTwoInline.lean` is complete and strict-kernel checked. Its only top-level
mathematical declaration is `ThetaTwoInline.theta_two_rich_data`; all seven
auxiliary definitions are local `let` values, and all supporting results are
local `have` declarations. There are no top-level helper definitions or
instances. It imports only Mathlib.

## Exact statement

Assumptions, in binder order: finite V; simple graph G with decidable adjacency;
cubic degree; vertex transitivity; bipartiteness; no C4, C6, C8, C10; and the
original theta2 data expanded literally:

    ∃ A B : (cycleGraph 12).Copy G,
      (∀ i : Fin 12, A i∈Set.range B ↔ i.val≤2) ∧
      (∀ i : Fin 12, i.val≤2 → A i=B i)

The conclusion is a conjunction:

1. Every ordered nonbacktracking two-edge path x-v-y is displayed at positions
   0,1,2 of a C12 copy.
2. Through every vertex there are four displayed C12 copies with all six
   pairwise support inequalities.

No C16 exclusion or other parent premise is added. The actual forbidden-cycle
premises give the girth bound locally inside this proof.

## Exact-type, axiom, and scope checks

Fresh isolated compilation with `-DwarningAsError=true` passed for the standalone
lemma in12.691s, then for the independent expanded type audit in6.980s.
Both printed axiom reports contain only propext, Classical.choice, Quot.sound.
Pins are Lean4.33.1, Mathlib0df444a360eaa60ab8c11dca51a86af692955474,
Formal Conjectures9097e2f90e66d2f6244209cb1c07f7120d17ec53.

The actual current-client lexical checks pass after deleting the single
`#print axioms theta_two_rich_data` audit line, as in the previous inline
packaging workflow. The only scoped options are the permitted maxHeartbeats
and maxRecDepth settings. Lexical declaration inventory confirms exactly one
top-level lemma and seven local definitions.

`bundle_theta_two_inline.py` generates the package from the frozen normal
sources. It renames helpers, converts theorem/definition commands to local
have/let declarations, removes simp attributes, uses the existing local
Nat.rec arc-builder conversion, and writes the copy equivalence as a local
structure literal. The final independent type audit checks the resulting
statement directly.

The normal `ThetaTwoCoverage.lean`, `ThetaTwoFourSupports.lean`, and
`ThetaTwoPublic.lean` files are unchanged from their frozen verification.
`INLINE-VERIFICATION.json` checks their hashes against that receipt.

## Handoff

Copy the scoped-options-and-lemma block into the reduction namespace, preserving
`open SimpleGraph Function` and `open Fin.NatCast`, and omit the standalone
import, namespace wrapper, and final audit command. All helpers remain inside
the lemma proof. The lemma can be applied as:

    theta_two_rich_data G hdeg hvt hbip h4 h6 h8 h10 htheta

Supporting theorem only: this package does not prove a dyadic cycle or close
the theta2 residual.

SHA256 of `ThetaTwoInline.lean`:
`fff5e79a574658f5fa51fd924fe186aac032d5f5ecefdd2d7ed614ea84ccfb69`.
Receipts: `THETA-TWO-INLINE-REPLAY.json`, `INLINE-SOURCE-AUDIT.json`,
`INLINE-VERIFICATION.json`.
