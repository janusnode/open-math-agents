# Checked theta3 uncovered-turn reduction

`ThetaThreeInline.theta_three_missing_data` is now a kernel-checked,
reduction-compatible lemma. It assumes a finite cubic vertex-transitive
bipartite graph with no C4, C6, C8 or C10, the original triple-support
witness, an expanded clean theta3 witness, and failure of ordered
two-path C12 coverage. It concludes an expanded clean theta5 witness or
an actual `cycleGraph 32 ⊑ G`.

No C16 exclusion, connectivity, bridgelessness, collar, maximal-overlap
premise, order condition or automorphism exclusion is used. The fully
covered-turn theta3 case and the theta5 case remain open.

## Reduction-compatible artifact

* File: `ThetaThreeInline.lean`.
* Sole top-level declaration: `ThetaThreeInline.theta_three_missing_data`.
* All helper definitions are local `let` values; helper proofs are local
  `have` facts. The 32-vertex region is a local sum type, not a custom
  inductive declaration.
* Import: Mathlib only.
* Size:111,883 bytes.
* SHA256:`01478d8c0218fe36454ab985492e5e5b6c4556b09cd5d731e256ec21247b5713`.
* Remove only its terminal `#print axioms` command when embedding it in a
  reduction. `bundle_inline.py` records the explicit generation recipe;
  `INLINE-BUNDLE-MANIFEST.json` pins its source inputs.

The requested ordered-coverage premise is exactly

    ¬∀ u v w, G.Adj u v → G.Adj v w → u≠w →
      ∃ c : (cycleGraph 12).Copy G, c 0=u ∧ c 1=v ∧ c 2=w.

The adapter proves that this implies an uncovered neighbor pair: if every
pair had a support witness, shortest-cycle chordlessness would align it
along the requested ordered path using `align_two_path`.

## Mechanism checked in Lean

1. The theta3 branch has two shortest cycles using distinct neighbor
   pairs. A missing pair makes their common neighbor universal among C12
   supports through that vertex. Vertex transitivity moves this to every
   vertex. The finite incidence-reversal lemma from the theta2 work makes
   the universal-neighbor map reciprocal, giving a canonical matching M.
2. Every C12 alternates M. The existing shortest-C12 intersection theorem
   gives a common path of at most6 edges; its maximal endpoints force M
   edges there, so its length is odd. In the absence of theta5 it has1 or3
   edges and at most4 vertices.
3. At any M edge, two cycles using the same F edge at both endpoints would
   extend to a common five-edge path. Hence each matching-edge cell has
   at most one distinct C12 support.
4. If some F edge has a unique support, its central cycle and the triple
   witness force opposite corners at the two adjacent M edges. Otherwise
   negated uniqueness provides two distinct supports on each F edge, and
   cell uniqueness again forces the opposite corners. This selects two
   side cycles, each meeting the central cycle in exactly its attachment
   M edge. No explicit global cycle-count signature is assumed.
5. If the side cycles meet, shortest cycle arcs and their connector yield
   a C12 supported in their union. It differs from both sides, so the
   four-vertex intersection bound gives12≤4+4, a contradiction. Their
   disjointness supplies the checked clean three-face C32 construction.

## Modular API

`ThetaThreeUncovered.theta_three_missing_forces_five_or_cycle32_forbidden`
has the same graph assumptions and conclusion, with an existential
missing `TurnSupport` vertex in place of ordered-coverage failure.

`ThetaThreeUncovered.theta_three_triple_forces_full_turns_or_five_or_cycle32`
concludes full neighbor-pair coverage or theta5 or C32.

`ThetaThreeUncovered.cycle32_of_hasMate_triple_no_five` isolates the general
matching/triple C32 endgame. Its canonical-matching hypothesis is proved
from theta3 and the missing turn in the public adapter.

## Verification

* All four new modular files compiled; the key theorem axiom prints use
  only `propext`, `Classical.choice`, and `Quot.sound`.
* A fresh Mathlib-only standalone rebuild and expanded-predicate type
  audit passed: `REPLAY.json`.
* Strict fresh inline rebuild with `-DwarningAsError=true` and exact
  expanded-type audit passed: `INLINE-REPLAY.json`. The audit again lists
  only the three standard axioms.
* Both standalone and inline sources pass the actual client lexical
  scanner: `SOURCE-AUDIT.json`, `INLINE-SOURCE-AUDIT.json`. Inline audit
  finds one top-level lemma, no attributes, and no forbidden tokens.
* Pins recorded by strict replay: Lean4.33.1, Mathlib and Formal
  Conjectures commits in `INLINE-REPLAY.json`.

Only files under this theta3 work directory were written. No reduction,
frozen proof, lease or public submission was changed.
