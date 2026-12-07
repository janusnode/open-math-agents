# Checked global missing-coverage normalization

`ThetaTripleMissingInline.triple_missing_data` proves the broader result
without a theta3 premise. It assumes a finite cubic vertex-transitive
bipartite graph with no C4, C6, C8 or C10, the original triple C12-support
witness, and failure of ordered two-path C12 coverage. Its conclusion is
an expanded clean theta5 witness or an actual C32 copy.

This is a global normalization result. It does not close full ordered
two-path coverage or theta5, and makes no claim to solve the full parent.

## Exact integration artifact

* File: `ThetaTripleMissingInline.lean`, sole top-level lemma at line 10.
* Name: `ThetaTripleMissingInline.triple_missing_data`.
* Size: 117,740 bytes.
* SHA256: `73aaaea57d12383167c73339c812219207a1016356e7b189f9cc291db6f5eb40`.
* Mathlib-only import; all helper definitions are local `let` values and
  all helper proofs are local `have` facts.
* Strip only the terminal `#print axioms triple_missing_data` command when
  embedding the lemma in a reduction.

The original triple premise is expanded in its type. Its last premise is
exactly

    ¬∀ u v w, G.Adj u v → G.Adj v w → u≠w →
      ∃ c : (cycleGraph 12).Copy G, c 0=u ∧ c 1=v ∧ c 2=w.

Its conclusion is exactly

    (∃ a b : (cycleGraph 12).Copy G,
      (∀ i : Fin 12, a i∈Set.range b ↔ i.val≤5) ∧
      (∀ i : Fin 12, i.val≤5 → a i=b i)) ∨ cycleGraph 32 ⊑ G.

The theorem needs no specified clean theta, failure of UniqueTwo, no-C16
premise, connectedness, bridge exclusion, collar, maximal-overlap premise,
order bound, or automorphism exclusion. A parent adapter may retain all
those original hypotheses unchanged.

## New mathematical bridge

Two distinct C12 supports from the triple meet at its witness vertex. The
checked intersection theorem and `align_interval` supply a clean common
path of length 1 through 6. Its first edge gives an aligned branch: the two
copies agree at positions 0 and 1, while each position 11 lies outside the
other support.

The new `hasMate_of_branch_missing` lemma uses exactly those four branch
facts. It duplicates the small matching construction under a new namespace;
no previously checked source was edited. It produces the same canonical
matching needed by the already checked
`cycle32_of_hasMate_triple_no_five` endgame. Splitting on theta5 finishes the
normalization. The ordered-coverage adapter is unchanged in substance:
full neighbor-pair support would align to every requested ordered path.

## Separate modular and standalone files

`ThetaTripleMissing.lean` contains the generic branch lemma, the extraction
from the triple, and `ThetaTripleMissing.triple_missing_data`.

`ThetaTripleMissingPublic.lean` is a Mathlib-only standalone proof bundle,
120,628 bytes, SHA256
`db29825e43f9431229de88fd731fc0f9ee54afd361c41c5e18ed19c069c4d7fd`.
Its generation normalizes three inherited deprecated `push_neg` calls to
`push Not` in the new copy so that strict warning checks pass; all frozen
input files remain unchanged. `bundle_triple.py` and
`TRIPLE-BUNDLE-MANIFEST.json` record the reproducible recipe.

## Final checks

* New modular theorem and initial inline compile passed.
* Strict fresh standalone compile, standalone expanded-type audit, inline
  compile, and inline expanded-type audit all passed with
  `-DwarningAsError=true`: `TRIPLE-REPLAY.json`.
* Both public theorem axiom audits contain only `propext`,
  `Classical.choice`, and `Quot.sound`.
* The actual client lexical scanner passed both generated sources:
  `TRIPLE-SOURCE-AUDIT.json` and `TRIPLE-INLINE-SOURCE-AUDIT.json`.
  The inline source contains one top-level lemma and no attributes.
* Lean 4.33.1, Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`, and
  Formal Conjectures `9097e2f90e66d2f6244209cb1c07f7120d17ec53` are recorded
  by fresh replay.
* All 41 pre-broadening files are byte-identical:
  `TRIPLE-FROZEN-COMPARISON.json`. Final artifact hashes are sealed in
  `TRIPLE-SEALED-HASHES.json`.

Only separate files under this theta3 work directory were created. No
frozen proof, reduction, lease or public submission was changed. No further
broadening is being pursued in this phase.
