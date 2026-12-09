# Checked odd-contact leaf and fold backend

Import `OddFoldChecker` with `leaf/build`, parent `odd-witness/build`, and the frontier `odd-contacts/build` on LEAN_PATH. Six modules strictly pass with standard axioms only; each check takes under nine seconds. `OddLeafPortInline.lean` is a 19,010-byte combined backend importing only `OddSupportSemantics` and `OddFilteredEnumeration`.

# Ground row interface

```lean
checkEnumeration targets edges known allow prune S m faces input = some []
```

`leafEvidence_of_exact_enumeration_mem` turns that exact empty-tail equality and membership in the complete filtered enumeration into evidence for the corresponding extension graph. The underlying `foldStates` / `foldFilteredEnumeration` theorems accept **any** leaf predicate and a separately proved sound leaf callback.

`NextTarget` has `vertexCount` and `edges`. `LeafEvidence es targets sameSupport` has three outcomes: a support-equality proposition, a valid basic rejection witness, or a valid map into an indexed target graph. `next_of_leafEvidence R avoid hsame evidence` returns an actual indexed target copy. `false_of_leafEvidence` additionally takes an explicit `ClosesTargets` proof. The final bottom-up proof must discharge these callbacks; the backend does not hide a stage premise.

`AvoidsBadWitnesses` includes only degree≤3, girth≥12, bipartiteness, no C16 and no C32. There is **no theta3/5 rejection**. Full-turn leaves are ordinary NextMapValid maps into the already checked forbidden models. Theta2 handling remains optional and is not asserted by this parser.

# Encoding

The inherited 64-digit alphabet is `0-9A-Za-z-_`. Leaf tags are D (center + four neighbors), S/O/C (length + cycle labels), N (target index + target.vertexCount codes), and K (known-support index). K checks equality of `Finset.univ.image newLabels` and the indexed known list's `toFinset`. Exact type: `KnownCodeSupport known labels := ∃index c, known[index]?=some c ∧ image labels=c.toFinset`; `KnownCodeSupport.exists_mem` gives a list-membership form.

Kernel fixtures check K0, D01234, C16, N047, absence of a T3 rejection, and rejection of leftover stream characters. The checked semantic callback uses the parent's `range_eq_of_code_support_eq` and active-label realization, with no unused-label injection premise.

# Scope

This freezes the generic checker/fold layer, not the actual row data or seed closure. Complete ground streams and target-forbiddance callbacks must still be checked before claiming a whole theorem. Source provenance, hashes and two small repair pairs are in CHECKPOINT.json, INLINE-MANIFEST.json and REPAIR-PAIRS.json.
