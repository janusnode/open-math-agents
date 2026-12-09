# Checked distinct-support incidence bridge

`DistinctSupportIncidence.lean` is a standalone **Mathlib-only** helper, 6,009 bytes. It passed its first strict Lean check in 33.13 seconds (peak macOS RSS 5.88 GB), with standard axioms only. No proof fixes were needed.

`SupportFamily G x k` stores actual C12 copies indexed by `Fin k`, each through x, and an **injective support map** `i ↦ Set.range (cycles i)`. This counts distinct vertex supports, not labelled/oriented copies.

For a finite patch family `S : SupportFamily H x k`, an actual embedding `f : H.Copy G`, vertex transitivity, a selected ambient vertex v, and `known : Fin m → (cycleGraph 12).Copy G`, use:

```lean
S.patch_forces_new f hvt v known hsmall
-- hsmall : m < k
-- result:
-- ∃ C : (cycleGraph 12).Copy G,
--   v ∈ Set.range C ∧ ∀ j, Set.range C ≠ Set.range (known j)
```

The known list need not be distinct or incident with v. No cubic, girth, theta, full/missing-coverage, finite-ambient, or patch-degree premise is used. In particular, the helper permits the scout's selected degree-two patch vertices without prescribing whether their ambient third neighbor is old or fresh.

`S.map f` transports a family along a faithful embedding and preserves pairwise support distinction; `S.everywhere hvt v` transports it via an automorphism; `S.exists_new known hsmall` applies the support pigeonhole argument directly. `familyOfTriple` and `triple_everywhere` expose the original exact triple-support premise as k=3 families. For k=4, instantiate the same structure with four actual local copies; no theta2 theorem is needed.

# Reuse and limits

The copy-composition range reflection reuses checked Janus round8 source. Existing round6 `ThetaThreeSelection.support_ne_map/triple_everywhere`, current R2 `mem_transport_iff/two_supports_everywhere`, and the theta2→four-support result were located before this arbitrary-k extension. Two wiki searches and all source bindings are preserved in `CHECKPOINT.json`.

This proves fresh-support existence only. It makes no finite-search coverage or residual-closure claim. The theta5 scout reported that adding explicit bipartite pruning changes its conservative candidate counts; that does not affect this generic support theorem.
