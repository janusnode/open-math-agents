# Checked OddContact witness port

The requested port is complete and frozen. Import `OddSupportSemantics` with this directory's `build` and the frontier `odd-contacts/build` on LEAN_PATH. `OddWitnessPortInline.lean` combines the core in 17,587 bytes and imports **only OddNatAdapter**. No R8GenericTheory or theta-exclusion context is imported.

All seven modules strictly pass in under eight seconds each, standard axioms only. `OddWitnessInterfaceAudit` verifies compatibility with the scout's standalone graph constructor and a gapped-label example: labels0,2,…,12 form a valid C12 while label1 is inactive.

# Main interfaces

`OddContact.actual_extension_realization oldEdges hb f E hc` returns an `EdgeRealization` on `oldEdges ++ cycleEdges12 (cycleLabel contact)`, plus equalities for every old Fin n label and each actual new-cycle position. `hb` requires bounds/nonloops only for listed old edges. Injectivity is required only on active edge labels, with no unused-label/cardinality premise.

`CycleValid`, `cycleCopy`, `contains16_of_valid`, `contains32_of_valid`, degree-four, short-cycle and odd-cycle semantics preserve their R8 types. `NextMapValid` / `nextPatchCopy` preserve the checked compact-target embedding interface. `ThetaValid` has raw actual `CleanThetaData` semantics; it never rejects theta3 or theta5.

`range_eq_of_code_support_eq` transports equality of finite label-image supports into equality of actual ranges. `code_support_ne_of_range_ne` gives its contrapositive. `EdgeRealization.cycleCopy_range_eq_of_support_eq` accepts ordinary list `toFinset` equality; `cycleCodeSupport_eq_toFinset` links index-image and list support representations.

Source attribution and hashes are in CHECKPOINT.json / INLINE-MANIFEST.json. Later leaf integration lives separately in `leaf/`; this core remains unchanged.
