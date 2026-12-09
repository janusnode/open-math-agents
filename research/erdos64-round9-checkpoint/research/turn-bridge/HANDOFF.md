# Checked turn bridge

`TurnVertexBridgeInline.lean` is the **Mathlib-only, inline-ready** artifact (11,354 bytes): generic bridge, reused normalization, and the concrete rigid K4 certificate. For a final submission paste its body after the prescribed R2 + Mathlib imports; it has no other imports. The reused dependency names are inside `R9TurnReuse`.

The key interface is:

```lean
(T : TurnVertexBridge.ThreeTurnWitness H) (f : H.Copy G)
(hdeg : ∀ v, G.degree v = 3)
(hvt : ∀ x y, ∃ g : G ≃g G, g x = y)
⊢ ∀ u v w, G.Adj u v → G.Adj v w → u ≠ w →
    ∃ C : (cycleGraph 12).Copy G, C 0 = u ∧ C 1 = v ∧ C 2 = w
```

Apply `T.full_coverage f hdeg hvt`. Under the negation of that exact ordered-coverage formula, apply `T.not_copy_of_missing hdeg hvt hmissing` to rule out `Nonempty (H.Copy G)`. `TurnVertexInterfaceAudit.lean` strictly checks both raw, unabridged target types, including the rigid K4 instantiation.

`ThreeTurnWitness H` stores a center, three ports, and three **actual** C12 copies normalized as p-center-q, p-center-r, q-center-r. A patch embedding transports those copies; cubic degree makes the three ports exhaustive; cycle reversal handles the opposite order; VT transports the resulting full local coverage to every vertex. **No girth, bipartite, or theta premise is used.** A support-membership claim without actual turn coordinates would need the old girth-based `align_two_path`; that stronger assertion is not silently assumed.

# Rigid K4 certificate

`TurnVertexBridge.RigidK4.graph` is the literal Fin22 subdivision supplied by the theta5-missing scout. Its witness has center 0 and ports 2, 4, 13. Three explicit 12-tuples define actual graph copies; `decide` checks all injection and adjacency facts in Lean. `RigidK4.rejected_when_missing` rules out its embedding in any finite cubic VT graph with missing ordered C12 coverage.

# Verification and reuse

Five modules passed strict `-DwarningAsError=true` checks, each under 9 seconds and below 6.2 GB macOS peak RSS. Every printed theorem depends only on `propext`, `Classical.choice`, and `Quot.sound`. No sorry/admit/new axiom/native_decide/unsafe occurs in the Lean source. `CHECKPOINT.json` binds sources, outputs and logs to hashes.

The normalization, three-neighbor enumeration, copy-of-consecutive-cycle construction and nat-edge graph are reused from checked Janus round6/round8 source, with source hashes in the checkpoint. Three wiki phrases were searched first. No exact bridge was found. `REPAIR-PAIRS.json` gives the small compile fixes for root's centralized wiki logging; no wiki POSTs were made.

This is a local rejection theorem and one checked patch instance, not a theta5 classification or a whole Erdős64 proof. The old same-pair K4 canonical-mate collision was not claimed: its length-four v–p arm makes the actual mate an internal vertex.
