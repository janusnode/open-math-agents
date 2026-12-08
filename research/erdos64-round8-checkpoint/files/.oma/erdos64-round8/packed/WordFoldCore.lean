import PackedWordLeaf
import FastCycleBits
import EdgeBitCache
import ArcPruneLiteral
namespace FullTurnCertificate
open SimpleGraph
def wordFoldLeaf {n : ℕ} (pool : List (List ℕ)) (targets : List NextTarget)
    (edges : List (ℕ×ℕ)) (state : PartialState (Fin n)) : List ℕ → Option (List ℕ) :=
  let es := extensionEdges edges (cycleLabel state.2)
  packedLeaf (fastWitnessValidBits (bitAdj (graphBits es)) es) pool targets es
theorem wordFoldLeaf_sound {n : ℕ} {pool : List (List ℕ)} {targets : List NextTarget}
    {edges : List (ℕ×ℕ)} {state : PartialState (Fin n)} {input rest : List ℕ}
    (h : wordFoldLeaf pool targets edges state input=some rest) :
    LeafEvidence (extensionEdges edges (cycleLabel state.2)) targets :=
  packedLeaf_sound (fun _ hv => fastWitnessValidBits_sound (fun _ _ he => bitAdj_sound he) hv) h
theorem rawPatch_transition_of_word {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (avoid : AvoidsWitnesses G) (cover : FullTurnCoverage G)
    (p : RawPatchData) (hp : PatchPositive p)
    (oracle : Fin p.target.vertexCount → Fin p.target.vertexCount → Option (List (Fin p.target.vertexCount)))
    (lengths : Fin p.target.vertexCount → Fin p.target.vertexCount → Option ℕ)
    (ho : OracleValid (natEdgeGraph p.target.vertexCount p.target.edges) oracle)
    (hl : LengthSummaryValid oracle lengths)
    (targets : List NextTarget) (pool : List (List ℕ)) (ids : List ℕ)
    (checked : foldEnumeration (wordFoldLeaf pool targets p.target.edges)
      (literalArcPrune lengths) (assignmentSupport (patchRootAssignment p hp))
      (patchRootAssignment p hp) (patchFaceFunctions p hp) ids=some [])
    (f : (natEdgeGraph p.target.vertexCount p.target.edges).Copy G) :
    ∃index : ℕ,∃target : NextTarget,targets[index]?=some target ∧
      (natEdgeGraph target.vertexCount target.edges) ⊑ G :=
  rawPatch_transition_of_literalArcFolded avoid cover p hp oracle lengths ho hl
    targets (wordFoldLeaf pool targets p.target.edges)
    (fun _ _ _ h => wordFoldLeaf_sound h) ids [] checked f
#print axioms wordFoldLeaf_sound
#print axioms rawPatch_transition_of_word
end FullTurnCertificate
