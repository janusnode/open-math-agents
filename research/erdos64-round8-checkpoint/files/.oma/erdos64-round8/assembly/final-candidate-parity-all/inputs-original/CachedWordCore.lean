import FastCycleBits
import PackedWordCachedSound
import WitnessCache
import EdgeBitSubset
namespace FullTurnCertificate
open SimpleGraph
def checkCachedWord (word : ℕ) : Bool :=
  if word%64=23 then true else
    match packedReject word with
    | none => false
    | some w =>
      let es := requiredEdges w
      decide (∀e∈es,e.1<64 ∧ e.2<64) &&
        fastWitnessValidBits (bitAdj (graphBits es)) es w
def checkCachedPool (pool : List (List ℕ)) : Bool :=
  pool.all (fun block => block.all checkCachedWord)
theorem packedReject_not_next {word : ℕ} {w : RejectionWitness}
    (h : packedReject word=some w) : word%64≠23 := by
  intro hn
  simp [packedReject,hn] at h
theorem cachedWord_sound {word : ℕ} {w : RejectionWitness}
    (hp : packedReject word=some w) (h : checkCachedWord word=true) :
    (∀e∈requiredEdges w,e.1<64 ∧ e.2<64) ∧ CachedWitnessSound w := by
  have hn := packedReject_not_next hp
  have hh : (∀e∈requiredEdges w,e.1<64 ∧ e.2<64) ∧
      fastWitnessValidBits (bitAdj (graphBits (requiredEdges w))) (requiredEdges w) w=true := by
    simpa only [checkCachedWord,if_neg hn,hp,Bool.and_eq_true,decide_eq_true_eq] using h
  exact ⟨hh.1,fastWitnessValidBits_sound (fun _ _ he => bitAdj_sound he) hh.2⟩
theorem cachedPool_word {pool : List (List ℕ)} {index word : ℕ}
    (hp : checkCachedPool pool=true) (hw : sixWord pool index=some word) :
    checkCachedWord word=true := by
  cases hb : pool[index/16]? with
  | none => simp [sixWord,hb] at hw
  | some block =>
    have hi : block[index%16]?=some word := by simpa [sixWord,hb] using hw
    have hblock := List.mem_of_getElem? hb
    have hword := List.mem_of_getElem? hi
    exact List.all_eq_true.mp ((List.all_eq_true.mp hp) block hblock) word hword
def cachedFoldLeaf {n : ℕ} (pool : List (List ℕ)) (targets : List NextTarget)
    (edges : List (ℕ×ℕ)) (state : PartialState (Fin n)) : List ℕ → Option (List ℕ) :=
  let es := extensionEdges edges (cycleLabel state.2)
  packedLeaf (fun w => bitsSubset (graphBits (requiredEdges w)) (graphBits es)) pool targets es
theorem cachedFoldLeaf_sound {n : ℕ} {pool : List (List ℕ)} {targets : List NextTarget}
    {edges : List (ℕ×ℕ)} {state : PartialState (Fin n)} {input rest : List ℕ}
    (hp : checkCachedPool pool=true)
    (h : cachedFoldLeaf pool targets edges state input=some rest) :
    LeafEvidence (extensionEdges edges (cycleLabel state.2)) targets := by
  apply packedLeaf_sound_of_lookup (h:=h)
  intro index word w hw hparse hbits
  obtain ⟨hb,hcached⟩ := cachedWord_sound hparse (cachedPool_word hp hw)
  exact WitnessValid_mono (fun _ _ he => edge_of_bitsSubset hb hbits he) hcached
theorem rawPatch_transition_of_cachedWord {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (avoid : AvoidsWitnesses G) (cover : FullTurnCoverage G)
    (p : RawPatchData) (hp : PatchPositive p)
    (oracle : Fin p.target.vertexCount → Fin p.target.vertexCount → Option (List (Fin p.target.vertexCount)))
    (lengths : Fin p.target.vertexCount → Fin p.target.vertexCount → Option ℕ)
    (ho : OracleValid (natEdgeGraph p.target.vertexCount p.target.edges) oracle)
    (hl : LengthSummaryValid oracle lengths)
    (targets : List NextTarget) (pool : List (List ℕ)) (ids : List ℕ)
    (hpool : checkCachedPool pool=true)
    (checked : foldEnumeration (cachedFoldLeaf pool targets p.target.edges)
      (literalArcPrune lengths) (assignmentSupport (patchRootAssignment p hp))
      (patchRootAssignment p hp) (patchFaceFunctions p hp) ids=some [])
    (f : (natEdgeGraph p.target.vertexCount p.target.edges).Copy G) :
    ∃index : ℕ,∃target : NextTarget,targets[index]?=some target ∧
      (natEdgeGraph target.vertexCount target.edges) ⊑ G :=
  rawPatch_transition_of_literalArcFolded avoid cover p hp oracle lengths ho hl
    targets (cachedFoldLeaf pool targets p.target.edges)
    (fun _ _ _ h => cachedFoldLeaf_sound hpool h) ids [] checked f
#print axioms cachedFoldLeaf_sound
#print axioms rawPatch_transition_of_cachedWord
end FullTurnCertificate
