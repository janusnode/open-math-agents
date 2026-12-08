import FullTurnFoldChecker
import FullTurnLengthCertificate
namespace FullTurnCertificate
open SimpleGraph
def sixChar (d : ℕ) : Char :=
  Char.ofNat (if d<10 then d+48 else if d<36 then d+55 else if d=62 then 45 else d+61)
def decodeSixAux : ℕ → ℕ → List Char → Option (List Char)
  | 0,_,_ => none
  | fuel+1,word,acc =>
    if word=63 then some acc
    else if 64≤word then decodeSixAux fuel (word/64) (sixChar (word%64)::acc)
    else none
def sixWord (pool : List (List ℕ)) (index : ℕ) : Option ℕ := do
  let block ← pool[index/16]?
  block[index%16]?
def sixLeaf (pool : List (List ℕ)) (targets : List NextTarget)
    (edges : List (ℕ×ℕ)) : List ℕ → Option (List ℕ)
  | [] => none
  | index::ids => do
    let word ← sixWord pool index
    let code ← decodeSixAux 64 word []
    let rest ← checkLeaf targets edges code
    if rest=[] then some ids else none
theorem sixLeaf_sound {pool : List (List ℕ)} {targets : List NextTarget}
    {edges : List (ℕ×ℕ)} {input output : List ℕ}
    (h : sixLeaf pool targets edges input=some output) : LeafEvidence edges targets := by
  cases input with
  | nil => simp [sixLeaf] at h
  | cons index ids =>
    cases hw : sixWord pool index with
    | none => simp [sixLeaf,hw] at h
    | some word =>
      cases hd : decodeSixAux 64 word [] with
      | none => simp [sixLeaf,hw,hd] at h
      | some code =>
        cases hc : checkLeaf targets edges code with
        | none => simp [sixLeaf,hw,hd,hc] at h
        | some rest => exact leafEvidence_of_checked hc
def sixFoldLeaf {n : ℕ} (pool : List (List ℕ)) (targets : List NextTarget)
    (edges : List (ℕ×ℕ)) (state : PartialState (Fin n)) : List ℕ → Option (List ℕ) :=
  sixLeaf pool targets (extensionEdges edges (cycleLabel state.2))
theorem sixFoldLeaf_sound {n : ℕ} {pool : List (List ℕ)} {targets : List NextTarget}
    {edges : List (ℕ×ℕ)} {state : PartialState (Fin n)} {input rest : List ℕ}
    (h : sixFoldLeaf pool targets edges state input=some rest) :
    LeafEvidence (extensionEdges edges (cycleLabel state.2)) targets := sixLeaf_sound h
def unpackIds : ℕ → ℕ → ℕ → List ℕ
  | 0,_,_ => []
  | count+1,bits,word => word%(2^bits)::unpackIds count bits (word.shiftRight bits)
theorem rawPatch_transition_of_six {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (avoid : AvoidsWitnesses G) (cover : FullTurnCoverage G)
    (p : RawPatchData) (hp : PatchPositive p)
    (neighbors : Fin p.target.vertexCount → Finset (Fin p.target.vertexCount))
    (oracle : Fin p.target.vertexCount → Fin p.target.vertexCount → Option (List (Fin p.target.vertexCount)))
    (lengths : Fin p.target.vertexCount → Fin p.target.vertexCount → Option ℕ)
    (hn : neighborHintsValid (natEdgeGraph p.target.vertexCount p.target.edges) neighbors)
    (ho : OracleValid (natEdgeGraph p.target.vertexCount p.target.edges) oracle)
    (hl : LengthSummaryValid oracle lengths)
    (targets : List NextTarget) (pool : List (List ℕ)) (ids : List ℕ)
    (checked : foldEnumeration (sixFoldLeaf pool targets p.target.edges)
      (lengthDegreePrune neighbors lengths) (assignmentSupport (patchRootAssignment p hp))
      (patchRootAssignment p hp) (patchFaceFunctions p hp) ids=some [])
    (f : (natEdgeGraph p.target.vertexCount p.target.edges).Copy G) :
    ∃index : ℕ,∃target : NextTarget,targets[index]?=some target ∧
      (natEdgeGraph target.vertexCount target.edges) ⊑ G :=
  rawPatch_transitionWith_of_lengthFolded avoid cover p hp neighbors oracle lengths hn ho hl
    targets (sixFoldLeaf pool targets p.target.edges)
    (fun _ _ _ h => sixFoldLeaf_sound h) ids [] checked f
#print axioms sixFoldLeaf_sound
#print axioms rawPatch_transition_of_six
end FullTurnCertificate
