import Prefix12ActualContacts
import Seed0PrefixPackets
/-! The first concrete actual-G transition. Both complete contact streams and
all leaf checks are kernel checked. Only targets with a strictly larger catalogue
index are permitted, making later backwards no-copy integration acyclic. -/
namespace StageH2.PrefixActual
open SimpleGraph ThetaThreeMatching OddContact
open OddContact.Prefix12Actual
open ThetaFiveMissing
private def es : List (ℕ × ℕ) := [(0,2),(0,4),(0,13),(1,9),(1,10),(1,14),(2,12),(2,18),(3,13),(3,17),(3,25),(4,5),(5,6),(6,7),(7,8),(8,9),(10,11),(11,12),(14,15),(15,16),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23),(23,24),(24,25)]

/- A Prefix12 copy in an actual counterexample forces a copy of a strictly
later catalogue target. There is no phase, finite-check, or transition premise. -/
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem next_copy {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (avoid : AvoidsBadWitnesses G) (hm : HasMate G) (hdeg : ∀ v, G.degree v=3)
    (hvt : ∀ x y, ∃ g : G ≃g G, g x=y) (f : D.Copy G) :
    ∃ (index : ℕ) (target : NextTarget), (StageH2.Targets.successors00)[index]?=some target ∧
      (OddContact.natEdgeGraph target.vertexCount target.edges) ⊑ G := by
  obtain ⟨K,contact,_,_,_,hc,hmem⟩ := contacts_exhausted hm hdeg avoid.bipartite hvt avoid.girth f
  let leaf : PartialState (Fin 26) → List Char → Option (List Char) :=
    fun state => checkLeaf (StageH2.Targets.successors00)
      (extensionEdges es (cycleLabel state.2)) [] (cycleLabel state.2)
  let Evidence : PartialState (Fin 26) → Prop := fun state =>
    LeafEvidence (extensionEdges es (cycleLabel state.2)) (StageH2.Targets.successors00)
      (KnownCodeSupport [] (cycleLabel state.2))
  have sound : ∀ state input rest, leaf state input=some rest → Evidence state := by
    intro state input rest hs
    exact leafEvidence_of_checked hs
  have evidence : Evidence (Finset.univ,contact) := by
    rcases hmem with hp | hp
    · have h9 : foldStates leaf RowPrefix12Data.expected9 StageH2.PrefixPackets.input9=some [] :=
        StageH2.PrefixPackets.leaves9_checked.down
      exact evidence_of_foldStates_mem sound h9 hp
    · have h14 : foldStates leaf RowPrefix12Data.expected14 StageH2.PrefixPackets.input14=some [] :=
        StageH2.PrefixPackets.leaves14_checked.down
      exact evidence_of_foldStates_mem sound h14 hp
  obtain ⟨R,_,_⟩ := actual_extension_realization es (by decide) f K hc
  apply next_of_leafEvidence R avoid _ evidence
  rintro ⟨index,c,hlookup,_⟩
  simp at hlookup

#print axioms next_copy
end StageH2.PrefixActual
