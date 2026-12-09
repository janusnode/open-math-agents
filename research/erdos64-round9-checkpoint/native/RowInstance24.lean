import RowData24
import OddActualRow

namespace ThetaFiveMissing.RowInstance24
open SimpleGraph Function OddContact
open RowData24

def row : CertifiedRow 36 where
  edges := edges
  bounds := by decide
  center := center
  anchor := anchor
  portP := portP
  portQ := portQ
  adj_anchor := adj_anchor
  adj_portP := adj_portP
  adj_portQ := adj_portQ
  distinctAP := anchor_ne_portP
  distinctAQ := anchor_ne_portQ
  distinctPQ := ports_ne
  k := 5
  indexed := indexed
  copies := copies
  copies_indexed := copies_indexed
  links := links
  stored := stored
  shared := links_shared
  unique := phases_unique
  phase := phase
  phase_binding := phase_binding
  centerFace := centerFace
  centerPos := centerPos
  centerFace_eq := centerFace_eq
  centerMate_eq := centerMate_eq
  familyVertex := supportVertex
  family := family
  knownCount := 2
  known := known
  known_small := by decide
  known_at_center := known_at_center
  S := S
  root_supportP := root_supportP
  root_supportQ := root_supportQ
  faces_cover := faces_cover
  neighbors := neighbors
  neighbors_valid := neighbors_valid
  oracle := oracle
  oracle_valid := oracle_valid
  lengths := lengths
  lengths_valid := lengths_valid
  targets := RowTargets.targets.drop 25
  inputP := input16
  inputQ := input24
  checkedP := enumeration16_checked
  checkedQ := enumeration24_checked

theorem next_copy {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (avoid : AvoidsBadWitnesses G) (hm : ThetaThreeMatching.HasMate G)
    (hdeg : ∀ v, G.degree v=3) (hvt : ∀ x y, ∃ g : G ≃g G, g x=y)
    (f : H.Copy G) :
    ∃ (index : ℕ) (target : NextTarget), (RowTargets.targets.drop 25)[index]?=some target ∧
      (OddContact.natEdgeGraph target.vertexCount target.edges) ⊑ G :=
  row.next_copy avoid hm hdeg hvt f

#print axioms next_copy
end ThetaFiveMissing.RowInstance24
