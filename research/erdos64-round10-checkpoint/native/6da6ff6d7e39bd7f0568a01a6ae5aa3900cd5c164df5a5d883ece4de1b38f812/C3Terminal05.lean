import C3Split05
import C3Terminal05G00
import C3Terminal05G01
import C3Terminal05G02
import C3Terminal05G03
import C3Terminal05G04
import C3Terminal05G05
import CoveredEvidenceRowClosure
namespace C3Terminal05
open SimpleGraph CoveredContact OddContact
open C3Meta05

/-- All223finite leaves are positive rejections, with no next-graph menu. -/
theorem evidence : EnumerationEvidence [] edges C3Split05.prune S
    (rootContact portP center portQ) (CoveredContact.faceFunctions faces) := by
  rw [←C3Split05.faces_split]
  apply enumerationEvidence_split C3Split05.root_prune
  intro node hm
  rw [C3Split05.frontier_checked] at hm
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hm
  fin_cases j
  · exact C3Terminal05G00.evidence000
  · exact C3Terminal05G01.evidence001
  · exact C3Terminal05G01.evidence002
  · exact C3Terminal05G01.evidence003
  · exact C3Terminal05G02.evidence004
  · exact C3Terminal05G03.evidence005
  · exact C3Terminal05G03.evidence006
  · exact C3Terminal05G03.evidence007
  · exact C3Terminal05G04.evidence008
  · exact C3Terminal05G04.evidence009
  · exact C3Terminal05G04.evidence010
  · exact C3Terminal05G04.evidence011
  · exact C3Terminal05G05.evidence012
  · exact C3Terminal05G05.evidence013
  · exact C3Terminal05G05.evidence014
  · exact C3Terminal05G05.evidence015
def row : CertifiedEvidenceRow 43 where
  edges := C3Meta05.edges
  bounds := C3Meta05.bounds
  center := C3Meta05.center
  portP := C3Meta05.portP
  portQ := C3Meta05.portQ
  unused := C3Meta05.unused
  adjP := C3Meta05.adjP
  adjQ := C3Meta05.adjQ
  adjUnused := C3Meta05.adjUnused
  ports_ne := C3Meta05.ports_ne
  unusedP := C3Meta05.unusedP
  unusedQ := C3Meta05.unusedQ
  S := C3Meta05.S
  S_eq := C3Meta05.S_eq
  faces := C3Meta05.faces
  cover := C3Meta05.cover
  face_miss := C3Meta05.face_miss
  neighbors := C3Meta05.neighbors
  neighbors_valid := C3Meta05.neighbors_valid
  oracle := C3Meta05.oracle
  oracle_valid := C3Meta05.oracle_valid
  lengths := C3Meta05.lengths
  lengths_valid := C3Meta05.lengths_valid
  targets := []
  evidence := evidence

theorem closed {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (avoid : AvoidsBadWitnesses G)
    (h5 : ¬CleanThetaData G 5)
    (hturn : ∀ x v y, G.Adj x v → G.Adj v y → x≠y →
      ∃ E : (cycleGraph 12).Copy G, E 0=x ∧ E 1=v ∧ E 2=y) :
    ¬(natEdgeGraph 43 C3Targets.edges05) ⊑ G :=
  row.close avoid h5 hturn (by
    change ClosedList G []
    exact closedList_nil)

theorem forces32 {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hdeg : ∀ v, G.degree v≤3)
    (hgirth : ∀ v (q : G.Walk v v), q.IsCycle → 12≤q.length)
    (hbip : G.IsBipartite) (h16 : ¬cycleGraph 16 ⊑ G)
    (h5 : ¬CleanThetaData G 5)
    (hturn : ∀ x v y, G.Adj x v → G.Adj v y → x≠y →
      ∃ E : (cycleGraph 12).Copy G, E 0=x ∧ E 1=v ∧ E 2=y)
    (f : (natEdgeGraph 43 C3Targets.edges05).Copy G) : cycleGraph 32 ⊑ G := by
  classical
  by_contra h32
  exact closed ⟨hdeg,hgirth,hbip,h16,h32⟩ h5 hturn ⟨f⟩

#print axioms evidence
#print axioms closed
#print axioms forces32
end C3Terminal05
