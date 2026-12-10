import C3Split09
import C3Terminal09G00
import C3Terminal09G01
import C3Terminal09G02
import C3Terminal09G03
import C3Terminal09G04
import C3Terminal09G05
import CoveredEvidenceRowClosure
namespace C3Terminal09
open SimpleGraph CoveredContact OddContact
open C3Meta09

/-- All finite leaves are positive rejections, with no next-graph menu. -/
theorem evidence : EnumerationEvidence [] edges C3Split09.prune S
    (rootContact portP center portQ) (CoveredContact.faceFunctions faces) := by
  rw [←C3Split09.faces_split]
  apply enumerationEvidence_split C3Split09.root_prune
  intro node hm
  rw [C3Split09.frontier_checked] at hm
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hm
  fin_cases j
  · exact C3Terminal09G00.evidence000
  · exact C3Terminal09G00.evidence001
  · exact C3Terminal09G00.evidence002
  · exact C3Terminal09G00.evidence003
  · exact C3Terminal09G00.evidence004
  · exact C3Terminal09G00.evidence005
  · exact C3Terminal09G00.evidence006
  · exact C3Terminal09G00.evidence007
  · exact C3Terminal09G01.evidence008
  · exact C3Terminal09G01.evidence009
  · exact C3Terminal09G01.evidence010
  · exact C3Terminal09G01.evidence011
  · exact C3Terminal09G01.evidence012
  · exact C3Terminal09G01.evidence013
  · exact C3Terminal09G01.evidence014
  · exact C3Terminal09G01.evidence015
  · exact C3Terminal09G02.evidence016
  · exact C3Terminal09G02.evidence017
  · exact C3Terminal09G02.evidence018
  · exact C3Terminal09G02.evidence019
  · exact C3Terminal09G02.evidence020
  · exact C3Terminal09G02.evidence021
  · exact C3Terminal09G02.evidence022
  · exact C3Terminal09G02.evidence023
  · exact C3Terminal09G03.evidence024
  · exact C3Terminal09G03.evidence025
  · exact C3Terminal09G03.evidence026
  · exact C3Terminal09G03.evidence027
  · exact C3Terminal09G03.evidence028
  · exact C3Terminal09G03.evidence029
  · exact C3Terminal09G03.evidence030
  · exact C3Terminal09G03.evidence031
  · exact C3Terminal09G04.evidence032
  · exact C3Terminal09G04.evidence033
  · exact C3Terminal09G04.evidence034
  · exact C3Terminal09G04.evidence035
  · exact C3Terminal09G04.evidence036
  · exact C3Terminal09G04.evidence037
  · exact C3Terminal09G04.evidence038
  · exact C3Terminal09G04.evidence039
  · exact C3Terminal09G05.evidence040
  · exact C3Terminal09G05.evidence041
  · exact C3Terminal09G05.evidence042
def row : CertifiedEvidenceRow 41 where
  edges := C3Meta09.edges
  bounds := C3Meta09.bounds
  center := C3Meta09.center
  portP := C3Meta09.portP
  portQ := C3Meta09.portQ
  unused := C3Meta09.unused
  adjP := C3Meta09.adjP
  adjQ := C3Meta09.adjQ
  adjUnused := C3Meta09.adjUnused
  ports_ne := C3Meta09.ports_ne
  unusedP := C3Meta09.unusedP
  unusedQ := C3Meta09.unusedQ
  S := C3Meta09.S
  S_eq := C3Meta09.S_eq
  faces := C3Meta09.faces
  cover := C3Meta09.cover
  face_miss := C3Meta09.face_miss
  neighbors := C3Meta09.neighbors
  neighbors_valid := C3Meta09.neighbors_valid
  oracle := C3Meta09.oracle
  oracle_valid := C3Meta09.oracle_valid
  lengths := C3Meta09.lengths
  lengths_valid := C3Meta09.lengths_valid
  targets := []
  evidence := evidence

theorem closed {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (avoid : AvoidsBadWitnesses G)
    (h5 : ¬CleanThetaData G 5)
    (hturn : ∀ x v y, G.Adj x v → G.Adj v y → x≠y →
      ∃ E : (cycleGraph 12).Copy G, E 0=x ∧ E 1=v ∧ E 2=y) :
    ¬(natEdgeGraph 41 C3Targets.edges09) ⊑ G :=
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
    (f : (natEdgeGraph 41 C3Targets.edges09).Copy G) : cycleGraph 32 ⊑ G := by
  classical
  by_contra h32
  exact closed ⟨hdeg,hgirth,hbip,h16,h32⟩ h5 hturn ⟨f⟩

#print axioms evidence
#print axioms closed
#print axioms forces32
end C3Terminal09
