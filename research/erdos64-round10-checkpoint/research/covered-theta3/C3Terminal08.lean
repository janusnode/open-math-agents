import C3Split08
import C3Terminal08G00
import C3Terminal08G01
import C3Terminal08G02
import C3Terminal08G03
import C3Terminal08G04
import C3Terminal08G05
import C3Terminal08G06
import CoveredEvidenceRowClosure
namespace C3Terminal08
open SimpleGraph CoveredContact OddContact
open C3Meta08

/-- All finite leaves are positive rejections, with no next-graph menu. -/
theorem evidence : EnumerationEvidence [] edges C3Split08.prune S
    (rootContact portP center portQ) (CoveredContact.faceFunctions faces) := by
  rw [←C3Split08.faces_split]
  apply enumerationEvidence_split C3Split08.root_prune
  intro node hm
  rw [C3Split08.frontier_checked] at hm
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hm
  fin_cases j
  · exact C3Terminal08G00.evidence000
  · exact C3Terminal08G01.evidence001
  · exact C3Terminal08G01.evidence002
  · exact C3Terminal08G01.evidence003
  · exact C3Terminal08G01.evidence004
  · exact C3Terminal08G01.evidence005
  · exact C3Terminal08G01.evidence006
  · exact C3Terminal08G01.evidence007
  · exact C3Terminal08G01.evidence008
  · exact C3Terminal08G02.evidence009
  · exact C3Terminal08G02.evidence010
  · exact C3Terminal08G02.evidence011
  · exact C3Terminal08G02.evidence012
  · exact C3Terminal08G02.evidence013
  · exact C3Terminal08G02.evidence014
  · exact C3Terminal08G02.evidence015
  · exact C3Terminal08G02.evidence016
  · exact C3Terminal08G03.evidence017
  · exact C3Terminal08G03.evidence018
  · exact C3Terminal08G03.evidence019
  · exact C3Terminal08G03.evidence020
  · exact C3Terminal08G03.evidence021
  · exact C3Terminal08G03.evidence022
  · exact C3Terminal08G03.evidence023
  · exact C3Terminal08G04.evidence024
  · exact C3Terminal08G04.evidence025
  · exact C3Terminal08G04.evidence026
  · exact C3Terminal08G04.evidence027
  · exact C3Terminal08G04.evidence028
  · exact C3Terminal08G04.evidence029
  · exact C3Terminal08G05.evidence030
  · exact C3Terminal08G05.evidence031
  · exact C3Terminal08G05.evidence032
  · exact C3Terminal08G05.evidence033
  · exact C3Terminal08G05.evidence034
  · exact C3Terminal08G05.evidence035
  · exact C3Terminal08G05.evidence036
  · exact C3Terminal08G05.evidence037
  · exact C3Terminal08G06.evidence038
  · exact C3Terminal08G06.evidence039
  · exact C3Terminal08G06.evidence040
  · exact C3Terminal08G06.evidence041
  · exact C3Terminal08G06.evidence042
def row : CertifiedEvidenceRow 42 where
  edges := C3Meta08.edges
  bounds := C3Meta08.bounds
  center := C3Meta08.center
  portP := C3Meta08.portP
  portQ := C3Meta08.portQ
  unused := C3Meta08.unused
  adjP := C3Meta08.adjP
  adjQ := C3Meta08.adjQ
  adjUnused := C3Meta08.adjUnused
  ports_ne := C3Meta08.ports_ne
  unusedP := C3Meta08.unusedP
  unusedQ := C3Meta08.unusedQ
  S := C3Meta08.S
  S_eq := C3Meta08.S_eq
  faces := C3Meta08.faces
  cover := C3Meta08.cover
  face_miss := C3Meta08.face_miss
  neighbors := C3Meta08.neighbors
  neighbors_valid := C3Meta08.neighbors_valid
  oracle := C3Meta08.oracle
  oracle_valid := C3Meta08.oracle_valid
  lengths := C3Meta08.lengths
  lengths_valid := C3Meta08.lengths_valid
  targets := []
  evidence := evidence

theorem closed {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (avoid : AvoidsBadWitnesses G)
    (h5 : ¬CleanThetaData G 5)
    (hturn : ∀ x v y, G.Adj x v → G.Adj v y → x≠y →
      ∃ E : (cycleGraph 12).Copy G, E 0=x ∧ E 1=v ∧ E 2=y) :
    ¬(natEdgeGraph 42 C3Targets.edges08) ⊑ G :=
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
    (f : (natEdgeGraph 42 C3Targets.edges08).Copy G) : cycleGraph 32 ⊑ G := by
  classical
  by_contra h32
  exact closed ⟨hdeg,hgirth,hbip,h16,h32⟩ h5 hturn ⟨f⟩

#print axioms evidence
#print axioms closed
#print axioms forces32
end C3Terminal08
