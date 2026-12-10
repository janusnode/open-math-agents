import C3Split03
import C3Terminal03G00
import C3Terminal03G01
import C3Terminal03G02
import C3Terminal03G03
import C3Terminal03G04
import C3Terminal03G05
import C3Terminal03G06
import C3Terminal03G07
import C3Terminal03G08
import C3Terminal03G09
import CoveredEvidenceRowClosure
namespace C3Terminal03
open SimpleGraph CoveredContact OddContact
open C3Meta03

/-- All finite leaves are positive rejections, with no next-graph menu. -/
theorem evidence : EnumerationEvidence [] edges C3Split03.prune S
    (rootContact portP center portQ) (CoveredContact.faceFunctions faces) := by
  rw [←C3Split03.faces_split]
  apply enumerationEvidence_split C3Split03.root_prune
  intro node hm
  rw [C3Split03.frontier_checked] at hm
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hm
  fin_cases j
  · exact C3Terminal03G00.evidence000
  · exact C3Terminal03G00.evidence001
  · exact C3Terminal03G00.evidence002
  · exact C3Terminal03G00.evidence003
  · exact C3Terminal03G00.evidence004
  · exact C3Terminal03G00.evidence005
  · exact C3Terminal03G00.evidence006
  · exact C3Terminal03G00.evidence007
  · exact C3Terminal03G01.evidence008
  · exact C3Terminal03G01.evidence009
  · exact C3Terminal03G01.evidence010
  · exact C3Terminal03G01.evidence011
  · exact C3Terminal03G01.evidence012
  · exact C3Terminal03G01.evidence013
  · exact C3Terminal03G01.evidence014
  · exact C3Terminal03G01.evidence015
  · exact C3Terminal03G02.evidence016
  · exact C3Terminal03G02.evidence017
  · exact C3Terminal03G02.evidence018
  · exact C3Terminal03G02.evidence019
  · exact C3Terminal03G02.evidence020
  · exact C3Terminal03G02.evidence021
  · exact C3Terminal03G02.evidence022
  · exact C3Terminal03G02.evidence023
  · exact C3Terminal03G03.evidence024
  · exact C3Terminal03G03.evidence025
  · exact C3Terminal03G03.evidence026
  · exact C3Terminal03G03.evidence027
  · exact C3Terminal03G03.evidence028
  · exact C3Terminal03G03.evidence029
  · exact C3Terminal03G03.evidence030
  · exact C3Terminal03G03.evidence031
  · exact C3Terminal03G04.evidence032
  · exact C3Terminal03G04.evidence033
  · exact C3Terminal03G04.evidence034
  · exact C3Terminal03G04.evidence035
  · exact C3Terminal03G04.evidence036
  · exact C3Terminal03G04.evidence037
  · exact C3Terminal03G04.evidence038
  · exact C3Terminal03G04.evidence039
  · exact C3Terminal03G05.evidence040
  · exact C3Terminal03G05.evidence041
  · exact C3Terminal03G05.evidence042
  · exact C3Terminal03G05.evidence043
  · exact C3Terminal03G05.evidence044
  · exact C3Terminal03G05.evidence045
  · exact C3Terminal03G05.evidence046
  · exact C3Terminal03G05.evidence047
  · exact C3Terminal03G06.evidence048
  · exact C3Terminal03G06.evidence049
  · exact C3Terminal03G06.evidence050
  · exact C3Terminal03G06.evidence051
  · exact C3Terminal03G06.evidence052
  · exact C3Terminal03G06.evidence053
  · exact C3Terminal03G06.evidence054
  · exact C3Terminal03G06.evidence055
  · exact C3Terminal03G07.evidence056
  · exact C3Terminal03G07.evidence057
  · exact C3Terminal03G07.evidence058
  · exact C3Terminal03G07.evidence059
  · exact C3Terminal03G07.evidence060
  · exact C3Terminal03G07.evidence061
  · exact C3Terminal03G07.evidence062
  · exact C3Terminal03G07.evidence063
  · exact C3Terminal03G08.evidence064
  · exact C3Terminal03G08.evidence065
  · exact C3Terminal03G08.evidence066
  · exact C3Terminal03G08.evidence067
  · exact C3Terminal03G08.evidence068
  · exact C3Terminal03G08.evidence069
  · exact C3Terminal03G08.evidence070
  · exact C3Terminal03G08.evidence071
  · exact C3Terminal03G09.evidence072
  · exact C3Terminal03G09.evidence073
  · exact C3Terminal03G09.evidence074
  · exact C3Terminal03G09.evidence075
  · exact C3Terminal03G09.evidence076
  · exact C3Terminal03G09.evidence077
def row : CertifiedEvidenceRow 36 where
  edges := C3Meta03.edges
  bounds := C3Meta03.bounds
  center := C3Meta03.center
  portP := C3Meta03.portP
  portQ := C3Meta03.portQ
  unused := C3Meta03.unused
  adjP := C3Meta03.adjP
  adjQ := C3Meta03.adjQ
  adjUnused := C3Meta03.adjUnused
  ports_ne := C3Meta03.ports_ne
  unusedP := C3Meta03.unusedP
  unusedQ := C3Meta03.unusedQ
  S := C3Meta03.S
  S_eq := C3Meta03.S_eq
  faces := C3Meta03.faces
  cover := C3Meta03.cover
  face_miss := C3Meta03.face_miss
  neighbors := C3Meta03.neighbors
  neighbors_valid := C3Meta03.neighbors_valid
  oracle := C3Meta03.oracle
  oracle_valid := C3Meta03.oracle_valid
  lengths := C3Meta03.lengths
  lengths_valid := C3Meta03.lengths_valid
  targets := []
  evidence := evidence

theorem closed {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (avoid : AvoidsBadWitnesses G)
    (h5 : ¬CleanThetaData G 5)
    (hturn : ∀ x v y, G.Adj x v → G.Adj v y → x≠y →
      ∃ E : (cycleGraph 12).Copy G, E 0=x ∧ E 1=v ∧ E 2=y) :
    ¬(natEdgeGraph 36 C3Targets.edges03) ⊑ G :=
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
    (f : (natEdgeGraph 36 C3Targets.edges03).Copy G) : cycleGraph 32 ⊑ G := by
  classical
  by_contra h32
  exact closed ⟨hdeg,hgirth,hbip,h16,h32⟩ h5 hturn ⟨f⟩

#print axioms evidence
#print axioms closed
#print axioms forces32
end C3Terminal03
