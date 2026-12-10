import C3Split07
import C3Terminal07G00
import C3Terminal07G01
import C3Terminal07G02
import C3Terminal07G03
import C3Terminal07G04
import C3Terminal07G05
import C3Terminal07G06
import C3Terminal07G07
import C3Terminal07G08
import C3Terminal07G09
import C3Terminal07G10
import C3Terminal07G11
import C3Terminal07G12
import C3Terminal07G13
import C3Terminal07G14
import C3Terminal07G15
import C3Terminal07G16
import C3Terminal07G17
import C3Terminal07G18
import CoveredEvidenceRowClosure
namespace C3Terminal07
open SimpleGraph CoveredContact OddContact
open C3Meta07

/-- All finite leaves are positive rejections, with no next-graph menu. -/
theorem evidence : EnumerationEvidence [] edges C3Split07.prune S
    (rootContact portP center portQ) (CoveredContact.faceFunctions faces) := by
  rw [←C3Split07.faces_split]
  apply enumerationEvidence_split C3Split07.root_prune
  intro node hm
  rw [C3Split07.frontier_checked] at hm
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hm
  fin_cases j
  · exact C3Terminal07G00.evidence000
  · exact C3Terminal07G00.evidence001
  · exact C3Terminal07G00.evidence002
  · exact C3Terminal07G00.evidence003
  · exact C3Terminal07G00.evidence004
  · exact C3Terminal07G00.evidence005
  · exact C3Terminal07G00.evidence006
  · exact C3Terminal07G00.evidence007
  · exact C3Terminal07G01.evidence008
  · exact C3Terminal07G01.evidence009
  · exact C3Terminal07G01.evidence010
  · exact C3Terminal07G01.evidence011
  · exact C3Terminal07G01.evidence012
  · exact C3Terminal07G01.evidence013
  · exact C3Terminal07G01.evidence014
  · exact C3Terminal07G01.evidence015
  · exact C3Terminal07G02.evidence016
  · exact C3Terminal07G02.evidence017
  · exact C3Terminal07G02.evidence018
  · exact C3Terminal07G02.evidence019
  · exact C3Terminal07G02.evidence020
  · exact C3Terminal07G02.evidence021
  · exact C3Terminal07G02.evidence022
  · exact C3Terminal07G02.evidence023
  · exact C3Terminal07G03.evidence024
  · exact C3Terminal07G03.evidence025
  · exact C3Terminal07G03.evidence026
  · exact C3Terminal07G03.evidence027
  · exact C3Terminal07G03.evidence028
  · exact C3Terminal07G03.evidence029
  · exact C3Terminal07G03.evidence030
  · exact C3Terminal07G03.evidence031
  · exact C3Terminal07G04.evidence032
  · exact C3Terminal07G04.evidence033
  · exact C3Terminal07G04.evidence034
  · exact C3Terminal07G04.evidence035
  · exact C3Terminal07G04.evidence036
  · exact C3Terminal07G04.evidence037
  · exact C3Terminal07G04.evidence038
  · exact C3Terminal07G04.evidence039
  · exact C3Terminal07G05.evidence040
  · exact C3Terminal07G05.evidence041
  · exact C3Terminal07G05.evidence042
  · exact C3Terminal07G05.evidence043
  · exact C3Terminal07G05.evidence044
  · exact C3Terminal07G05.evidence045
  · exact C3Terminal07G05.evidence046
  · exact C3Terminal07G05.evidence047
  · exact C3Terminal07G06.evidence048
  · exact C3Terminal07G06.evidence049
  · exact C3Terminal07G06.evidence050
  · exact C3Terminal07G06.evidence051
  · exact C3Terminal07G06.evidence052
  · exact C3Terminal07G06.evidence053
  · exact C3Terminal07G06.evidence054
  · exact C3Terminal07G06.evidence055
  · exact C3Terminal07G07.evidence056
  · exact C3Terminal07G07.evidence057
  · exact C3Terminal07G07.evidence058
  · exact C3Terminal07G07.evidence059
  · exact C3Terminal07G07.evidence060
  · exact C3Terminal07G07.evidence061
  · exact C3Terminal07G07.evidence062
  · exact C3Terminal07G07.evidence063
  · exact C3Terminal07G08.evidence064
  · exact C3Terminal07G08.evidence065
  · exact C3Terminal07G08.evidence066
  · exact C3Terminal07G08.evidence067
  · exact C3Terminal07G08.evidence068
  · exact C3Terminal07G08.evidence069
  · exact C3Terminal07G08.evidence070
  · exact C3Terminal07G08.evidence071
  · exact C3Terminal07G09.evidence072
  · exact C3Terminal07G09.evidence073
  · exact C3Terminal07G09.evidence074
  · exact C3Terminal07G09.evidence075
  · exact C3Terminal07G09.evidence076
  · exact C3Terminal07G09.evidence077
  · exact C3Terminal07G09.evidence078
  · exact C3Terminal07G09.evidence079
  · exact C3Terminal07G10.evidence080
  · exact C3Terminal07G10.evidence081
  · exact C3Terminal07G10.evidence082
  · exact C3Terminal07G10.evidence083
  · exact C3Terminal07G10.evidence084
  · exact C3Terminal07G10.evidence085
  · exact C3Terminal07G10.evidence086
  · exact C3Terminal07G10.evidence087
  · exact C3Terminal07G11.evidence088
  · exact C3Terminal07G11.evidence089
  · exact C3Terminal07G11.evidence090
  · exact C3Terminal07G11.evidence091
  · exact C3Terminal07G11.evidence092
  · exact C3Terminal07G11.evidence093
  · exact C3Terminal07G11.evidence094
  · exact C3Terminal07G11.evidence095
  · exact C3Terminal07G12.evidence096
  · exact C3Terminal07G12.evidence097
  · exact C3Terminal07G12.evidence098
  · exact C3Terminal07G12.evidence099
  · exact C3Terminal07G12.evidence100
  · exact C3Terminal07G12.evidence101
  · exact C3Terminal07G12.evidence102
  · exact C3Terminal07G12.evidence103
  · exact C3Terminal07G13.evidence104
  · exact C3Terminal07G13.evidence105
  · exact C3Terminal07G13.evidence106
  · exact C3Terminal07G13.evidence107
  · exact C3Terminal07G13.evidence108
  · exact C3Terminal07G13.evidence109
  · exact C3Terminal07G13.evidence110
  · exact C3Terminal07G13.evidence111
  · exact C3Terminal07G14.evidence112
  · exact C3Terminal07G14.evidence113
  · exact C3Terminal07G14.evidence114
  · exact C3Terminal07G14.evidence115
  · exact C3Terminal07G14.evidence116
  · exact C3Terminal07G14.evidence117
  · exact C3Terminal07G14.evidence118
  · exact C3Terminal07G14.evidence119
  · exact C3Terminal07G15.evidence120
  · exact C3Terminal07G15.evidence121
  · exact C3Terminal07G15.evidence122
  · exact C3Terminal07G15.evidence123
  · exact C3Terminal07G15.evidence124
  · exact C3Terminal07G15.evidence125
  · exact C3Terminal07G15.evidence126
  · exact C3Terminal07G15.evidence127
  · exact C3Terminal07G16.evidence128
  · exact C3Terminal07G16.evidence129
  · exact C3Terminal07G16.evidence130
  · exact C3Terminal07G16.evidence131
  · exact C3Terminal07G16.evidence132
  · exact C3Terminal07G16.evidence133
  · exact C3Terminal07G16.evidence134
  · exact C3Terminal07G16.evidence135
  · exact C3Terminal07G17.evidence136
  · exact C3Terminal07G17.evidence137
  · exact C3Terminal07G17.evidence138
  · exact C3Terminal07G17.evidence139
  · exact C3Terminal07G17.evidence140
  · exact C3Terminal07G17.evidence141
  · exact C3Terminal07G17.evidence142
  · exact C3Terminal07G17.evidence143
  · exact C3Terminal07G18.evidence144
  · exact C3Terminal07G18.evidence145
  · exact C3Terminal07G18.evidence146
  · exact C3Terminal07G18.evidence147
  · exact C3Terminal07G18.evidence148
  · exact C3Terminal07G18.evidence149
  · exact C3Terminal07G18.evidence150
def row : CertifiedEvidenceRow 40 where
  edges := C3Meta07.edges
  bounds := C3Meta07.bounds
  center := C3Meta07.center
  portP := C3Meta07.portP
  portQ := C3Meta07.portQ
  unused := C3Meta07.unused
  adjP := C3Meta07.adjP
  adjQ := C3Meta07.adjQ
  adjUnused := C3Meta07.adjUnused
  ports_ne := C3Meta07.ports_ne
  unusedP := C3Meta07.unusedP
  unusedQ := C3Meta07.unusedQ
  S := C3Meta07.S
  S_eq := C3Meta07.S_eq
  faces := C3Meta07.faces
  cover := C3Meta07.cover
  face_miss := C3Meta07.face_miss
  neighbors := C3Meta07.neighbors
  neighbors_valid := C3Meta07.neighbors_valid
  oracle := C3Meta07.oracle
  oracle_valid := C3Meta07.oracle_valid
  lengths := C3Meta07.lengths
  lengths_valid := C3Meta07.lengths_valid
  targets := []
  evidence := evidence

theorem closed {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (avoid : AvoidsBadWitnesses G)
    (h5 : ¬CleanThetaData G 5)
    (hturn : ∀ x v y, G.Adj x v → G.Adj v y → x≠y →
      ∃ E : (cycleGraph 12).Copy G, E 0=x ∧ E 1=v ∧ E 2=y) :
    ¬(natEdgeGraph 40 C3Targets.edges07) ⊑ G :=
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
    (f : (natEdgeGraph 40 C3Targets.edges07).Copy G) : cycleGraph 32 ⊑ G := by
  classical
  by_contra h32
  exact closed ⟨hdeg,hgirth,hbip,h16,h32⟩ h5 hturn ⟨f⟩

#print axioms evidence
#print axioms closed
#print axioms forces32
end C3Terminal07
