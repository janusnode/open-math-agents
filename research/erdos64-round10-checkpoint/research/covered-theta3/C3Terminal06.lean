import C3Split06
import C3Terminal06G00
import C3Terminal06G01
import C3Terminal06G02
import C3Terminal06G03
import C3Terminal06G04
import C3Terminal06G05
import C3Terminal06G06
import C3Terminal06G07
import C3Terminal06G08
import C3Terminal06G09
import C3Terminal06G10
import C3Terminal06G11
import C3Terminal06G12
import C3Terminal06G13
import C3Terminal06G14
import C3Terminal06G15
import C3Terminal06G16
import C3Terminal06G17
import C3Terminal06G18
import C3Terminal06G19
import C3Terminal06G20
import C3Terminal06G21
import C3Terminal06G22
import C3Terminal06G23
import C3Terminal06G24
import C3Terminal06G25
import C3Terminal06G26
import C3Terminal06G27
import C3Terminal06G28
import C3Terminal06G29
import CoveredEvidenceRowClosure
namespace C3Terminal06
open SimpleGraph CoveredContact OddContact
open C3Meta06

/-- All finite leaves are positive rejections, with no next-graph menu. -/
theorem evidence : EnumerationEvidence [] edges C3Split06.prune S
    (rootContact portP center portQ) (CoveredContact.faceFunctions faces) := by
  rw [←C3Split06.faces_split]
  apply enumerationEvidence_split C3Split06.root_prune
  intro node hm
  rw [C3Split06.frontier_checked] at hm
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hm
  fin_cases j
  · exact C3Terminal06G00.evidence000
  · exact C3Terminal06G01.evidence001
  · exact C3Terminal06G01.evidence002
  · exact C3Terminal06G01.evidence003
  · exact C3Terminal06G01.evidence004
  · exact C3Terminal06G01.evidence005
  · exact C3Terminal06G01.evidence006
  · exact C3Terminal06G01.evidence007
  · exact C3Terminal06G01.evidence008
  · exact C3Terminal06G02.evidence009
  · exact C3Terminal06G02.evidence010
  · exact C3Terminal06G02.evidence011
  · exact C3Terminal06G02.evidence012
  · exact C3Terminal06G02.evidence013
  · exact C3Terminal06G02.evidence014
  · exact C3Terminal06G02.evidence015
  · exact C3Terminal06G02.evidence016
  · exact C3Terminal06G03.evidence017
  · exact C3Terminal06G03.evidence018
  · exact C3Terminal06G03.evidence019
  · exact C3Terminal06G03.evidence020
  · exact C3Terminal06G03.evidence021
  · exact C3Terminal06G03.evidence022
  · exact C3Terminal06G03.evidence023
  · exact C3Terminal06G03.evidence024
  · exact C3Terminal06G04.evidence025
  · exact C3Terminal06G05.evidence026
  · exact C3Terminal06G06.evidence027
  · exact C3Terminal06G06.evidence028
  · exact C3Terminal06G06.evidence029
  · exact C3Terminal06G06.evidence030
  · exact C3Terminal06G06.evidence031
  · exact C3Terminal06G06.evidence032
  · exact C3Terminal06G06.evidence033
  · exact C3Terminal06G06.evidence034
  · exact C3Terminal06G07.evidence035
  · exact C3Terminal06G07.evidence036
  · exact C3Terminal06G07.evidence037
  · exact C3Terminal06G07.evidence038
  · exact C3Terminal06G07.evidence039
  · exact C3Terminal06G07.evidence040
  · exact C3Terminal06G08.evidence041
  · exact C3Terminal06G09.evidence042
  · exact C3Terminal06G09.evidence043
  · exact C3Terminal06G09.evidence044
  · exact C3Terminal06G09.evidence045
  · exact C3Terminal06G09.evidence046
  · exact C3Terminal06G09.evidence047
  · exact C3Terminal06G09.evidence048
  · exact C3Terminal06G09.evidence049
  · exact C3Terminal06G10.evidence050
  · exact C3Terminal06G10.evidence051
  · exact C3Terminal06G10.evidence052
  · exact C3Terminal06G10.evidence053
  · exact C3Terminal06G10.evidence054
  · exact C3Terminal06G10.evidence055
  · exact C3Terminal06G10.evidence056
  · exact C3Terminal06G10.evidence057
  · exact C3Terminal06G11.evidence058
  · exact C3Terminal06G11.evidence059
  · exact C3Terminal06G11.evidence060
  · exact C3Terminal06G11.evidence061
  · exact C3Terminal06G11.evidence062
  · exact C3Terminal06G11.evidence063
  · exact C3Terminal06G11.evidence064
  · exact C3Terminal06G11.evidence065
  · exact C3Terminal06G12.evidence066
  · exact C3Terminal06G12.evidence067
  · exact C3Terminal06G12.evidence068
  · exact C3Terminal06G13.evidence069
  · exact C3Terminal06G14.evidence070
  · exact C3Terminal06G14.evidence071
  · exact C3Terminal06G14.evidence072
  · exact C3Terminal06G14.evidence073
  · exact C3Terminal06G14.evidence074
  · exact C3Terminal06G14.evidence075
  · exact C3Terminal06G14.evidence076
  · exact C3Terminal06G14.evidence077
  · exact C3Terminal06G15.evidence078
  · exact C3Terminal06G15.evidence079
  · exact C3Terminal06G15.evidence080
  · exact C3Terminal06G15.evidence081
  · exact C3Terminal06G15.evidence082
  · exact C3Terminal06G15.evidence083
  · exact C3Terminal06G15.evidence084
  · exact C3Terminal06G15.evidence085
  · exact C3Terminal06G16.evidence086
  · exact C3Terminal06G16.evidence087
  · exact C3Terminal06G16.evidence088
  · exact C3Terminal06G16.evidence089
  · exact C3Terminal06G16.evidence090
  · exact C3Terminal06G17.evidence091
  · exact C3Terminal06G18.evidence092
  · exact C3Terminal06G18.evidence093
  · exact C3Terminal06G18.evidence094
  · exact C3Terminal06G18.evidence095
  · exact C3Terminal06G18.evidence096
  · exact C3Terminal06G18.evidence097
  · exact C3Terminal06G18.evidence098
  · exact C3Terminal06G18.evidence099
  · exact C3Terminal06G19.evidence100
  · exact C3Terminal06G19.evidence101
  · exact C3Terminal06G20.evidence102
  · exact C3Terminal06G20.evidence103
  · exact C3Terminal06G20.evidence104
  · exact C3Terminal06G21.evidence105
  · exact C3Terminal06G21.evidence106
  · exact C3Terminal06G21.evidence107
  · exact C3Terminal06G21.evidence108
  · exact C3Terminal06G21.evidence109
  · exact C3Terminal06G21.evidence110
  · exact C3Terminal06G21.evidence111
  · exact C3Terminal06G21.evidence112
  · exact C3Terminal06G22.evidence113
  · exact C3Terminal06G22.evidence114
  · exact C3Terminal06G22.evidence115
  · exact C3Terminal06G22.evidence116
  · exact C3Terminal06G22.evidence117
  · exact C3Terminal06G22.evidence118
  · exact C3Terminal06G22.evidence119
  · exact C3Terminal06G22.evidence120
  · exact C3Terminal06G23.evidence121
  · exact C3Terminal06G24.evidence122
  · exact C3Terminal06G25.evidence123
  · exact C3Terminal06G25.evidence124
  · exact C3Terminal06G25.evidence125
  · exact C3Terminal06G25.evidence126
  · exact C3Terminal06G25.evidence127
  · exact C3Terminal06G25.evidence128
  · exact C3Terminal06G25.evidence129
  · exact C3Terminal06G25.evidence130
  · exact C3Terminal06G26.evidence131
  · exact C3Terminal06G26.evidence132
  · exact C3Terminal06G26.evidence133
  · exact C3Terminal06G26.evidence134
  · exact C3Terminal06G26.evidence135
  · exact C3Terminal06G26.evidence136
  · exact C3Terminal06G26.evidence137
  · exact C3Terminal06G26.evidence138
  · exact C3Terminal06G27.evidence139
  · exact C3Terminal06G28.evidence140
  · exact C3Terminal06G28.evidence141
  · exact C3Terminal06G28.evidence142
  · exact C3Terminal06G28.evidence143
  · exact C3Terminal06G28.evidence144
  · exact C3Terminal06G28.evidence145
  · exact C3Terminal06G28.evidence146
  · exact C3Terminal06G28.evidence147
  · exact C3Terminal06G29.evidence148
  · exact C3Terminal06G29.evidence149
  · exact C3Terminal06G29.evidence150
def row : CertifiedEvidenceRow 42 where
  edges := C3Meta06.edges
  bounds := C3Meta06.bounds
  center := C3Meta06.center
  portP := C3Meta06.portP
  portQ := C3Meta06.portQ
  unused := C3Meta06.unused
  adjP := C3Meta06.adjP
  adjQ := C3Meta06.adjQ
  adjUnused := C3Meta06.adjUnused
  ports_ne := C3Meta06.ports_ne
  unusedP := C3Meta06.unusedP
  unusedQ := C3Meta06.unusedQ
  S := C3Meta06.S
  S_eq := C3Meta06.S_eq
  faces := C3Meta06.faces
  cover := C3Meta06.cover
  face_miss := C3Meta06.face_miss
  neighbors := C3Meta06.neighbors
  neighbors_valid := C3Meta06.neighbors_valid
  oracle := C3Meta06.oracle
  oracle_valid := C3Meta06.oracle_valid
  lengths := C3Meta06.lengths
  lengths_valid := C3Meta06.lengths_valid
  targets := []
  evidence := evidence

theorem closed {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (avoid : AvoidsBadWitnesses G)
    (h5 : ¬CleanThetaData G 5)
    (hturn : ∀ x v y, G.Adj x v → G.Adj v y → x≠y →
      ∃ E : (cycleGraph 12).Copy G, E 0=x ∧ E 1=v ∧ E 2=y) :
    ¬(natEdgeGraph 42 C3Targets.edges06) ⊑ G :=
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
    (f : (natEdgeGraph 42 C3Targets.edges06).Copy G) : cycleGraph 32 ⊑ G := by
  classical
  by_contra h32
  exact closed ⟨hdeg,hgirth,hbip,h16,h32⟩ h5 hturn ⟨f⟩

#print axioms evidence
#print axioms closed
#print axioms forces32
end C3Terminal06
