import C3Split02
import C3Part02G00
import C3Part02G01
import C3Part02G02
import C3Part02G03
import C3Part02G04
import C3Part02G05
import C3Part02G06
import C3Part02G07
import C3Part02G08
import C3Part02G09
import CoveredEvidenceRow
namespace C3Evidence02
open CoveredContact C3Split02
open C3Meta02
theorem evidence : EnumerationEvidence targets edges prune S (rootContact portP center portQ) (CoveredContact.faceFunctions faces) := by
  rw [←faces_split]
  apply enumerationEvidence_split root_prune
  intro node hm
  rw [frontier_checked] at hm
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hm
  fin_cases j
  · exact C3Part02G00.evidence000
  · exact C3Part02G00.evidence001
  · exact C3Part02G00.evidence002
  · exact C3Part02G00.evidence003
  · exact C3Part02G00.evidence004
  · exact C3Part02G00.evidence005
  · exact C3Part02G00.evidence006
  · exact C3Part02G00.evidence007
  · exact C3Part02G01.evidence008
  · exact C3Part02G01.evidence009
  · exact C3Part02G01.evidence010
  · exact C3Part02G01.evidence011
  · exact C3Part02G01.evidence012
  · exact C3Part02G01.evidence013
  · exact C3Part02G01.evidence014
  · exact C3Part02G01.evidence015
  · exact C3Part02G02.evidence016
  · exact C3Part02G02.evidence017
  · exact C3Part02G02.evidence018
  · exact C3Part02G02.evidence019
  · exact C3Part02G02.evidence020
  · exact C3Part02G02.evidence021
  · exact C3Part02G02.evidence022
  · exact C3Part02G02.evidence023
  · exact C3Part02G03.evidence024
  · exact C3Part02G03.evidence025
  · exact C3Part02G03.evidence026
  · exact C3Part02G03.evidence027
  · exact C3Part02G03.evidence028
  · exact C3Part02G03.evidence029
  · exact C3Part02G03.evidence030
  · exact C3Part02G03.evidence031
  · exact C3Part02G04.evidence032
  · exact C3Part02G04.evidence033
  · exact C3Part02G04.evidence034
  · exact C3Part02G04.evidence035
  · exact C3Part02G04.evidence036
  · exact C3Part02G04.evidence037
  · exact C3Part02G04.evidence038
  · exact C3Part02G04.evidence039
  · exact C3Part02G05.evidence040
  · exact C3Part02G05.evidence041
  · exact C3Part02G05.evidence042
  · exact C3Part02G05.evidence043
  · exact C3Part02G05.evidence044
  · exact C3Part02G05.evidence045
  · exact C3Part02G05.evidence046
  · exact C3Part02G05.evidence047
  · exact C3Part02G06.evidence048
  · exact C3Part02G06.evidence049
  · exact C3Part02G06.evidence050
  · exact C3Part02G06.evidence051
  · exact C3Part02G06.evidence052
  · exact C3Part02G06.evidence053
  · exact C3Part02G06.evidence054
  · exact C3Part02G06.evidence055
  · exact C3Part02G07.evidence056
  · exact C3Part02G07.evidence057
  · exact C3Part02G07.evidence058
  · exact C3Part02G07.evidence059
  · exact C3Part02G07.evidence060
  · exact C3Part02G07.evidence061
  · exact C3Part02G07.evidence062
  · exact C3Part02G07.evidence063
  · exact C3Part02G08.evidence064
  · exact C3Part02G08.evidence065
  · exact C3Part02G08.evidence066
  · exact C3Part02G08.evidence067
  · exact C3Part02G08.evidence068
  · exact C3Part02G08.evidence069
  · exact C3Part02G08.evidence070
  · exact C3Part02G08.evidence071
  · exact C3Part02G09.evidence072
  · exact C3Part02G09.evidence073
  · exact C3Part02G09.evidence074
  · exact C3Part02G09.evidence075
  · exact C3Part02G09.evidence076
  · exact C3Part02G09.evidence077
def row : CertifiedEvidenceRow 35 where
  edges := C3Meta02.edges
  bounds := C3Meta02.bounds
  center := C3Meta02.center
  portP := C3Meta02.portP
  portQ := C3Meta02.portQ
  unused := C3Meta02.unused
  adjP := C3Meta02.adjP
  adjQ := C3Meta02.adjQ
  adjUnused := C3Meta02.adjUnused
  ports_ne := C3Meta02.ports_ne
  unusedP := C3Meta02.unusedP
  unusedQ := C3Meta02.unusedQ
  S := C3Meta02.S
  S_eq := C3Meta02.S_eq
  faces := C3Meta02.faces
  cover := C3Meta02.cover
  face_miss := C3Meta02.face_miss
  neighbors := C3Meta02.neighbors
  neighbors_valid := C3Meta02.neighbors_valid
  oracle := C3Meta02.oracle
  oracle_valid := C3Meta02.oracle_valid
  lengths := C3Meta02.lengths
  lengths_valid := C3Meta02.lengths_valid
  targets := C3Split02.targets
  evidence := evidence
#print axioms evidence
#print axioms row
end C3Evidence02
