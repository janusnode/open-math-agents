import C3Split01
import C3Part01G00
import C3Part01G01
import C3Part01G02
import C3Part01G03
import C3Part01G04
import C3Part01G05
import C3Part01G06
import C3Part01G07
import C3Part01G08
import C3Part01G09
import C3Part01G10
import C3Part01G11
import C3Part01G12
import C3Part01G13
import CoveredEvidenceRow
namespace C3Evidence01
open CoveredContact C3Split01
open C3Meta01
theorem evidence : EnumerationEvidence targets edges prune S (rootContact portP center portQ) (CoveredContact.faceFunctions faces) := by
  rw [←faces_split]
  apply enumerationEvidence_split root_prune
  intro node hm
  rw [frontier_checked] at hm
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hm
  fin_cases j
  · exact C3Part01G00.evidence000
  · exact C3Part01G01.evidence001
  · exact C3Part01G01.evidence002
  · exact C3Part01G01.evidence003
  · exact C3Part01G01.evidence004
  · exact C3Part01G01.evidence005
  · exact C3Part01G01.evidence006
  · exact C3Part01G01.evidence007
  · exact C3Part01G01.evidence008
  · exact C3Part01G02.evidence009
  · exact C3Part01G02.evidence010
  · exact C3Part01G02.evidence011
  · exact C3Part01G02.evidence012
  · exact C3Part01G02.evidence013
  · exact C3Part01G02.evidence014
  · exact C3Part01G02.evidence015
  · exact C3Part01G02.evidence016
  · exact C3Part01G03.evidence017
  · exact C3Part01G03.evidence018
  · exact C3Part01G03.evidence019
  · exact C3Part01G04.evidence020
  · exact C3Part01G04.evidence021
  · exact C3Part01G04.evidence022
  · exact C3Part01G04.evidence023
  · exact C3Part01G04.evidence024
  · exact C3Part01G04.evidence025
  · exact C3Part01G04.evidence026
  · exact C3Part01G04.evidence027
  · exact C3Part01G05.evidence028
  · exact C3Part01G05.evidence029
  · exact C3Part01G05.evidence030
  · exact C3Part01G05.evidence031
  · exact C3Part01G05.evidence032
  · exact C3Part01G05.evidence033
  · exact C3Part01G05.evidence034
  · exact C3Part01G05.evidence035
  · exact C3Part01G06.evidence036
  · exact C3Part01G06.evidence037
  · exact C3Part01G06.evidence038
  · exact C3Part01G06.evidence039
  · exact C3Part01G06.evidence040
  · exact C3Part01G06.evidence041
  · exact C3Part01G06.evidence042
  · exact C3Part01G06.evidence043
  · exact C3Part01G07.evidence044
  · exact C3Part01G07.evidence045
  · exact C3Part01G07.evidence046
  · exact C3Part01G07.evidence047
  · exact C3Part01G07.evidence048
  · exact C3Part01G07.evidence049
  · exact C3Part01G07.evidence050
  · exact C3Part01G07.evidence051
  · exact C3Part01G08.evidence052
  · exact C3Part01G08.evidence053
  · exact C3Part01G08.evidence054
  · exact C3Part01G08.evidence055
  · exact C3Part01G08.evidence056
  · exact C3Part01G08.evidence057
  · exact C3Part01G09.evidence058
  · exact C3Part01G10.evidence059
  · exact C3Part01G10.evidence060
  · exact C3Part01G10.evidence061
  · exact C3Part01G10.evidence062
  · exact C3Part01G10.evidence063
  · exact C3Part01G11.evidence064
  · exact C3Part01G11.evidence065
  · exact C3Part01G11.evidence066
  · exact C3Part01G11.evidence067
  · exact C3Part01G11.evidence068
  · exact C3Part01G11.evidence069
  · exact C3Part01G11.evidence070
  · exact C3Part01G11.evidence071
  · exact C3Part01G12.evidence072
  · exact C3Part01G12.evidence073
  · exact C3Part01G12.evidence074
  · exact C3Part01G13.evidence075
  · exact C3Part01G13.evidence076
  · exact C3Part01G13.evidence077
def row : CertifiedEvidenceRow 38 where
  edges := C3Meta01.edges
  bounds := C3Meta01.bounds
  center := C3Meta01.center
  portP := C3Meta01.portP
  portQ := C3Meta01.portQ
  unused := C3Meta01.unused
  adjP := C3Meta01.adjP
  adjQ := C3Meta01.adjQ
  adjUnused := C3Meta01.adjUnused
  ports_ne := C3Meta01.ports_ne
  unusedP := C3Meta01.unusedP
  unusedQ := C3Meta01.unusedQ
  S := C3Meta01.S
  S_eq := C3Meta01.S_eq
  faces := C3Meta01.faces
  cover := C3Meta01.cover
  face_miss := C3Meta01.face_miss
  neighbors := C3Meta01.neighbors
  neighbors_valid := C3Meta01.neighbors_valid
  oracle := C3Meta01.oracle
  oracle_valid := C3Meta01.oracle_valid
  lengths := C3Meta01.lengths
  lengths_valid := C3Meta01.lengths_valid
  targets := C3Split01.targets
  evidence := evidence
#print axioms evidence
#print axioms row
end C3Evidence01
