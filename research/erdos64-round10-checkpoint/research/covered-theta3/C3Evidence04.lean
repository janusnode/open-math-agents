import C3Split04
import C3Part04G00
import C3Part04G01
import C3Part04G02
import C3Part04G03
import C3Part04G04
import C3Part04G05
import CoveredEvidenceRow
namespace C3Evidence04
open CoveredContact C3Split04
open C3Meta04
theorem evidence : EnumerationEvidence targets edges prune S (rootContact portP center portQ) (CoveredContact.faceFunctions faces) := by
  rw [←faces_split]
  apply enumerationEvidence_split root_prune
  intro node hm
  rw [frontier_checked] at hm
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hm
  fin_cases j
  · exact C3Part04G00.evidence000
  · exact C3Part04G00.evidence001
  · exact C3Part04G00.evidence002
  · exact C3Part04G00.evidence003
  · exact C3Part04G00.evidence004
  · exact C3Part04G00.evidence005
  · exact C3Part04G00.evidence006
  · exact C3Part04G00.evidence007
  · exact C3Part04G01.evidence008
  · exact C3Part04G01.evidence009
  · exact C3Part04G01.evidence010
  · exact C3Part04G01.evidence011
  · exact C3Part04G01.evidence012
  · exact C3Part04G01.evidence013
  · exact C3Part04G01.evidence014
  · exact C3Part04G01.evidence015
  · exact C3Part04G02.evidence016
  · exact C3Part04G02.evidence017
  · exact C3Part04G02.evidence018
  · exact C3Part04G02.evidence019
  · exact C3Part04G02.evidence020
  · exact C3Part04G02.evidence021
  · exact C3Part04G02.evidence022
  · exact C3Part04G02.evidence023
  · exact C3Part04G03.evidence024
  · exact C3Part04G03.evidence025
  · exact C3Part04G03.evidence026
  · exact C3Part04G03.evidence027
  · exact C3Part04G03.evidence028
  · exact C3Part04G03.evidence029
  · exact C3Part04G03.evidence030
  · exact C3Part04G03.evidence031
  · exact C3Part04G04.evidence032
  · exact C3Part04G04.evidence033
  · exact C3Part04G04.evidence034
  · exact C3Part04G04.evidence035
  · exact C3Part04G04.evidence036
  · exact C3Part04G04.evidence037
  · exact C3Part04G04.evidence038
  · exact C3Part04G04.evidence039
  · exact C3Part04G05.evidence040
  · exact C3Part04G05.evidence041
  · exact C3Part04G05.evidence042
  · exact C3Part04G05.evidence043
def row : CertifiedEvidenceRow 35 where
  edges := C3Meta04.edges
  bounds := C3Meta04.bounds
  center := C3Meta04.center
  portP := C3Meta04.portP
  portQ := C3Meta04.portQ
  unused := C3Meta04.unused
  adjP := C3Meta04.adjP
  adjQ := C3Meta04.adjQ
  adjUnused := C3Meta04.adjUnused
  ports_ne := C3Meta04.ports_ne
  unusedP := C3Meta04.unusedP
  unusedQ := C3Meta04.unusedQ
  S := C3Meta04.S
  S_eq := C3Meta04.S_eq
  faces := C3Meta04.faces
  cover := C3Meta04.cover
  face_miss := C3Meta04.face_miss
  neighbors := C3Meta04.neighbors
  neighbors_valid := C3Meta04.neighbors_valid
  oracle := C3Meta04.oracle
  oracle_valid := C3Meta04.oracle_valid
  lengths := C3Meta04.lengths
  lengths_valid := C3Meta04.lengths_valid
  targets := C3Split04.targets
  evidence := evidence
#print axioms evidence
#print axioms row
end C3Evidence04
