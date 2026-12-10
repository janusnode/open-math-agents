import C3Check09
namespace C3Row09
open CoveredContact
open C3Meta09
def row : CertifiedRow 41 where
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
  targets := C3Check09.targets
  input := C3Check09.input
  checked := C3Check09.checked
#print axioms row
end C3Row09
