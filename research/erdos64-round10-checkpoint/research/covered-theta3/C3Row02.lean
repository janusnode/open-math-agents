import C3Check02
namespace C3Row02
open CoveredContact
open C3Meta02
def row : CertifiedRow 35 where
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
  targets := C3Check02.targets
  input := C3Check02.input
  checked := C3Check02.checked
#print axioms row
end C3Row02
