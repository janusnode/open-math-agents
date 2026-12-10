import C3Check05
namespace C3Row05
open CoveredContact
open C3Meta05
def row : CertifiedRow 43 where
  edges := C3Meta05.edges
  bounds := C3Meta05.bounds
  center := C3Meta05.center
  portP := C3Meta05.portP
  portQ := C3Meta05.portQ
  unused := C3Meta05.unused
  adjP := C3Meta05.adjP
  adjQ := C3Meta05.adjQ
  adjUnused := C3Meta05.adjUnused
  ports_ne := C3Meta05.ports_ne
  unusedP := C3Meta05.unusedP
  unusedQ := C3Meta05.unusedQ
  S := C3Meta05.S
  S_eq := C3Meta05.S_eq
  faces := C3Meta05.faces
  cover := C3Meta05.cover
  face_miss := C3Meta05.face_miss
  neighbors := C3Meta05.neighbors
  neighbors_valid := C3Meta05.neighbors_valid
  oracle := C3Meta05.oracle
  oracle_valid := C3Meta05.oracle_valid
  lengths := C3Meta05.lengths
  lengths_valid := C3Meta05.lengths_valid
  targets := C3Check05.targets
  input := C3Check05.input
  checked := C3Check05.checked
#print axioms row
end C3Row05
