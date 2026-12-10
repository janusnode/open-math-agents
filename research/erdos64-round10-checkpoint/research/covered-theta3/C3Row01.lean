import C3Check01
namespace C3Row01
open CoveredContact
open C3Meta01
def row : CertifiedRow 38 where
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
  targets := C3Check01.targets
  input := C3Check01.input
  checked := C3Check01.checked
#print axioms row
end C3Row01
