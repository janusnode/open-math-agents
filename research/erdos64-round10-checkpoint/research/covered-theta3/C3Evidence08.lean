import C3Terminal08
namespace C3Evidence08
open CoveredContact C3Split08
open C3Meta08

theorem evidence : EnumerationEvidence targets edges prune S
    (rootContact portP center portQ) (CoveredContact.faceFunctions faces) := by
  intro node hm
  have h := C3Terminal08.evidence node hm
  rcases h with hw | ht | ⟨index,target,codes,hi,_⟩
  · exact Or.inl hw
  · exact Or.inr (Or.inl ht)
  · simp at hi

def row : CertifiedEvidenceRow 42 where
  edges := C3Meta08.edges
  bounds := C3Meta08.bounds
  center := C3Meta08.center
  portP := C3Meta08.portP
  portQ := C3Meta08.portQ
  unused := C3Meta08.unused
  adjP := C3Meta08.adjP
  adjQ := C3Meta08.adjQ
  adjUnused := C3Meta08.adjUnused
  ports_ne := C3Meta08.ports_ne
  unusedP := C3Meta08.unusedP
  unusedQ := C3Meta08.unusedQ
  S := C3Meta08.S
  S_eq := C3Meta08.S_eq
  faces := C3Meta08.faces
  cover := C3Meta08.cover
  face_miss := C3Meta08.face_miss
  neighbors := C3Meta08.neighbors
  neighbors_valid := C3Meta08.neighbors_valid
  oracle := C3Meta08.oracle
  oracle_valid := C3Meta08.oracle_valid
  lengths := C3Meta08.lengths
  lengths_valid := C3Meta08.lengths_valid
  targets := C3Split08.targets
  evidence := evidence
#print axioms evidence
#print axioms row
end C3Evidence08
