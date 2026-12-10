import C3Terminal05
namespace C3Evidence05
open CoveredContact C3Split05
open C3Meta05

theorem evidence : EnumerationEvidence targets edges prune S
    (rootContact portP center portQ) (CoveredContact.faceFunctions faces) := by
  intro node hm
  have h := C3Terminal05.evidence node hm
  rcases h with hw | ht | ⟨index,target,codes,hi,_⟩
  · exact Or.inl hw
  · exact Or.inr (Or.inl ht)
  · simp at hi

def row : CertifiedEvidenceRow 43 where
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
  targets := C3Split05.targets
  evidence := evidence
#print axioms evidence
#print axioms row
end C3Evidence05
