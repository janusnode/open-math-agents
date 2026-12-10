import C3OracleFacts03
namespace C3Meta03
open SimpleGraph Function OddContact Fin.NatCast
def center : Fin 36 := 10
def portP : Fin 36 := 9
def portQ : Fin 36 := 29
def unused : Fin 36 := 11
def S : Finset (Fin 36) := {9,10,11,29}
def facesData : Fin 5 → Fin 12 → Fin 36 := ![![0,1,2,3,4,5,6,7,8,9,10,11],![0,11,10,9,8,7,6,20,21,17,18,19],![0,1,22,23,24,25,26,27,28,29,10,11],![0,1,2,3,12,13,14,15,16,17,18,19],![1,2,3,4,35,34,33,32,31,30,23,22]]
set_option maxRecDepth 100000 in
theorem faces_injective : ∀ i, Injective (facesData i) := by decide
set_option maxRecDepth 100000 in
theorem faces_next : ∀ i j, H.Adj (facesData i j) (facesData i (j+1)) := by decide
def faceCopy (i : Fin 5) : (cycleGraph 12).Copy H := copyOfNext H (facesData i) (faces_injective i) (faces_next i)
def faces : List ((cycleGraph 12).Copy H) := (List.finRange 5).map faceCopy
def neighbors : Fin 36 → Finset (Fin 36) := ![{1,11,19},{0,2,22},{1,3},{2,4,12},{3,5,35},{4,6},{5,7,20},{6,8},{7,9},{8,10},{9,11,29},{0,10},{3,13},{12,14},{13,15},{14,16},{15,17},{16,18,21},{17,19},{0,18},{6,21},{17,20},{1,23},{22,24,30},{23,25},{24,26},{25,27},{26,28},{27,29},{10,28},{23,31},{30,32},{31,33},{32,34},{33,35},{4,34}]
set_option maxRecDepth 100000 in
theorem neighbors_valid : ∀ u v, v∈neighbors u → H.Adj u v := by decide
set_option maxRecDepth 100000 in
theorem bounds : ∀ e∈edges, e.1<36 ∧ e.2<36 ∧ e.1≠e.2 := by decide
theorem adjP : H.Adj portP center := by decide
theorem adjQ : H.Adj center portQ := by decide
theorem adjUnused : H.Adj center unused := by decide
theorem ports_ne : portP≠portQ := by decide
theorem unusedP : unused≠portP := by decide
theorem unusedQ : unused≠portQ := by decide
set_option maxRecDepth 100000 in
theorem S_eq : S=insert unused (CoveredContact.assignmentSupport (CoveredContact.rootContact portP center portQ)) := by decide
set_option maxRecDepth 100000 in
theorem cover : CoveredContact.supportAfter S (CoveredContact.faceFunctions faces)=Finset.univ := by decide
theorem face_miss : ∀ A∈faces, ∃ (i : Fin 12) (u : Fin 36), CoveredContact.rootContact portP center portQ i=some u ∧ u∉Set.range A := by
  intro A hA
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hA
  fin_cases j
  · exact ⟨2,portQ,by decide,by decide⟩
  · exact ⟨2,portQ,by decide,by decide⟩
  · exact ⟨0,portP,by decide,by decide⟩
  · exact ⟨0,portP,by decide,by decide⟩
  · exact ⟨0,portP,by decide,by decide⟩
#print axioms oracle_valid
#print axioms lengths_valid
#print axioms cover
#print axioms face_miss
end C3Meta03
