import C3OracleFacts05
namespace C3Meta05
open SimpleGraph Function OddContact Fin.NatCast
def center : Fin 43 := 2
def portP : Fin 43 := 3
def portQ : Fin 43 := 37
def unused : Fin 43 := 1
def S : Finset (Fin 43) := {1,2,3,37}
def facesData : Fin 8 → Fin 12 → Fin 43 := ![![0,1,2,3,4,5,6,7,8,9,10,11],![0,1,2,3,4,5,6,20,21,17,18,19],![0,11,10,9,8,7,6,20,21,17,18,19],![3,4,5,6,20,21,17,16,15,14,13,12],![0,1,2,3,12,13,14,15,16,17,18,19],![1,2,37,36,35,34,33,32,31,30,23,22],![0,1,22,23,24,25,26,27,28,29,10,11],![7,8,9,10,29,28,27,38,39,40,41,42]]
set_option maxRecDepth 100000 in
theorem faces_injective : ∀ i, Injective (facesData i) := by decide
set_option maxRecDepth 100000 in
theorem faces_next : ∀ i j, H.Adj (facesData i j) (facesData i (j+1)) := by decide
def faceCopy (i : Fin 8) : (cycleGraph 12).Copy H := copyOfNext H (facesData i) (faces_injective i) (faces_next i)
def faces : List ((cycleGraph 12).Copy H) := (List.finRange 8).map faceCopy
def neighbors : Fin 43 → Finset (Fin 43) := ![{1,11,19},{0,2,22},{1,3,37},{2,4,12},{3,5},{4,6},{5,7,20},{6,8,42},{7,9},{8,10},{9,11,29},{0,10},{3,13},{12,14},{13,15},{14,16},{15,17},{16,18,21},{17,19},{0,18},{6,21},{17,20},{1,23},{22,24,30},{23,25},{24,26},{25,27},{26,28,38},{27,29},{10,28},{23,31},{30,32},{31,33},{32,34},{33,35},{34,36},{35,37},{2,36},{27,39},{38,40},{39,41},{40,42},{7,41}]
set_option maxRecDepth 100000 in
theorem neighbors_valid : ∀ u v, v∈neighbors u → H.Adj u v := by decide
set_option maxRecDepth 100000 in
theorem bounds : ∀ e∈edges, e.1<43 ∧ e.2<43 ∧ e.1≠e.2 := by decide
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
theorem face_miss : ∀ A∈faces, ∃ (i : Fin 12) (u : Fin 43), CoveredContact.rootContact portP center portQ i=some u ∧ u∉Set.range A := by
  intro A hA
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hA
  fin_cases j
  · exact ⟨2,portQ,by decide,by decide⟩
  · exact ⟨2,portQ,by decide,by decide⟩
  · exact ⟨0,portP,by decide,by decide⟩
  · exact ⟨1,center,by decide,by decide⟩
  · exact ⟨2,portQ,by decide,by decide⟩
  · exact ⟨0,portP,by decide,by decide⟩
  · exact ⟨0,portP,by decide,by decide⟩
  · exact ⟨0,portP,by decide,by decide⟩
#print axioms oracle_valid
#print axioms lengths_valid
#print axioms cover
#print axioms face_miss
end C3Meta05
