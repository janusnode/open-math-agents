import RowTargets
import FiniteGraphHelpers
import OddAllPrunes
import OddRowRoots
import OddSupportChoice
import OddPhaseConstraints

namespace ThetaFiveMissing.RowData01
open SimpleGraph Function OddContact DistinctSupportIncidence
open Fin.NatCast

def edges : List (ℕ × ℕ) := [(0,2),(0,4),(0,13),(1,9),(1,10),(1,16),(2,12),(2,18),(3,15),(3,17),(3,23),(4,5),(5,6),(6,7),(7,8),(8,9),(10,11),(11,12),(13,14),(14,15),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23)]
abbrev H := OddContact.natEdgeGraph 24 edges
def center : Fin 24 := 1
def anchor : Fin 24 := 10
def neighbors : Fin 24 → Finset (Fin 24) := ![{2,4,13},{9,10,16},{0,12,18},{15,17,23},{0,5},{4,6},{5,7},{6,8},{7,9},{1,8},{1,11},{10,12},{2,11},{0,14},{13,15},{3,14},{1,17},{3,16},{2,19},{18,20},{19,21},{20,22},{21,23},{3,22}]

def face0Labels : Fin 12 → Fin 24 := ![0,2,12,11,10,1,9,8,7,6,5,4]
def face0 : (cycleGraph 12).Copy H :=
  copyOfNext (n := 10) H face0Labels (by decide) (by decide)

def face1Labels : Fin 12 → Fin 24 := ![0,2,12,11,10,1,16,17,3,15,14,13]
def face1 : (cycleGraph 12).Copy H :=
  copyOfNext (n := 10) H face1Labels (by decide) (by decide)

def face2Labels : Fin 12 → Fin 24 := ![0,2,18,19,20,21,22,23,3,15,14,13]
def face2 : (cycleGraph 12).Copy H :=
  copyOfNext (n := 10) H face2Labels (by decide) (by decide)

def indexed : Fin 3 → (cycleGraph 12).Copy H := ![face0,face1,face2]
def copies : List ((cycleGraph 12).Copy H) := [face0,face1,face2]
def faces : List (Fin 12 → Fin 24) := faceFunctions copies
def links : List (PhaseConstraint 3) := [(0,0,1,0),(0,0,2,0)]
def stored : Fin 3 → Fin 2 := ![0,0,0]
set_option maxRecDepth 100000 in
theorem links_shared : ∀ c∈links, SharedPhaseConstraint (fun a i => indexed a i) c := by
  unfold SharedPhaseConstraint
  decide
set_option maxRecDepth 100000 in
theorem phases_unique : ∀ sigma : Fin 3 → Fin 2,
    phaseConstraintsBool (fun a i => indexed a i) links sigma=true → sigma=stored := by decide

def phase (A : Fin 12 → Fin 24) : Fin 2 := if A=face0Labels then 0 else (if A=face1Labels then 0 else (if A=face2Labels then 0 else (0)))

set_option maxRecDepth 100000 in
theorem phase_binding : ∀ a, phase (fun i => indexed a i)=stored a := by decide
theorem copies_indexed : ∀ A∈copies, ∃ a : Fin 3, A=indexed a := by
  intro A hA
  simp only [copies,List.mem_cons,List.not_mem_nil,or_false] at hA
  rcases hA with rfl | rfl | rfl
  · exact ⟨0,rfl⟩
  · exact ⟨1,rfl⟩
  · exact ⟨2,rfl⟩

private theorem family_ne01 : Set.range face0≠Set.range face1 := by
  intro h
  have hy : (9 : Fin 24)∈Set.range face0 := by decide
  have hn : (9 : Fin 24)∉Set.range face1 := by decide
  rw [h] at hy
  exact hn hy

private theorem family_ne02 : Set.range face0≠Set.range face2 := by
  intro h
  have hy : (12 : Fin 24)∈Set.range face0 := by decide
  have hn : (12 : Fin 24)∉Set.range face2 := by decide
  rw [h] at hy
  exact hn hy

private theorem family_ne12 : Set.range face1≠Set.range face2 := by
  intro h
  have hy : (12 : Fin 24)∈Set.range face1 := by decide
  have hn : (12 : Fin 24)∉Set.range face2 := by decide
  rw [h] at hy
  exact hn hy

def supportVertex : Fin 24 := 0
def family : SupportFamily H supportVertex 3 :=
  familyOfTriple face0 face1 face2 (by decide) (by decide) (by decide) family_ne01 family_ne02 family_ne12
def known : Fin 2 → (cycleGraph 12).Copy H := ![face0,face1]
theorem known_at_center : ∀ A∈copies, center∈Set.range A →
    ∃ j : Fin 2, Set.range A=Set.range (known j) := by
  intro A hA hm
  simp only [copies,List.mem_cons,List.not_mem_nil,or_false] at hA
  rcases hA with rfl | rfl | rfl
  · exact ⟨0,rfl⟩
  · exact ⟨1,rfl⟩
  · exact False.elim ((by decide : center∉Set.range face2) hm)

def paths : Fin 24 → Fin 24 → List (Fin 24) := ![![[0],[0,2,12,11,10,1],[0,2],[0,13,14,15,3],[0,4],[0,4,5],[0,4,5,6],[0,4,5,6,7],[0,4,5,6,7,8],[0,2,12,11,10,1,9],[0,2,12,11,10],[0,2,12,11],[0,2,12],[0,13],[0,13,14],[0,13,14,15],[0,2,12,11,10,1,16],[0,13,14,15,3,17],[0,2,18],[0,2,18,19],[0,2,18,19,20],[0,2,18,19,20,21],[0,2,18,19,20,21,22],[0,13,14,15,3,23]],![[1,10,11,12,2,0],[1],[1,10,11,12,2],[1,16,17,3],[1,9,8,7,6,5,4],[1,9,8,7,6,5],[1,9,8,7,6],[1,9,8,7],[1,9,8],[1,9],[1,10],[1,10,11],[1,10,11,12],[1,10,11,12,2,0,13],[1,16,17,3,15,14],[1,16,17,3,15],[1,16],[1,16,17],[1,10,11,12,2,18],[1,10,11,12,2,18,19],[1,10,11,12,2,18,19,20],[1,16,17,3,23,22,21],[1,16,17,3,23,22],[1,16,17,3,23]],![[2,0],[2,12,11,10,1],[2],[2,0,13,14,15,3],[2,0,4],[2,0,4,5],[2,0,4,5,6],[2,0,4,5,6,7],[2,0,4,5,6,7,8],[2,12,11,10,1,9],[2,12,11,10],[2,12,11],[2,12],[2,0,13],[2,0,13,14],[2,0,13,14,15],[2,12,11,10,1,16],[2,0,13,14,15,3,17],[2,18],[2,18,19],[2,18,19,20],[2,18,19,20,21],[2,18,19,20,21,22],[2,0,13,14,15,3,23]],![[3,15,14,13,0],[3,17,16,1],[3,15,14,13,0,2],[3],[3,15,14,13,0,4],[3,15,14,13,0,4,5],[3,15,14,13,0,4,5,6],[3,17,16,1,9,8,7],[3,17,16,1,9,8],[3,17,16,1,9],[3,17,16,1,10],[3,17,16,1,10,11],[3,15,14,13,0,2,12],[3,15,14,13],[3,15,14],[3,15],[3,17,16],[3,17],[3,15,14,13,0,2,18],[3,23,22,21,20,19],[3,23,22,21,20],[3,23,22,21],[3,23,22],[3,23]],![[4,0],[4,0,2,12,11,10,1],[4,0,2],[4,0,13,14,15,3],[4],[4,5],[4,5,6],[4,5,6,7],[4,5,6,7,8],[4,5,6,7,8,9],[4,0,2,12,11,10],[4,0,2,12,11],[4,0,2,12],[4,0,13],[4,0,13,14],[4,0,13,14,15],[4,0,2,12,11,10,1,16],[4,0,13,14,15,3,17],[4,0,2,18],[4,0,2,18,19],[4,0,2,18,19,20],[4,0,2,18,19,20,21],[4,0,2,18,19,20,21,22],[4,0,13,14,15,3,23]],![[5,4,0],[5,6,7,8,9,1],[5,4,0,2],[5,4,0,13,14,15,3],[5,4],[5],[5,6],[5,6,7],[5,6,7,8],[5,6,7,8,9],[5,4,0,2,12,11,10],[5,4,0,2,12,11],[5,4,0,2,12],[5,4,0,13],[5,4,0,13,14],[5,4,0,13,14,15],[5,6,7,8,9,1,16],[5,4,0,13,14,15,3,17],[5,4,0,2,18],[5,4,0,2,18,19],[5,4,0,2,18,19,20],[5,4,0,2,18,19,20,21],[5,4,0,2,18,19,20,21,22],[5,4,0,13,14,15,3,23]],![[6,5,4,0],[6,7,8,9,1],[6,5,4,0,2],[6,5,4,0,13,14,15,3],[6,5,4],[6,5],[6],[6,7],[6,7,8],[6,7,8,9],[6,7,8,9,1,10],[6,5,4,0,2,12,11],[6,5,4,0,2,12],[6,5,4,0,13],[6,5,4,0,13,14],[6,5,4,0,13,14,15],[6,7,8,9,1,16],[6,7,8,9,1,16,17],[6,5,4,0,2,18],[6,5,4,0,2,18,19],[6,5,4,0,2,18,19,20],[6,5,4,0,2,18,19,20,21],[6,5,4,0,2,18,19,20,21,22],[6,5,4,0,13,14,15,3,23]],![[7,6,5,4,0],[7,8,9,1],[7,6,5,4,0,2],[7,8,9,1,16,17,3],[7,6,5,4],[7,6,5],[7,6],[7],[7,8],[7,8,9],[7,8,9,1,10],[7,8,9,1,10,11],[7,6,5,4,0,2,12],[7,6,5,4,0,13],[7,6,5,4,0,13,14],[7,6,5,4,0,13,14,15],[7,8,9,1,16],[7,8,9,1,16,17],[7,6,5,4,0,2,18],[7,6,5,4,0,2,18,19],[7,6,5,4,0,2,18,19,20],[7,6,5,4,0,2,18,19,20,21],[7,8,9,1,16,17,3,23,22],[7,8,9,1,16,17,3,23]],![[8,7,6,5,4,0],[8,9,1],[8,7,6,5,4,0,2],[8,9,1,16,17,3],[8,7,6,5,4],[8,7,6,5],[8,7,6],[8,7],[8],[8,9],[8,9,1,10],[8,9,1,10,11],[8,9,1,10,11,12],[8,7,6,5,4,0,13],[8,7,6,5,4,0,13,14],[8,9,1,16,17,3,15],[8,9,1,16],[8,9,1,16,17],[8,7,6,5,4,0,2,18],[8,7,6,5,4,0,2,18,19],[8,7,6,5,4,0,2,18,19,20],[8,9,1,16,17,3,23,22,21],[8,9,1,16,17,3,23,22],[8,9,1,16,17,3,23]],![[9,1,10,11,12,2,0],[9,1],[9,1,10,11,12,2],[9,1,16,17,3],[9,8,7,6,5,4],[9,8,7,6,5],[9,8,7,6],[9,8,7],[9,8],[9],[9,1,10],[9,1,10,11],[9,1,10,11,12],[9,1,10,11,12,2,0,13],[9,1,16,17,3,15,14],[9,1,16,17,3,15],[9,1,16],[9,1,16,17],[9,1,10,11,12,2,18],[9,1,10,11,12,2,18,19],[9,1,10,11,12,2,18,19,20],[9,1,16,17,3,23,22,21],[9,1,16,17,3,23,22],[9,1,16,17,3,23]],![[10,11,12,2,0],[10,1],[10,11,12,2],[10,1,16,17,3],[10,11,12,2,0,4],[10,1,9,8,7,6,5],[10,1,9,8,7,6],[10,1,9,8,7],[10,1,9,8],[10,1,9],[10],[10,11],[10,11,12],[10,11,12,2,0,13],[10,1,16,17,3,15,14],[10,1,16,17,3,15],[10,1,16],[10,1,16,17],[10,11,12,2,18],[10,11,12,2,18,19],[10,11,12,2,18,19,20],[10,1,16,17,3,23,22,21],[10,1,16,17,3,23,22],[10,1,16,17,3,23]],![[11,12,2,0],[11,10,1],[11,12,2],[11,10,1,16,17,3],[11,12,2,0,4],[11,12,2,0,4,5],[11,10,1,9,8,7,6],[11,10,1,9,8,7],[11,10,1,9,8],[11,10,1,9],[11,10],[11],[11,12],[11,12,2,0,13],[11,12,2,0,13,14],[11,10,1,16,17,3,15],[11,10,1,16],[11,10,1,16,17],[11,12,2,18],[11,12,2,18,19],[11,12,2,18,19,20],[11,12,2,18,19,20,21],[11,10,1,16,17,3,23,22],[11,10,1,16,17,3,23]],![[12,2,0],[12,11,10,1],[12,2],[12,2,0,13,14,15,3],[12,2,0,4],[12,2,0,4,5],[12,2,0,4,5,6],[12,2,0,4,5,6,7],[12,11,10,1,9,8],[12,11,10,1,9],[12,11,10],[12,11],[12],[12,2,0,13],[12,2,0,13,14],[12,2,0,13,14,15],[12,11,10,1,16],[12,11,10,1,16,17],[12,2,18],[12,2,18,19],[12,2,18,19,20],[12,2,18,19,20,21],[12,2,18,19,20,21,22],[12,2,0,13,14,15,3,23]],![[13,0],[13,0,2,12,11,10,1],[13,0,2],[13,14,15,3],[13,0,4],[13,0,4,5],[13,0,4,5,6],[13,0,4,5,6,7],[13,0,4,5,6,7,8],[13,0,2,12,11,10,1,9],[13,0,2,12,11,10],[13,0,2,12,11],[13,0,2,12],[13],[13,14],[13,14,15],[13,14,15,3,17,16],[13,14,15,3,17],[13,0,2,18],[13,0,2,18,19],[13,0,2,18,19,20],[13,0,2,18,19,20,21],[13,14,15,3,23,22],[13,14,15,3,23]],![[14,13,0],[14,15,3,17,16,1],[14,13,0,2],[14,15,3],[14,13,0,4],[14,13,0,4,5],[14,13,0,4,5,6],[14,13,0,4,5,6,7],[14,13,0,4,5,6,7,8],[14,15,3,17,16,1,9],[14,13,0,2,12,11,10],[14,13,0,2,12,11],[14,13,0,2,12],[14,13],[14],[14,15],[14,15,3,17,16],[14,15,3,17],[14,13,0,2,18],[14,13,0,2,18,19],[14,13,0,2,18,19,20],[14,15,3,23,22,21],[14,15,3,23,22],[14,15,3,23]],![[15,14,13,0],[15,3,17,16,1],[15,14,13,0,2],[15,3],[15,14,13,0,4],[15,14,13,0,4,5],[15,14,13,0,4,5,6],[15,3,17,16,1,9,8,7],[15,3,17,16,1,9,8],[15,3,17,16,1,9],[15,3,17,16,1,10],[15,3,17,16,1,10,11],[15,14,13,0,2,12],[15,14,13],[15,14],[15],[15,3,17,16],[15,3,17],[15,14,13,0,2,18],[15,3,23,22,21,20,19],[15,3,23,22,21,20],[15,3,23,22,21],[15,3,23,22],[15,3,23]],![[16,1,10,11,12,2,0],[16,1],[16,1,10,11,12,2],[16,17,3],[16,1,9,8,7,6,5,4],[16,1,9,8,7,6,5],[16,1,9,8,7,6],[16,1,9,8,7],[16,1,9,8],[16,1,9],[16,1,10],[16,1,10,11],[16,1,10,11,12],[16,17,3,15,14,13],[16,17,3,15,14],[16,17,3,15],[16],[16,17],[16,1,10,11,12,2,18],[16,1,10,11,12,2,18,19],[16,17,3,23,22,21,20],[16,17,3,23,22,21],[16,17,3,23,22],[16,17,3,23]],![[17,3,15,14,13,0],[17,16,1],[17,3,15,14,13,0,2],[17,3],[17,3,15,14,13,0,4],[17,3,15,14,13,0,4,5],[17,16,1,9,8,7,6],[17,16,1,9,8,7],[17,16,1,9,8],[17,16,1,9],[17,16,1,10],[17,16,1,10,11],[17,16,1,10,11,12],[17,3,15,14,13],[17,3,15,14],[17,3,15],[17,16],[17],[17,3,15,14,13,0,2,18],[17,3,23,22,21,20,19],[17,3,23,22,21,20],[17,3,23,22,21],[17,3,23,22],[17,3,23]],![[18,2,0],[18,2,12,11,10,1],[18,2],[18,2,0,13,14,15,3],[18,2,0,4],[18,2,0,4,5],[18,2,0,4,5,6],[18,2,0,4,5,6,7],[18,2,0,4,5,6,7,8],[18,2,12,11,10,1,9],[18,2,12,11,10],[18,2,12,11],[18,2,12],[18,2,0,13],[18,2,0,13,14],[18,2,0,13,14,15],[18,2,12,11,10,1,16],[18,2,0,13,14,15,3,17],[18],[18,19],[18,19,20],[18,19,20,21],[18,19,20,21,22],[18,19,20,21,22,23]],![[19,18,2,0],[19,18,2,12,11,10,1],[19,18,2],[19,20,21,22,23,3],[19,18,2,0,4],[19,18,2,0,4,5],[19,18,2,0,4,5,6],[19,18,2,0,4,5,6,7],[19,18,2,0,4,5,6,7,8],[19,18,2,12,11,10,1,9],[19,18,2,12,11,10],[19,18,2,12,11],[19,18,2,12],[19,18,2,0,13],[19,18,2,0,13,14],[19,18,2,0,13,14,15],[19,18,2,12,11,10,1,16],[19,20,21,22,23,3,17],[19,18],[19],[19,20],[19,20,21],[19,20,21,22],[19,20,21,22,23]],![[20,19,18,2,0],[20,19,18,2,12,11,10,1],[20,19,18,2],[20,21,22,23,3],[20,19,18,2,0,4],[20,19,18,2,0,4,5],[20,19,18,2,0,4,5,6],[20,19,18,2,0,4,5,6,7],[20,19,18,2,0,4,5,6,7,8],[20,19,18,2,12,11,10,1,9],[20,19,18,2,12,11,10],[20,19,18,2,12,11],[20,19,18,2,12],[20,19,18,2,0,13],[20,19,18,2,0,13,14],[20,21,22,23,3,15],[20,21,22,23,3,17,16],[20,21,22,23,3,17],[20,19,18],[20,19],[20],[20,21],[20,21,22],[20,21,22,23]],![[21,20,19,18,2,0],[21,22,23,3,17,16,1],[21,20,19,18,2],[21,22,23,3],[21,20,19,18,2,0,4],[21,20,19,18,2,0,4,5],[21,20,19,18,2,0,4,5,6],[21,20,19,18,2,0,4,5,6,7],[21,22,23,3,17,16,1,9,8],[21,22,23,3,17,16,1,9],[21,20,19,18,2,12,11,10],[21,20,19,18,2,12,11],[21,20,19,18,2,12],[21,20,19,18,2,0,13],[21,22,23,3,15,14],[21,22,23,3,15],[21,22,23,3,17,16],[21,22,23,3,17],[21,20,19,18],[21,20,19],[21,20],[21],[21,22],[21,22,23]],![[22,21,20,19,18,2,0],[22,23,3,17,16,1],[22,21,20,19,18,2],[22,23,3],[22,21,20,19,18,2,0,4],[22,21,20,19,18,2,0,4,5],[22,21,20,19,18,2,0,4,5,6],[22,23,3,17,16,1,9,8,7],[22,23,3,17,16,1,9,8],[22,23,3,17,16,1,9],[22,23,3,17,16,1,10],[22,21,20,19,18,2,12,11],[22,21,20,19,18,2,12],[22,23,3,15,14,13],[22,23,3,15,14],[22,23,3,15],[22,23,3,17,16],[22,23,3,17],[22,21,20,19,18],[22,21,20,19],[22,21,20],[22,21],[22],[22,23]],![[23,3,15,14,13,0],[23,3,17,16,1],[23,3,15,14,13,0,2],[23,3],[23,3,15,14,13,0,4],[23,3,15,14,13,0,4,5],[23,3,15,14,13,0,4,5,6],[23,3,17,16,1,9,8,7],[23,3,17,16,1,9,8],[23,3,17,16,1,9],[23,3,17,16,1,10],[23,3,17,16,1,10,11],[23,3,15,14,13,0,2,12],[23,3,15,14,13],[23,3,15,14],[23,3,15],[23,3,17,16],[23,3,17],[23,22,21,20,19,18],[23,22,21,20,19],[23,22,21,20],[23,22,21],[23,22],[23]]]
def oracle (u v : Fin 24) : Option (List (Fin 24)) := some (paths u v)
def distance : Fin 24 → Fin 24 → ℕ := ![![0,5,1,4,1,2,3,4,5,6,4,3,2,1,2,3,6,5,2,3,4,5,6,5],![5,0,4,3,6,5,4,3,2,1,1,2,3,6,5,4,1,2,5,6,7,6,5,4],![1,4,0,5,2,3,4,5,6,5,3,2,1,2,3,4,5,6,1,2,3,4,5,6],![4,3,5,0,5,6,7,6,5,4,4,5,6,3,2,1,2,1,6,5,4,3,2,1],![1,6,2,5,0,1,2,3,4,5,5,4,3,2,3,4,7,6,3,4,5,6,7,6],![2,5,3,6,1,0,1,2,3,4,6,5,4,3,4,5,6,7,4,5,6,7,8,7],![3,4,4,7,2,1,0,1,2,3,5,6,5,4,5,6,5,6,5,6,7,8,9,8],![4,3,5,6,3,2,1,0,1,2,4,5,6,5,6,7,4,5,6,7,8,9,8,7],![5,2,6,5,4,3,2,1,0,1,3,4,5,6,7,6,3,4,7,8,9,8,7,6],![6,1,5,4,5,4,3,2,1,0,2,3,4,7,6,5,2,3,6,7,8,7,6,5],![4,1,3,4,5,6,5,4,3,2,0,1,2,5,6,5,2,3,4,5,6,7,6,5],![3,2,2,5,4,5,6,5,4,3,1,0,1,4,5,6,3,4,3,4,5,6,7,6],![2,3,1,6,3,4,5,6,5,4,2,1,0,3,4,5,4,5,2,3,4,5,6,7],![1,6,2,3,2,3,4,5,6,7,5,4,3,0,1,2,5,4,3,4,5,6,5,4],![2,5,3,2,3,4,5,6,7,6,6,5,4,1,0,1,4,3,4,5,6,5,4,3],![3,4,4,1,4,5,6,7,6,5,5,6,5,2,1,0,3,2,5,6,5,4,3,2],![6,1,5,2,7,6,5,4,3,2,2,3,4,5,4,3,0,1,6,7,6,5,4,3],![5,2,6,1,6,7,6,5,4,3,3,4,5,4,3,2,1,0,7,6,5,4,3,2],![2,5,1,6,3,4,5,6,7,6,4,3,2,3,4,5,6,7,0,1,2,3,4,5],![3,6,2,5,4,5,6,7,8,7,5,4,3,4,5,6,7,6,1,0,1,2,3,4],![4,7,3,4,5,6,7,8,9,8,6,5,4,5,6,5,6,5,2,1,0,1,2,3],![5,6,4,3,6,7,8,9,8,7,7,6,5,6,5,4,5,4,3,2,1,0,1,2],![6,5,5,2,7,8,9,8,7,6,6,7,6,5,4,3,4,3,4,3,2,1,0,1],![5,4,6,1,6,7,8,7,6,5,5,6,7,4,3,2,3,2,5,4,3,2,1,0]]
def lengths (u v : Fin 24) : Option ℕ := some (distance u v)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem neighbors_valid : ∀ u v, v∈neighbors u → H.Adj u v := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem path_row0 : ∀ v : Fin 24, OldPathValid H 0 v (paths 0 v) := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem path_row1 : ∀ v : Fin 24, OldPathValid H 1 v (paths 1 v) := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem path_row2 : ∀ v : Fin 24, OldPathValid H 2 v (paths 2 v) := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem path_row3 : ∀ v : Fin 24, OldPathValid H 3 v (paths 3 v) := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem path_row4 : ∀ v : Fin 24, OldPathValid H 4 v (paths 4 v) := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem path_row5 : ∀ v : Fin 24, OldPathValid H 5 v (paths 5 v) := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem path_row6 : ∀ v : Fin 24, OldPathValid H 6 v (paths 6 v) := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem path_row7 : ∀ v : Fin 24, OldPathValid H 7 v (paths 7 v) := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem path_row8 : ∀ v : Fin 24, OldPathValid H 8 v (paths 8 v) := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem path_row9 : ∀ v : Fin 24, OldPathValid H 9 v (paths 9 v) := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem path_row10 : ∀ v : Fin 24, OldPathValid H 10 v (paths 10 v) := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem path_row11 : ∀ v : Fin 24, OldPathValid H 11 v (paths 11 v) := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem path_row12 : ∀ v : Fin 24, OldPathValid H 12 v (paths 12 v) := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem path_row13 : ∀ v : Fin 24, OldPathValid H 13 v (paths 13 v) := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem path_row14 : ∀ v : Fin 24, OldPathValid H 14 v (paths 14 v) := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem path_row15 : ∀ v : Fin 24, OldPathValid H 15 v (paths 15 v) := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem path_row16 : ∀ v : Fin 24, OldPathValid H 16 v (paths 16 v) := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem path_row17 : ∀ v : Fin 24, OldPathValid H 17 v (paths 17 v) := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem path_row18 : ∀ v : Fin 24, OldPathValid H 18 v (paths 18 v) := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem path_row19 : ∀ v : Fin 24, OldPathValid H 19 v (paths 19 v) := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem path_row20 : ∀ v : Fin 24, OldPathValid H 20 v (paths 20 v) := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem path_row21 : ∀ v : Fin 24, OldPathValid H 21 v (paths 21 v) := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem path_row22 : ∀ v : Fin 24, OldPathValid H 22 v (paths 22 v) := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem path_row23 : ∀ v : Fin 24, OldPathValid H 23 v (paths 23 v) := by decide
theorem oracle_valid : OracleValid H oracle := by
  intro u v
  change OldPathValid H u v (paths u v)
  fin_cases u
  · exact path_row0 v
  · exact path_row1 v
  · exact path_row2 v
  · exact path_row3 v
  · exact path_row4 v
  · exact path_row5 v
  · exact path_row6 v
  · exact path_row7 v
  · exact path_row8 v
  · exact path_row9 v
  · exact path_row10 v
  · exact path_row11 v
  · exact path_row12 v
  · exact path_row13 v
  · exact path_row14 v
  · exact path_row15 v
  · exact path_row16 v
  · exact path_row17 v
  · exact path_row18 v
  · exact path_row19 v
  · exact path_row20 v
  · exact path_row21 v
  · exact path_row22 v
  · exact path_row23 v

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem path_lengths : ∀ u v : Fin 24, (paths u v).length-1=distance u v := by decide
theorem lengths_valid : LengthSummaryValid oracle lengths := by
  intro u v d hd
  refine ⟨paths u v,rfl,?_⟩
  change some (distance u v)=some d at hd
  exact (path_lengths u v).trans (Option.some.inj hd)

def S : Finset (Fin 24) := {1, 9, 10, 16}
def rootM (other : Fin 24) : Fin 12 → Option (Fin 24) :=
  rowRootAssignment center anchor other
def allow (A : Fin 12 → Fin 24) (p : OverlapPattern) : Bool := patternMatePhase (phase A) p
def prune (state : PartialState (Fin 24)) : Bool := allNecessaryPrune neighbors anchor lengths state
def stream (other : Fin 24) : List (PartialState (Fin 24)) :=
  enumerateFilteredStates allow prune S (rootM other) faces

def portP : Fin 24 := 9
def portQ : Fin 24 := 16
def centerFace : Fin 3 := 0
def centerPos : Fin 12 := 5
theorem centerFace_eq : indexed centerFace centerPos=center := by decide
theorem centerMate_eq : phaseNeighbor (fun i => indexed centerFace i) (stored centerFace) centerPos=anchor := by decide
set_option maxRecDepth 100000 in
theorem faces_cover : supportAfter S faces=Finset.univ := by decide
theorem root_supportP : rowRootSupport center anchor portP portQ=S := by decide
theorem root_supportQ : rowRootSupport center anchor portQ portP=S := by decide
theorem adj_anchor : H.Adj center anchor := by decide
theorem adj_portP : H.Adj center portP := by decide
theorem adj_portQ : H.Adj center portQ := by decide
theorem anchor_ne_portP : anchor≠portP := by decide
theorem anchor_ne_portQ : anchor≠portQ := by decide
theorem ports_ne : portP≠portQ := by decide

def expected9 : List (PartialState (Fin 24)) := [(Finset.univ,![some 1,some 10,none,none,none,none,none,none,none,none,some 8,some 9]),(Finset.univ,![some 1,some 10,none,none,none,none,some 21,some 20,none,none,some 8,some 9]),(Finset.univ,![some 1,some 10,some 11,some 12,none,none,none,none,none,none,some 8,some 9]),(Finset.univ,![some 1,some 10,none,none,none,none,none,none,some 6,some 7,some 8,some 9])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem stream9_exact : stream 9=expected9 := by decide
def input9 : List Char := "N70123456789ABCDEFGHIJKLMNQRSTUVWXCG02CBAQRSTLMN3FEDN50123456789ABCDEFGHIJKLMNSTUVWXN60123456789ABCDEFGHIJKLMNQRSTUV".toList
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem leaves9_checked : foldStates (fun state => checkLeaf (RowTargets.targets.drop 2)
    (extensionEdges edges (cycleLabel state.2)) [] (cycleLabel state.2)) expected9 input9=some [] := by decide
theorem enumeration9_checked : checkEnumeration (RowTargets.targets.drop 2)
    edges [] allow prune S (rootM 9) faces input9=some [] := by
  rw [checkEnumeration,←foldFilteredEnumeration_eq,show enumerateFilteredStates allow prune S (rootM 9) faces=expected9 from stream9_exact]
  exact leaves9_checked

def expected16 : List (PartialState (Fin 24)) := [(Finset.univ,![some 1,some 10,none,none,none,none,none,none,none,none,some 17,some 16]),(Finset.univ,![some 1,some 10,none,none,none,none,none,none,some 15,some 3,some 17,some 16]),(Finset.univ,![some 1,some 10,some 11,some 12,none,none,none,none,none,none,some 17,some 16])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem stream16_exact : stream 16=expected16 := by decide
def input16 : List Char := "CW04567891GHXWVUTSRQABC2IJKLMN3FEDN80123456789ABCDEFGHIJKLMNVUTSRQCG2CSTUVWXH3NMLKJI".toList
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem leaves16_checked : foldStates (fun state => checkLeaf (RowTargets.targets.drop 2)
    (extensionEdges edges (cycleLabel state.2)) [] (cycleLabel state.2)) expected16 input16=some [] := by decide
theorem enumeration16_checked : checkEnumeration (RowTargets.targets.drop 2)
    edges [] allow prune S (rootM 16) faces input16=some [] := by
  rw [checkEnumeration,←foldFilteredEnumeration_eq,show enumerateFilteredStates allow prune S (rootM 16) faces=expected16 from stream16_exact]
  exact leaves16_checked

#print axioms oracle_valid
#print axioms enumeration9_checked
#print axioms enumeration16_checked
end ThetaFiveMissing.RowData01
