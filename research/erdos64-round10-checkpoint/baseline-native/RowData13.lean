import RowTargets
import FiniteGraphHelpers
import OddAllPrunes
import OddRowRoots
import OddSupportChoice
import OddPhaseConstraints

namespace ThetaFiveMissing.RowData13
open SimpleGraph Function OddContact DistinctSupportIncidence
open Fin.NatCast

def edges : List (ℕ × ℕ) := [(0,4),(0,10),(0,13),(1,9),(1,12),(1,14),(2,11),(2,12),(2,18),(3,13),(3,17),(3,23),(4,5),(5,6),(6,7),(7,8),(8,9),(8,31),(10,11),(12,24),(14,15),(15,16),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23),(24,25),(25,26),(26,27),(27,28),(28,29),(29,30),(30,31)]
abbrev H := OddContact.natEdgeGraph 32 edges
def center : Fin 32 := 3
def anchor : Fin 32 := 13
def neighbors : Fin 32 → Finset (Fin 32) := ![{4,10,13},{9,12,14},{11,12,18},{13,17,23},{0,5},{4,6},{5,7},{6,8},{7,9,31},{1,8},{0,11},{2,10},{1,2,24},{0,3},{1,15},{14,16},{15,17},{3,16},{2,19},{18,20},{19,21},{20,22},{21,23},{3,22},{12,25},{24,26},{25,27},{26,28},{27,29},{28,30},{29,31},{8,30}]

def face0Labels : Fin 12 → Fin 32 := ![0,10,11,2,12,1,14,15,16,17,3,13]
def face0 : (cycleGraph 12).Copy H :=
  copyOfNext (n := 10) H face0Labels (by decide) (by decide)

def face1Labels : Fin 12 → Fin 32 := ![0,10,11,2,18,19,20,21,22,23,3,13]
def face1 : (cycleGraph 12).Copy H :=
  copyOfNext (n := 10) H face1Labels (by decide) (by decide)

def face2Labels : Fin 12 → Fin 32 := ![0,4,5,6,7,8,9,1,12,2,11,10]
def face2 : (cycleGraph 12).Copy H :=
  copyOfNext (n := 10) H face2Labels (by decide) (by decide)

def face3Labels : Fin 12 → Fin 32 := ![1,9,8,31,30,29,28,27,26,25,24,12]
def face3 : (cycleGraph 12).Copy H :=
  copyOfNext (n := 10) H face3Labels (by decide) (by decide)

def indexed : Fin 4 → (cycleGraph 12).Copy H := ![face0,face1,face2,face3]
def copies : List ((cycleGraph 12).Copy H) := [face0,face1,face2,face3]
def faces : List (Fin 12 → Fin 32) := faceFunctions copies
def links : List (PhaseConstraint 4) := [(0,3,1,3),(2,5,3,2)]
def stored : Fin 4 → Fin 2 := ![0,0,1,1]
set_option maxRecDepth 100000 in
theorem links_shared : ∀ c∈links, SharedPhaseConstraint (fun a i => indexed a i) c := by
  unfold SharedPhaseConstraint
  decide
set_option maxRecDepth 100000 in
theorem phases_unique : ∀ sigma : Fin 4 → Fin 2,
    phaseConstraintsBool (fun a i => indexed a i) links sigma=true → sigma=stored := by decide

def phase (A : Fin 12 → Fin 32) : Fin 2 := if A=face0Labels then 0 else (if A=face1Labels then 0 else (if A=face2Labels then 1 else (if A=face3Labels then 1 else (0))))

set_option maxRecDepth 100000 in
theorem phase_binding : ∀ a, phase (fun i => indexed a i)=stored a := by decide
theorem copies_indexed : ∀ A∈copies, ∃ a : Fin 4, A=indexed a := by
  intro A hA
  simp only [copies,List.mem_cons,List.not_mem_nil,or_false] at hA
  rcases hA with rfl | rfl | rfl | rfl
  · exact ⟨0,rfl⟩
  · exact ⟨1,rfl⟩
  · exact ⟨2,rfl⟩
  · exact ⟨3,rfl⟩

private theorem family_ne01 : Set.range face0≠Set.range face1 := by
  intro h
  have hy : (12 : Fin 32)∈Set.range face0 := by decide
  have hn : (12 : Fin 32)∉Set.range face1 := by decide
  rw [h] at hy
  exact hn hy

private theorem family_ne02 : Set.range face0≠Set.range face2 := by
  intro h
  have hy : (14 : Fin 32)∈Set.range face0 := by decide
  have hn : (14 : Fin 32)∉Set.range face2 := by decide
  rw [h] at hy
  exact hn hy

private theorem family_ne12 : Set.range face1≠Set.range face2 := by
  intro h
  have hy : (18 : Fin 32)∈Set.range face1 := by decide
  have hn : (18 : Fin 32)∉Set.range face2 := by decide
  rw [h] at hy
  exact hn hy

def supportVertex : Fin 32 := 0
def family : SupportFamily H supportVertex 3 :=
  familyOfTriple face0 face1 face2 (by decide) (by decide) (by decide) family_ne01 family_ne02 family_ne12
def known : Fin 2 → (cycleGraph 12).Copy H := ![face0,face1]
theorem known_at_center : ∀ A∈copies, center∈Set.range A →
    ∃ j : Fin 2, Set.range A=Set.range (known j) := by
  intro A hA hm
  simp only [copies,List.mem_cons,List.not_mem_nil,or_false] at hA
  rcases hA with rfl | rfl | rfl | rfl
  · exact ⟨0,rfl⟩
  · exact ⟨1,rfl⟩
  · exact False.elim ((by decide : center∉Set.range face2) hm)
  · exact False.elim ((by decide : center∉Set.range face3) hm)

def paths : Fin 32 → Fin 32 → List (Fin 32) := ![![[0],[0,10,11,2,12,1],[0,10,11,2],[0,13,3],[0,4],[0,4,5],[0,4,5,6],[0,4,5,6,7],[0,4,5,6,7,8],[0,4,5,6,7,8,9],[0,10],[0,10,11],[0,10,11,2,12],[0,13],[0,10,11,2,12,1,14],[0,13,3,17,16,15],[0,13,3,17,16],[0,13,3,17],[0,10,11,2,18],[0,10,11,2,18,19],[0,10,11,2,18,19,20],[0,13,3,23,22,21],[0,13,3,23,22],[0,13,3,23],[0,10,11,2,12,24],[0,10,11,2,12,24,25],[0,10,11,2,12,24,25,26],[0,10,11,2,12,24,25,26,27],[0,4,5,6,7,8,31,30,29,28],[0,4,5,6,7,8,31,30,29],[0,4,5,6,7,8,31,30],[0,4,5,6,7,8,31]],![[1,12,2,11,10,0],[1],[1,12,2],[1,14,15,16,17,3],[1,9,8,7,6,5,4],[1,9,8,7,6,5],[1,9,8,7,6],[1,9,8,7],[1,9,8],[1,9],[1,12,2,11,10],[1,12,2,11],[1,12],[1,12,2,11,10,0,13],[1,14],[1,14,15],[1,14,15,16],[1,14,15,16,17],[1,12,2,18],[1,12,2,18,19],[1,12,2,18,19,20],[1,12,2,18,19,20,21],[1,12,2,18,19,20,21,22],[1,14,15,16,17,3,23],[1,12,24],[1,12,24,25],[1,12,24,25,26],[1,12,24,25,26,27],[1,9,8,31,30,29,28],[1,9,8,31,30,29],[1,9,8,31,30],[1,9,8,31]],![[2,11,10,0],[2,12,1],[2],[2,11,10,0,13,3],[2,11,10,0,4],[2,11,10,0,4,5],[2,11,10,0,4,5,6],[2,12,1,9,8,7],[2,12,1,9,8],[2,12,1,9],[2,11,10],[2,11],[2,12],[2,11,10,0,13],[2,12,1,14],[2,12,1,14,15],[2,12,1,14,15,16],[2,11,10,0,13,3,17],[2,18],[2,18,19],[2,18,19,20],[2,18,19,20,21],[2,18,19,20,21,22],[2,11,10,0,13,3,23],[2,12,24],[2,12,24,25],[2,12,24,25,26],[2,12,24,25,26,27],[2,12,24,25,26,27,28],[2,12,1,9,8,31,30,29],[2,12,1,9,8,31,30],[2,12,1,9,8,31]],![[3,13,0],[3,17,16,15,14,1],[3,13,0,10,11,2],[3],[3,13,0,4],[3,13,0,4,5],[3,13,0,4,5,6],[3,13,0,4,5,6,7],[3,13,0,4,5,6,7,8],[3,17,16,15,14,1,9],[3,13,0,10],[3,13,0,10,11],[3,13,0,10,11,2,12],[3,13],[3,17,16,15,14],[3,17,16,15],[3,17,16],[3,17],[3,13,0,10,11,2,18],[3,23,22,21,20,19],[3,23,22,21,20],[3,23,22,21],[3,23,22],[3,23],[3,13,0,10,11,2,12,24],[3,13,0,10,11,2,12,24,25],[3,13,0,10,11,2,12,24,25,26],[3,13,0,10,11,2,12,24,25,26,27],[3,13,0,4,5,6,7,8,31,30,29,28],[3,13,0,4,5,6,7,8,31,30,29],[3,13,0,4,5,6,7,8,31,30],[3,13,0,4,5,6,7,8,31]],![[4,0],[4,0,10,11,2,12,1],[4,0,10,11,2],[4,0,13,3],[4],[4,5],[4,5,6],[4,5,6,7],[4,5,6,7,8],[4,5,6,7,8,9],[4,0,10],[4,0,10,11],[4,0,10,11,2,12],[4,0,13],[4,0,10,11,2,12,1,14],[4,0,13,3,17,16,15],[4,0,13,3,17,16],[4,0,13,3,17],[4,0,10,11,2,18],[4,0,10,11,2,18,19],[4,0,10,11,2,18,19,20],[4,0,13,3,23,22,21],[4,0,13,3,23,22],[4,0,13,3,23],[4,0,10,11,2,12,24],[4,0,10,11,2,12,24,25],[4,0,10,11,2,12,24,25,26],[4,0,10,11,2,12,24,25,26,27],[4,5,6,7,8,31,30,29,28],[4,5,6,7,8,31,30,29],[4,5,6,7,8,31,30],[4,5,6,7,8,31]],![[5,4,0],[5,6,7,8,9,1],[5,4,0,10,11,2],[5,4,0,13,3],[5,4],[5],[5,6],[5,6,7],[5,6,7,8],[5,6,7,8,9],[5,4,0,10],[5,4,0,10,11],[5,4,0,10,11,2,12],[5,4,0,13],[5,6,7,8,9,1,14],[5,4,0,13,3,17,16,15],[5,4,0,13,3,17,16],[5,4,0,13,3,17],[5,4,0,10,11,2,18],[5,4,0,10,11,2,18,19],[5,4,0,10,11,2,18,19,20],[5,4,0,13,3,23,22,21],[5,4,0,13,3,23,22],[5,4,0,13,3,23],[5,4,0,10,11,2,12,24],[5,4,0,10,11,2,12,24,25],[5,4,0,10,11,2,12,24,25,26],[5,6,7,8,31,30,29,28,27],[5,6,7,8,31,30,29,28],[5,6,7,8,31,30,29],[5,6,7,8,31,30],[5,6,7,8,31]],![[6,5,4,0],[6,7,8,9,1],[6,5,4,0,10,11,2],[6,5,4,0,13,3],[6,5,4],[6,5],[6],[6,7],[6,7,8],[6,7,8,9],[6,5,4,0,10],[6,5,4,0,10,11],[6,7,8,9,1,12],[6,5,4,0,13],[6,7,8,9,1,14],[6,7,8,9,1,14,15],[6,5,4,0,13,3,17,16],[6,5,4,0,13,3,17],[6,5,4,0,10,11,2,18],[6,5,4,0,10,11,2,18,19],[6,5,4,0,10,11,2,18,19,20],[6,5,4,0,13,3,23,22,21],[6,5,4,0,13,3,23,22],[6,5,4,0,13,3,23],[6,7,8,9,1,12,24],[6,7,8,9,1,12,24,25],[6,7,8,9,1,12,24,25,26],[6,7,8,31,30,29,28,27],[6,7,8,31,30,29,28],[6,7,8,31,30,29],[6,7,8,31,30],[6,7,8,31]],![[7,6,5,4,0],[7,8,9,1],[7,8,9,1,12,2],[7,6,5,4,0,13,3],[7,6,5,4],[7,6,5],[7,6],[7],[7,8],[7,8,9],[7,6,5,4,0,10],[7,6,5,4,0,10,11],[7,8,9,1,12],[7,6,5,4,0,13],[7,8,9,1,14],[7,8,9,1,14,15],[7,8,9,1,14,15,16],[7,6,5,4,0,13,3,17],[7,8,9,1,12,2,18],[7,8,9,1,12,2,18,19],[7,8,9,1,12,2,18,19,20],[7,6,5,4,0,13,3,23,22,21],[7,6,5,4,0,13,3,23,22],[7,6,5,4,0,13,3,23],[7,8,9,1,12,24],[7,8,9,1,12,24,25],[7,8,9,1,12,24,25,26],[7,8,31,30,29,28,27],[7,8,31,30,29,28],[7,8,31,30,29],[7,8,31,30],[7,8,31]],![[8,7,6,5,4,0],[8,9,1],[8,9,1,12,2],[8,7,6,5,4,0,13,3],[8,7,6,5,4],[8,7,6,5],[8,7,6],[8,7],[8],[8,9],[8,7,6,5,4,0,10],[8,9,1,12,2,11],[8,9,1,12],[8,7,6,5,4,0,13],[8,9,1,14],[8,9,1,14,15],[8,9,1,14,15,16],[8,9,1,14,15,16,17],[8,9,1,12,2,18],[8,9,1,12,2,18,19],[8,9,1,12,2,18,19,20],[8,9,1,12,2,18,19,20,21],[8,7,6,5,4,0,13,3,23,22],[8,7,6,5,4,0,13,3,23],[8,9,1,12,24],[8,9,1,12,24,25],[8,9,1,12,24,25,26],[8,31,30,29,28,27],[8,31,30,29,28],[8,31,30,29],[8,31,30],[8,31]],![[9,1,12,2,11,10,0],[9,1],[9,1,12,2],[9,1,14,15,16,17,3],[9,8,7,6,5,4],[9,8,7,6,5],[9,8,7,6],[9,8,7],[9,8],[9],[9,1,12,2,11,10],[9,1,12,2,11],[9,1,12],[9,1,12,2,11,10,0,13],[9,1,14],[9,1,14,15],[9,1,14,15,16],[9,1,14,15,16,17],[9,1,12,2,18],[9,1,12,2,18,19],[9,1,12,2,18,19,20],[9,1,12,2,18,19,20,21],[9,1,12,2,18,19,20,21,22],[9,1,14,15,16,17,3,23],[9,1,12,24],[9,1,12,24,25],[9,1,12,24,25,26],[9,1,12,24,25,26,27],[9,8,31,30,29,28],[9,8,31,30,29],[9,8,31,30],[9,8,31]],![[10,0],[10,11,2,12,1],[10,11,2],[10,0,13,3],[10,0,4],[10,0,4,5],[10,0,4,5,6],[10,0,4,5,6,7],[10,0,4,5,6,7,8],[10,11,2,12,1,9],[10],[10,11],[10,11,2,12],[10,0,13],[10,11,2,12,1,14],[10,0,13,3,17,16,15],[10,0,13,3,17,16],[10,0,13,3,17],[10,11,2,18],[10,11,2,18,19],[10,11,2,18,19,20],[10,0,13,3,23,22,21],[10,0,13,3,23,22],[10,0,13,3,23],[10,11,2,12,24],[10,11,2,12,24,25],[10,11,2,12,24,25,26],[10,11,2,12,24,25,26,27],[10,11,2,12,24,25,26,27,28],[10,0,4,5,6,7,8,31,30,29],[10,0,4,5,6,7,8,31,30],[10,0,4,5,6,7,8,31]],![[11,10,0],[11,2,12,1],[11,2],[11,10,0,13,3],[11,10,0,4],[11,10,0,4,5],[11,10,0,4,5,6],[11,2,12,1,9,8,7],[11,2,12,1,9,8],[11,2,12,1,9],[11,10],[11],[11,2,12],[11,10,0,13],[11,2,12,1,14],[11,2,12,1,14,15],[11,2,12,1,14,15,16],[11,10,0,13,3,17],[11,2,18],[11,2,18,19],[11,2,18,19,20],[11,2,18,19,20,21],[11,2,18,19,20,21,22],[11,10,0,13,3,23],[11,2,12,24],[11,2,12,24,25],[11,2,12,24,25,26],[11,2,12,24,25,26,27],[11,2,12,24,25,26,27,28],[11,2,12,1,9,8,31,30,29],[11,2,12,1,9,8,31,30],[11,2,12,1,9,8,31]],![[12,2,11,10,0],[12,1],[12,2],[12,1,14,15,16,17,3],[12,2,11,10,0,4],[12,1,9,8,7,6,5],[12,1,9,8,7,6],[12,1,9,8,7],[12,1,9,8],[12,1,9],[12,2,11,10],[12,2,11],[12],[12,2,11,10,0,13],[12,1,14],[12,1,14,15],[12,1,14,15,16],[12,1,14,15,16,17],[12,2,18],[12,2,18,19],[12,2,18,19,20],[12,2,18,19,20,21],[12,2,18,19,20,21,22],[12,1,14,15,16,17,3,23],[12,24],[12,24,25],[12,24,25,26],[12,24,25,26,27],[12,24,25,26,27,28],[12,1,9,8,31,30,29],[12,1,9,8,31,30],[12,1,9,8,31]],![[13,0],[13,0,10,11,2,12,1],[13,0,10,11,2],[13,3],[13,0,4],[13,0,4,5],[13,0,4,5,6],[13,0,4,5,6,7],[13,0,4,5,6,7,8],[13,0,4,5,6,7,8,9],[13,0,10],[13,0,10,11],[13,0,10,11,2,12],[13],[13,3,17,16,15,14],[13,3,17,16,15],[13,3,17,16],[13,3,17],[13,0,10,11,2,18],[13,0,10,11,2,18,19],[13,3,23,22,21,20],[13,3,23,22,21],[13,3,23,22],[13,3,23],[13,0,10,11,2,12,24],[13,0,10,11,2,12,24,25],[13,0,10,11,2,12,24,25,26],[13,0,10,11,2,12,24,25,26,27],[13,0,4,5,6,7,8,31,30,29,28],[13,0,4,5,6,7,8,31,30,29],[13,0,4,5,6,7,8,31,30],[13,0,4,5,6,7,8,31]],![[14,1,12,2,11,10,0],[14,1],[14,1,12,2],[14,15,16,17,3],[14,1,9,8,7,6,5,4],[14,1,9,8,7,6,5],[14,1,9,8,7,6],[14,1,9,8,7],[14,1,9,8],[14,1,9],[14,1,12,2,11,10],[14,1,12,2,11],[14,1,12],[14,15,16,17,3,13],[14],[14,15],[14,15,16],[14,15,16,17],[14,1,12,2,18],[14,1,12,2,18,19],[14,1,12,2,18,19,20],[14,1,12,2,18,19,20,21],[14,15,16,17,3,23,22],[14,15,16,17,3,23],[14,1,12,24],[14,1,12,24,25],[14,1,12,24,25,26],[14,1,12,24,25,26,27],[14,1,9,8,31,30,29,28],[14,1,9,8,31,30,29],[14,1,9,8,31,30],[14,1,9,8,31]],![[15,16,17,3,13,0],[15,14,1],[15,14,1,12,2],[15,16,17,3],[15,16,17,3,13,0,4],[15,14,1,9,8,7,6,5],[15,14,1,9,8,7,6],[15,14,1,9,8,7],[15,14,1,9,8],[15,14,1,9],[15,14,1,12,2,11,10],[15,14,1,12,2,11],[15,14,1,12],[15,16,17,3,13],[15,14],[15],[15,16],[15,16,17],[15,14,1,12,2,18],[15,14,1,12,2,18,19],[15,14,1,12,2,18,19,20],[15,16,17,3,23,22,21],[15,16,17,3,23,22],[15,16,17,3,23],[15,14,1,12,24],[15,14,1,12,24,25],[15,14,1,12,24,25,26],[15,14,1,12,24,25,26,27],[15,14,1,9,8,31,30,29,28],[15,14,1,9,8,31,30,29],[15,14,1,9,8,31,30],[15,14,1,9,8,31]],![[16,17,3,13,0],[16,15,14,1],[16,15,14,1,12,2],[16,17,3],[16,17,3,13,0,4],[16,17,3,13,0,4,5],[16,15,14,1,9,8,7,6],[16,15,14,1,9,8,7],[16,15,14,1,9,8],[16,15,14,1,9],[16,17,3,13,0,10],[16,15,14,1,12,2,11],[16,15,14,1,12],[16,17,3,13],[16,15,14],[16,15],[16],[16,17],[16,15,14,1,12,2,18],[16,15,14,1,12,2,18,19],[16,17,3,23,22,21,20],[16,17,3,23,22,21],[16,17,3,23,22],[16,17,3,23],[16,15,14,1,12,24],[16,15,14,1,12,24,25],[16,15,14,1,12,24,25,26],[16,15,14,1,12,24,25,26,27],[16,15,14,1,9,8,31,30,29,28],[16,15,14,1,9,8,31,30,29],[16,15,14,1,9,8,31,30],[16,15,14,1,9,8,31]],![[17,3,13,0],[17,16,15,14,1],[17,3,13,0,10,11,2],[17,3],[17,3,13,0,4],[17,3,13,0,4,5],[17,3,13,0,4,5,6],[17,3,13,0,4,5,6,7],[17,16,15,14,1,9,8],[17,16,15,14,1,9],[17,3,13,0,10],[17,3,13,0,10,11],[17,16,15,14,1,12],[17,3,13],[17,16,15,14],[17,16,15],[17,16],[17],[17,3,13,0,10,11,2,18],[17,3,23,22,21,20,19],[17,3,23,22,21,20],[17,3,23,22,21],[17,3,23,22],[17,3,23],[17,16,15,14,1,12,24],[17,16,15,14,1,12,24,25],[17,16,15,14,1,12,24,25,26],[17,16,15,14,1,12,24,25,26,27],[17,16,15,14,1,9,8,31,30,29,28],[17,16,15,14,1,9,8,31,30,29],[17,16,15,14,1,9,8,31,30],[17,16,15,14,1,9,8,31]],![[18,2,11,10,0],[18,2,12,1],[18,2],[18,2,11,10,0,13,3],[18,2,11,10,0,4],[18,2,11,10,0,4,5],[18,2,11,10,0,4,5,6],[18,2,12,1,9,8,7],[18,2,12,1,9,8],[18,2,12,1,9],[18,2,11,10],[18,2,11],[18,2,12],[18,2,11,10,0,13],[18,2,12,1,14],[18,2,12,1,14,15],[18,2,12,1,14,15,16],[18,2,11,10,0,13,3,17],[18],[18,19],[18,19,20],[18,19,20,21],[18,19,20,21,22],[18,19,20,21,22,23],[18,2,12,24],[18,2,12,24,25],[18,2,12,24,25,26],[18,2,12,24,25,26,27],[18,2,12,24,25,26,27,28],[18,2,12,1,9,8,31,30,29],[18,2,12,1,9,8,31,30],[18,2,12,1,9,8,31]],![[19,18,2,11,10,0],[19,18,2,12,1],[19,18,2],[19,20,21,22,23,3],[19,18,2,11,10,0,4],[19,18,2,11,10,0,4,5],[19,18,2,11,10,0,4,5,6],[19,18,2,12,1,9,8,7],[19,18,2,12,1,9,8],[19,18,2,12,1,9],[19,18,2,11,10],[19,18,2,11],[19,18,2,12],[19,18,2,11,10,0,13],[19,18,2,12,1,14],[19,18,2,12,1,14,15],[19,18,2,12,1,14,15,16],[19,20,21,22,23,3,17],[19,18],[19],[19,20],[19,20,21],[19,20,21,22],[19,20,21,22,23],[19,18,2,12,24],[19,18,2,12,24,25],[19,18,2,12,24,25,26],[19,18,2,12,24,25,26,27],[19,18,2,12,24,25,26,27,28],[19,18,2,12,1,9,8,31,30,29],[19,18,2,12,1,9,8,31,30],[19,18,2,12,1,9,8,31]],![[20,19,18,2,11,10,0],[20,19,18,2,12,1],[20,19,18,2],[20,21,22,23,3],[20,19,18,2,11,10,0,4],[20,19,18,2,11,10,0,4,5],[20,19,18,2,11,10,0,4,5,6],[20,19,18,2,12,1,9,8,7],[20,19,18,2,12,1,9,8],[20,19,18,2,12,1,9],[20,19,18,2,11,10],[20,19,18,2,11],[20,19,18,2,12],[20,21,22,23,3,13],[20,19,18,2,12,1,14],[20,19,18,2,12,1,14,15],[20,21,22,23,3,17,16],[20,21,22,23,3,17],[20,19,18],[20,19],[20],[20,21],[20,21,22],[20,21,22,23],[20,19,18,2,12,24],[20,19,18,2,12,24,25],[20,19,18,2,12,24,25,26],[20,19,18,2,12,24,25,26,27],[20,19,18,2,12,24,25,26,27,28],[20,19,18,2,12,1,9,8,31,30,29],[20,19,18,2,12,1,9,8,31,30],[20,19,18,2,12,1,9,8,31]],![[21,22,23,3,13,0],[21,20,19,18,2,12,1],[21,20,19,18,2],[21,22,23,3],[21,22,23,3,13,0,4],[21,22,23,3,13,0,4,5],[21,22,23,3,13,0,4,5,6],[21,20,19,18,2,12,1,9,8,7],[21,20,19,18,2,12,1,9,8],[21,20,19,18,2,12,1,9],[21,20,19,18,2,11,10],[21,20,19,18,2,11],[21,20,19,18,2,12],[21,22,23,3,13],[21,20,19,18,2,12,1,14],[21,22,23,3,17,16,15],[21,22,23,3,17,16],[21,22,23,3,17],[21,20,19,18],[21,20,19],[21,20],[21],[21,22],[21,22,23],[21,20,19,18,2,12,24],[21,20,19,18,2,12,24,25],[21,20,19,18,2,12,24,25,26],[21,20,19,18,2,12,24,25,26,27],[21,20,19,18,2,12,24,25,26,27,28],[21,20,19,18,2,12,1,9,8,31,30,29],[21,20,19,18,2,12,1,9,8,31,30],[21,20,19,18,2,12,1,9,8,31]],![[22,23,3,13,0],[22,21,20,19,18,2,12,1],[22,21,20,19,18,2],[22,23,3],[22,23,3,13,0,4],[22,23,3,13,0,4,5],[22,23,3,13,0,4,5,6],[22,23,3,13,0,4,5,6,7],[22,21,20,19,18,2,12,1,9,8],[22,21,20,19,18,2,12,1,9],[22,23,3,13,0,10],[22,21,20,19,18,2,11],[22,21,20,19,18,2,12],[22,23,3,13],[22,23,3,17,16,15,14],[22,23,3,17,16,15],[22,23,3,17,16],[22,23,3,17],[22,21,20,19,18],[22,21,20,19],[22,21,20],[22,21],[22],[22,23],[22,21,20,19,18,2,12,24],[22,21,20,19,18,2,12,24,25],[22,21,20,19,18,2,12,24,25,26],[22,21,20,19,18,2,12,24,25,26,27],[22,21,20,19,18,2,12,24,25,26,27,28],[22,21,20,19,18,2,12,1,9,8,31,30,29],[22,21,20,19,18,2,12,1,9,8,31,30],[22,21,20,19,18,2,12,1,9,8,31]],![[23,3,13,0],[23,3,17,16,15,14,1],[23,3,13,0,10,11,2],[23,3],[23,3,13,0,4],[23,3,13,0,4,5],[23,3,13,0,4,5,6],[23,3,13,0,4,5,6,7],[23,3,13,0,4,5,6,7,8],[23,3,17,16,15,14,1,9],[23,3,13,0,10],[23,3,13,0,10,11],[23,3,13,0,10,11,2,12],[23,3,13],[23,3,17,16,15,14],[23,3,17,16,15],[23,3,17,16],[23,3,17],[23,22,21,20,19,18],[23,22,21,20,19],[23,22,21,20],[23,22,21],[23,22],[23],[23,3,13,0,10,11,2,12,24],[23,3,13,0,10,11,2,12,24,25],[23,3,13,0,10,11,2,12,24,25,26],[23,3,13,0,10,11,2,12,24,25,26,27],[23,3,13,0,4,5,6,7,8,31,30,29,28],[23,3,13,0,4,5,6,7,8,31,30,29],[23,3,13,0,4,5,6,7,8,31,30],[23,3,13,0,4,5,6,7,8,31]],![[24,12,2,11,10,0],[24,12,1],[24,12,2],[24,12,1,14,15,16,17,3],[24,12,2,11,10,0,4],[24,12,1,9,8,7,6,5],[24,12,1,9,8,7,6],[24,12,1,9,8,7],[24,12,1,9,8],[24,12,1,9],[24,12,2,11,10],[24,12,2,11],[24,12],[24,12,2,11,10,0,13],[24,12,1,14],[24,12,1,14,15],[24,12,1,14,15,16],[24,12,1,14,15,16,17],[24,12,2,18],[24,12,2,18,19],[24,12,2,18,19,20],[24,12,2,18,19,20,21],[24,12,2,18,19,20,21,22],[24,12,1,14,15,16,17,3,23],[24],[24,25],[24,25,26],[24,25,26,27],[24,25,26,27,28],[24,25,26,27,28,29],[24,12,1,9,8,31,30],[24,12,1,9,8,31]],![[25,24,12,2,11,10,0],[25,24,12,1],[25,24,12,2],[25,24,12,1,14,15,16,17,3],[25,24,12,2,11,10,0,4],[25,24,12,1,9,8,7,6,5],[25,24,12,1,9,8,7,6],[25,24,12,1,9,8,7],[25,24,12,1,9,8],[25,24,12,1,9],[25,24,12,2,11,10],[25,24,12,2,11],[25,24,12],[25,24,12,2,11,10,0,13],[25,24,12,1,14],[25,24,12,1,14,15],[25,24,12,1,14,15,16],[25,24,12,1,14,15,16,17],[25,24,12,2,18],[25,24,12,2,18,19],[25,24,12,2,18,19,20],[25,24,12,2,18,19,20,21],[25,24,12,2,18,19,20,21,22],[25,24,12,1,14,15,16,17,3,23],[25,24],[25],[25,26],[25,26,27],[25,26,27,28],[25,26,27,28,29],[25,26,27,28,29,30],[25,24,12,1,9,8,31]],![[26,25,24,12,2,11,10,0],[26,25,24,12,1],[26,25,24,12,2],[26,25,24,12,1,14,15,16,17,3],[26,25,24,12,2,11,10,0,4],[26,25,24,12,1,9,8,7,6,5],[26,25,24,12,1,9,8,7,6],[26,25,24,12,1,9,8,7],[26,25,24,12,1,9,8],[26,25,24,12,1,9],[26,25,24,12,2,11,10],[26,25,24,12,2,11],[26,25,24,12],[26,25,24,12,2,11,10,0,13],[26,25,24,12,1,14],[26,25,24,12,1,14,15],[26,25,24,12,1,14,15,16],[26,25,24,12,1,14,15,16,17],[26,25,24,12,2,18],[26,25,24,12,2,18,19],[26,25,24,12,2,18,19,20],[26,25,24,12,2,18,19,20,21],[26,25,24,12,2,18,19,20,21,22],[26,25,24,12,1,14,15,16,17,3,23],[26,25,24],[26,25],[26],[26,27],[26,27,28],[26,27,28,29],[26,27,28,29,30],[26,27,28,29,30,31]],![[27,26,25,24,12,2,11,10,0],[27,26,25,24,12,1],[27,26,25,24,12,2],[27,26,25,24,12,1,14,15,16,17,3],[27,26,25,24,12,2,11,10,0,4],[27,28,29,30,31,8,7,6,5],[27,28,29,30,31,8,7,6],[27,28,29,30,31,8,7],[27,28,29,30,31,8],[27,26,25,24,12,1,9],[27,26,25,24,12,2,11,10],[27,26,25,24,12,2,11],[27,26,25,24,12],[27,26,25,24,12,2,11,10,0,13],[27,26,25,24,12,1,14],[27,26,25,24,12,1,14,15],[27,26,25,24,12,1,14,15,16],[27,26,25,24,12,1,14,15,16,17],[27,26,25,24,12,2,18],[27,26,25,24,12,2,18,19],[27,26,25,24,12,2,18,19,20],[27,26,25,24,12,2,18,19,20,21],[27,26,25,24,12,2,18,19,20,21,22],[27,26,25,24,12,1,14,15,16,17,3,23],[27,26,25,24],[27,26,25],[27,26],[27],[27,28],[27,28,29],[27,28,29,30],[27,28,29,30,31]],![[28,27,26,25,24,12,2,11,10,0],[28,27,26,25,24,12,1],[28,27,26,25,24,12,2],[28,27,26,25,24,12,1,14,15,16,17,3],[28,29,30,31,8,7,6,5,4],[28,29,30,31,8,7,6,5],[28,29,30,31,8,7,6],[28,29,30,31,8,7],[28,29,30,31,8],[28,29,30,31,8,9],[28,27,26,25,24,12,2,11,10],[28,27,26,25,24,12,2,11],[28,27,26,25,24,12],[28,27,26,25,24,12,2,11,10,0,13],[28,27,26,25,24,12,1,14],[28,27,26,25,24,12,1,14,15],[28,27,26,25,24,12,1,14,15,16],[28,27,26,25,24,12,1,14,15,16,17],[28,27,26,25,24,12,2,18],[28,27,26,25,24,12,2,18,19],[28,27,26,25,24,12,2,18,19,20],[28,27,26,25,24,12,2,18,19,20,21],[28,27,26,25,24,12,2,18,19,20,21,22],[28,27,26,25,24,12,1,14,15,16,17,3,23],[28,27,26,25,24],[28,27,26,25],[28,27,26],[28,27],[28],[28,29],[28,29,30],[28,29,30,31]],![[29,30,31,8,7,6,5,4,0],[29,30,31,8,9,1],[29,28,27,26,25,24,12,2],[29,30,31,8,7,6,5,4,0,13,3],[29,30,31,8,7,6,5,4],[29,30,31,8,7,6,5],[29,30,31,8,7,6],[29,30,31,8,7],[29,30,31,8],[29,30,31,8,9],[29,28,27,26,25,24,12,2,11,10],[29,28,27,26,25,24,12,2,11],[29,28,27,26,25,24,12],[29,30,31,8,7,6,5,4,0,13],[29,30,31,8,9,1,14],[29,30,31,8,9,1,14,15],[29,30,31,8,9,1,14,15,16],[29,30,31,8,9,1,14,15,16,17],[29,28,27,26,25,24,12,2,18],[29,28,27,26,25,24,12,2,18,19],[29,28,27,26,25,24,12,2,18,19,20],[29,28,27,26,25,24,12,2,18,19,20,21],[29,28,27,26,25,24,12,2,18,19,20,21,22],[29,30,31,8,7,6,5,4,0,13,3,23],[29,28,27,26,25,24],[29,28,27,26,25],[29,28,27,26],[29,28,27],[29,28],[29],[29,30],[29,30,31]],![[30,31,8,7,6,5,4,0],[30,31,8,9,1],[30,31,8,9,1,12,2],[30,31,8,7,6,5,4,0,13,3],[30,31,8,7,6,5,4],[30,31,8,7,6,5],[30,31,8,7,6],[30,31,8,7],[30,31,8],[30,31,8,9],[30,31,8,7,6,5,4,0,10],[30,31,8,9,1,12,2,11],[30,31,8,9,1,12],[30,31,8,7,6,5,4,0,13],[30,31,8,9,1,14],[30,31,8,9,1,14,15],[30,31,8,9,1,14,15,16],[30,31,8,9,1,14,15,16,17],[30,31,8,9,1,12,2,18],[30,31,8,9,1,12,2,18,19],[30,31,8,9,1,12,2,18,19,20],[30,31,8,9,1,12,2,18,19,20,21],[30,31,8,7,6,5,4,0,13,3,23,22],[30,31,8,7,6,5,4,0,13,3,23],[30,29,28,27,26,25,24],[30,29,28,27,26,25],[30,29,28,27,26],[30,29,28,27],[30,29,28],[30,29],[30],[30,31]],![[31,8,7,6,5,4,0],[31,8,9,1],[31,8,9,1,12,2],[31,8,7,6,5,4,0,13,3],[31,8,7,6,5,4],[31,8,7,6,5],[31,8,7,6],[31,8,7],[31,8],[31,8,9],[31,8,7,6,5,4,0,10],[31,8,9,1,12,2,11],[31,8,9,1,12],[31,8,7,6,5,4,0,13],[31,8,9,1,14],[31,8,9,1,14,15],[31,8,9,1,14,15,16],[31,8,9,1,14,15,16,17],[31,8,9,1,12,2,18],[31,8,9,1,12,2,18,19],[31,8,9,1,12,2,18,19,20],[31,8,9,1,12,2,18,19,20,21],[31,8,7,6,5,4,0,13,3,23,22],[31,8,7,6,5,4,0,13,3,23],[31,8,9,1,12,24],[31,8,9,1,12,24,25],[31,30,29,28,27,26],[31,30,29,28,27],[31,30,29,28],[31,30,29],[31,30],[31]]]
def oracle (u v : Fin 32) : Option (List (Fin 32)) := some (paths u v)
def distance : Fin 32 → Fin 32 → ℕ := ![![0,5,3,2,1,2,3,4,5,6,1,2,4,1,6,5,4,3,4,5,6,5,4,3,5,6,7,8,9,8,7,6],![5,0,2,5,6,5,4,3,2,1,4,3,1,6,1,2,3,4,3,4,5,6,7,6,2,3,4,5,6,5,4,3],![3,2,0,5,4,5,6,5,4,3,2,1,1,4,3,4,5,6,1,2,3,4,5,6,2,3,4,5,6,7,6,5],![2,5,5,0,3,4,5,6,7,6,3,4,6,1,4,3,2,1,6,5,4,3,2,1,7,8,9,10,11,10,9,8],![1,6,4,3,0,1,2,3,4,5,2,3,5,2,7,6,5,4,5,6,7,6,5,4,6,7,8,9,8,7,6,5],![2,5,5,4,1,0,1,2,3,4,3,4,6,3,6,7,6,5,6,7,8,7,6,5,7,8,9,8,7,6,5,4],![3,4,6,5,2,1,0,1,2,3,4,5,5,4,5,6,7,6,7,8,9,8,7,6,6,7,8,7,6,5,4,3],![4,3,5,6,3,2,1,0,1,2,5,6,4,5,4,5,6,7,6,7,8,9,8,7,5,6,7,6,5,4,3,2],![5,2,4,7,4,3,2,1,0,1,6,5,3,6,3,4,5,6,5,6,7,8,9,8,4,5,6,5,4,3,2,1],![6,1,3,6,5,4,3,2,1,0,5,4,2,7,2,3,4,5,4,5,6,7,8,7,3,4,5,6,5,4,3,2],![1,4,2,3,2,3,4,5,6,5,0,1,3,2,5,6,5,4,3,4,5,6,5,4,4,5,6,7,8,9,8,7],![2,3,1,4,3,4,5,6,5,4,1,0,2,3,4,5,6,5,2,3,4,5,6,5,3,4,5,6,7,8,7,6],![4,1,1,6,5,6,5,4,3,2,3,2,0,5,2,3,4,5,2,3,4,5,6,7,1,2,3,4,5,6,5,4],![1,6,4,1,2,3,4,5,6,7,2,3,5,0,5,4,3,2,5,6,5,4,3,2,6,7,8,9,10,9,8,7],![6,1,3,4,7,6,5,4,3,2,5,4,2,5,0,1,2,3,4,5,6,7,6,5,3,4,5,6,7,6,5,4],![5,2,4,3,6,7,6,5,4,3,6,5,3,4,1,0,1,2,5,6,7,6,5,4,4,5,6,7,8,7,6,5],![4,3,5,2,5,6,7,6,5,4,5,6,4,3,2,1,0,1,6,7,6,5,4,3,5,6,7,8,9,8,7,6],![3,4,6,1,4,5,6,7,6,5,4,5,5,2,3,2,1,0,7,6,5,4,3,2,6,7,8,9,10,9,8,7],![4,3,1,6,5,6,7,6,5,4,3,2,2,5,4,5,6,7,0,1,2,3,4,5,3,4,5,6,7,8,7,6],![5,4,2,5,6,7,8,7,6,5,4,3,3,6,5,6,7,6,1,0,1,2,3,4,4,5,6,7,8,9,8,7],![6,5,3,4,7,8,9,8,7,6,5,4,4,5,6,7,6,5,2,1,0,1,2,3,5,6,7,8,9,10,9,8],![5,6,4,3,6,7,8,9,8,7,6,5,5,4,7,6,5,4,3,2,1,0,1,2,6,7,8,9,10,11,10,9],![4,7,5,2,5,6,7,8,9,8,5,6,6,3,6,5,4,3,4,3,2,1,0,1,7,8,9,10,11,12,11,10],![3,6,6,1,4,5,6,7,8,7,4,5,7,2,5,4,3,2,5,4,3,2,1,0,8,9,10,11,12,11,10,9],![5,2,2,7,6,7,6,5,4,3,4,3,1,6,3,4,5,6,3,4,5,6,7,8,0,1,2,3,4,5,6,5],![6,3,3,8,7,8,7,6,5,4,5,4,2,7,4,5,6,7,4,5,6,7,8,9,1,0,1,2,3,4,5,6],![7,4,4,9,8,9,8,7,6,5,6,5,3,8,5,6,7,8,5,6,7,8,9,10,2,1,0,1,2,3,4,5],![8,5,5,10,9,8,7,6,5,6,7,6,4,9,6,7,8,9,6,7,8,9,10,11,3,2,1,0,1,2,3,4],![9,6,6,11,8,7,6,5,4,5,8,7,5,10,7,8,9,10,7,8,9,10,11,12,4,3,2,1,0,1,2,3],![8,5,7,10,7,6,5,4,3,4,9,8,6,9,6,7,8,9,8,9,10,11,12,11,5,4,3,2,1,0,1,2],![7,4,6,9,6,5,4,3,2,3,8,7,5,8,5,6,7,8,7,8,9,10,11,10,6,5,4,3,2,1,0,1],![6,3,5,8,5,4,3,2,1,2,7,6,4,7,4,5,6,7,6,7,8,9,10,9,5,6,5,4,3,2,1,0]]
def lengths (u v : Fin 32) : Option ℕ := some (distance u v)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem neighbors_valid : ∀ u v, v∈neighbors u → H.Adj u v := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem path_row0 : ∀ v : Fin 32, OldPathValid H 0 v (paths 0 v) := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem path_row1 : ∀ v : Fin 32, OldPathValid H 1 v (paths 1 v) := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem path_row2 : ∀ v : Fin 32, OldPathValid H 2 v (paths 2 v) := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem path_row3 : ∀ v : Fin 32, OldPathValid H 3 v (paths 3 v) := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem path_row4 : ∀ v : Fin 32, OldPathValid H 4 v (paths 4 v) := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem path_row5 : ∀ v : Fin 32, OldPathValid H 5 v (paths 5 v) := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem path_row6 : ∀ v : Fin 32, OldPathValid H 6 v (paths 6 v) := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem path_row7 : ∀ v : Fin 32, OldPathValid H 7 v (paths 7 v) := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem path_row8 : ∀ v : Fin 32, OldPathValid H 8 v (paths 8 v) := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem path_row9 : ∀ v : Fin 32, OldPathValid H 9 v (paths 9 v) := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem path_row10 : ∀ v : Fin 32, OldPathValid H 10 v (paths 10 v) := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem path_row11 : ∀ v : Fin 32, OldPathValid H 11 v (paths 11 v) := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem path_row12 : ∀ v : Fin 32, OldPathValid H 12 v (paths 12 v) := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem path_row13 : ∀ v : Fin 32, OldPathValid H 13 v (paths 13 v) := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem path_row14 : ∀ v : Fin 32, OldPathValid H 14 v (paths 14 v) := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem path_row15 : ∀ v : Fin 32, OldPathValid H 15 v (paths 15 v) := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem path_row16 : ∀ v : Fin 32, OldPathValid H 16 v (paths 16 v) := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem path_row17 : ∀ v : Fin 32, OldPathValid H 17 v (paths 17 v) := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem path_row18 : ∀ v : Fin 32, OldPathValid H 18 v (paths 18 v) := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem path_row19 : ∀ v : Fin 32, OldPathValid H 19 v (paths 19 v) := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem path_row20 : ∀ v : Fin 32, OldPathValid H 20 v (paths 20 v) := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem path_row21 : ∀ v : Fin 32, OldPathValid H 21 v (paths 21 v) := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem path_row22 : ∀ v : Fin 32, OldPathValid H 22 v (paths 22 v) := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem path_row23 : ∀ v : Fin 32, OldPathValid H 23 v (paths 23 v) := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem path_row24 : ∀ v : Fin 32, OldPathValid H 24 v (paths 24 v) := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem path_row25 : ∀ v : Fin 32, OldPathValid H 25 v (paths 25 v) := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem path_row26 : ∀ v : Fin 32, OldPathValid H 26 v (paths 26 v) := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem path_row27 : ∀ v : Fin 32, OldPathValid H 27 v (paths 27 v) := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem path_row28 : ∀ v : Fin 32, OldPathValid H 28 v (paths 28 v) := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem path_row29 : ∀ v : Fin 32, OldPathValid H 29 v (paths 29 v) := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem path_row30 : ∀ v : Fin 32, OldPathValid H 30 v (paths 30 v) := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem path_row31 : ∀ v : Fin 32, OldPathValid H 31 v (paths 31 v) := by decide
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
  · exact path_row24 v
  · exact path_row25 v
  · exact path_row26 v
  · exact path_row27 v
  · exact path_row28 v
  · exact path_row29 v
  · exact path_row30 v
  · exact path_row31 v

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem path_lengths : ∀ u v : Fin 32, (paths u v).length-1=distance u v := by decide
theorem lengths_valid : LengthSummaryValid oracle lengths := by
  intro u v d hd
  refine ⟨paths u v,rfl,?_⟩
  change some (distance u v)=some d at hd
  exact (path_lengths u v).trans (Option.some.inj hd)

def S : Finset (Fin 32) := {3, 13, 17, 23}
def rootM (other : Fin 32) : Fin 12 → Option (Fin 32) :=
  rowRootAssignment center anchor other
def allow (A : Fin 12 → Fin 32) (p : OverlapPattern) : Bool := patternMatePhase (phase A) p
def prune (state : PartialState (Fin 32)) : Bool := allNecessaryPrune neighbors anchor lengths state
def stream (other : Fin 32) : List (PartialState (Fin 32)) :=
  enumerateFilteredStates allow prune S (rootM other) faces

def portP : Fin 32 := 17
def portQ : Fin 32 := 23
def centerFace : Fin 4 := 0
def centerPos : Fin 12 := 10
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

def expected17 : List (PartialState (Fin 32)) := [(Finset.univ,![some 3,some 13,none,none,none,none,none,none,none,none,some 16,some 17]),(Finset.univ,![some 3,some 13,none,none,some 29,some 28,none,none,none,none,some 16,some 17]),(Finset.univ,![some 3,some 13,none,none,some 27,some 26,none,none,none,none,some 16,some 17]),(Finset.univ,![some 3,some 13,none,none,none,none,some 29,some 28,none,none,some 16,some 17]),(Finset.univ,![some 3,some 13,some 0,some 10,none,none,none,none,none,none,some 16,some 17]),(Finset.univ,![some 3,some 13,some 0,some 10,none,none,some 29,some 28,none,none,some 16,some 17]),(Finset.univ,![some 3,some 13,none,none,none,none,none,none,some 14,some 15,some 16,some 17])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem stream17_exact : stream 17=expected17 := by decide
def input17 : List Char := "CW198VUTSRQPOC2IJKLMN3DYZabcdefGFECW0AB2IJKLMN3HGfedcSRQPOC198VUTZYDCG04567891COPQRZYDCW04567891EFGH3NMLKJI2COPQRSTbaZYDCW045678VUTSRQPOC2IJKLMN3HGfedcbaACG045678VUTSefGH3DCG04567891EdcbaZYD".toList
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem leaves17_checked : foldStates (fun state => checkLeaf (RowTargets.targets.drop 14)
    (extensionEdges edges (cycleLabel state.2)) [] (cycleLabel state.2)) expected17 input17=some [] := by decide
theorem enumeration17_checked : checkEnumeration (RowTargets.targets.drop 14)
    edges [] allow prune S (rootM 17) faces input17=some [] := by
  rw [checkEnumeration,←foldFilteredEnumeration_eq,show enumerateFilteredStates allow prune S (rootM 17) faces=expected17 from stream17_exact]
  exact leaves17_checked

def expected23 : List (PartialState (Fin 32)) := [(Finset.univ,![some 3,some 13,none,none,none,none,none,none,none,none,some 22,some 23]),(Finset.univ,![some 3,some 13,none,none,some 29,some 28,none,none,none,none,some 22,some 23]),(Finset.univ,![some 3,some 13,none,none,some 29,some 28,some 27,some 26,none,none,some 22,some 23]),(Finset.univ,![some 3,some 13,none,none,some 27,some 26,none,none,none,none,some 22,some 23]),(Finset.univ,![some 3,some 13,none,none,none,none,some 31,some 30,none,none,some 22,some 23]),(Finset.univ,![some 3,some 13,none,none,none,none,some 31,some 30,some 29,some 28,some 22,some 23]),(Finset.univ,![some 3,some 13,none,none,none,none,some 29,some 28,none,none,some 22,some 23]),(Finset.univ,![some 3,some 13,none,none,none,none,some 27,some 26,none,none,some 22,some 23]),(Finset.univ,![some 3,some 13,none,none,none,none,none,none,some 31,some 30,some 22,some 23]),(Finset.univ,![some 3,some 13,none,none,none,none,none,none,some 29,some 28,some 22,some 23]),(Finset.univ,![some 3,some 13,none,none,none,none,some 9,some 8,none,none,some 22,some 23]),(Finset.univ,![some 3,some 13,none,none,none,none,some 9,some 8,some 31,some 30,some 22,some 23]),(Finset.univ,![some 3,some 13,none,none,none,none,none,none,some 20,some 21,some 22,some 23]),(Finset.univ,![some 3,some 13,none,none,some 29,some 28,none,none,some 20,some 21,some 22,some 23]),(Finset.univ,![some 3,some 13,some 0,some 10,none,none,none,none,none,none,some 22,some 23]),(Finset.univ,![some 3,some 13,some 0,some 10,none,none,some 29,some 28,none,none,some 22,some 23]),(Finset.univ,![some 3,some 13,some 0,some 10,none,none,none,none,some 31,some 30,some 22,some 23]),(Finset.univ,![some 3,some 13,some 0,some 10,none,none,none,none,some 29,some 28,some 22,some 23])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem stream23_exact : stream 23=expected23 := by decide
def input23 : List Char := "CW045678VUTSRQPOC1EFGH3NMfedcbaZYDCG1COPQRSTZYD3HGFECW045678VUTZYD3HGFE1COPQefMLKJI2BACG04567891COPQRZYDCW04567891COPQRSTUVbaZYD3NMLKJI2BACW04567891COPQRSTUVbaZYD3NMLKJI2BACW04567891EFGH3NMLKJI2COPQRSTbaZYDCG045678VUTSRbaZYDCW04567891EFGH3DYZabcdVUTSRQPOC2BACW04567891COPQRSTdcbaZYD3NMLKJI2BAD879VeCG045678VUMLKJI2BACW045678VUTSRQPOC1EFGH3NMLKdcbaZYDCW045678VUTZYD3HGFE1COPQRScdKJI2BACW0AabcdefMLKJI2COPQRSTUV891EFGH3DCG045678VUTSefMN3DCW04567891COPQRSTUVdcbaAB2IJKLMN3DCW04567891EFGH3NMLKJI2COPQRSTdcbaA".toList
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem leaves23_checked : foldStates (fun state => checkLeaf (RowTargets.targets.drop 14)
    (extensionEdges edges (cycleLabel state.2)) [] (cycleLabel state.2)) expected23 input23=some [] := by decide
theorem enumeration23_checked : checkEnumeration (RowTargets.targets.drop 14)
    edges [] allow prune S (rootM 23) faces input23=some [] := by
  rw [checkEnumeration,←foldFilteredEnumeration_eq,show enumerateFilteredStates allow prune S (rootM 23) faces=expected23 from stream23_exact]
  exact leaves23_checked

#print axioms oracle_valid
#print axioms enumeration17_checked
#print axioms enumeration23_checked
end ThetaFiveMissing.RowData13
