import RowTargets
import FiniteGraphHelpers
import OddAllPrunes
import OddRowRoots
import OddSupportChoice
import OddPhaseConstraints

namespace ThetaFiveMissing.RowData10
open SimpleGraph Function OddContact DistinctSupportIncidence
open Fin.NatCast

def edges : List (ℕ × ℕ) := [(0,2),(0,4),(0,13),(1,9),(1,10),(1,16),(2,12),(2,18),(3,15),(3,17),(3,23),(4,5),(5,6),(6,7),(7,8),(8,9),(10,11),(10,29),(11,12),(13,14),(14,15),(15,24),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23),(24,25),(25,26),(26,27),(27,28),(28,29),(4,30)]
abbrev H := OddContact.natEdgeGraph 31 edges
def center : Fin 31 := 4
def anchor : Fin 31 := 5
def neighbors : Fin 31 → Finset (Fin 31) := ![{2,4,13},{9,10,16},{0,12,18},{15,17,23},{0,5,30},{4,6},{5,7},{6,8},{7,9},{1,8},{1,11,29},{10,12},{2,11},{0,14},{13,15},{3,14,24},{1,17},{3,16},{2,19},{18,20},{19,21},{20,22},{21,23},{3,22},{15,25},{24,26},{25,27},{26,28},{27,29},{10,28},{4}]

def face0Labels : Fin 12 → Fin 31 := ![0,2,12,11,10,1,9,8,7,6,5,4]
def face0 : (cycleGraph 12).Copy H :=
  copyOfNext (n := 10) H face0Labels (by decide) (by decide)

def face1Labels : Fin 12 → Fin 31 := ![0,2,12,11,10,1,16,17,3,15,14,13]
def face1 : (cycleGraph 12).Copy H :=
  copyOfNext (n := 10) H face1Labels (by decide) (by decide)

def face2Labels : Fin 12 → Fin 31 := ![0,2,18,19,20,21,22,23,3,15,14,13]
def face2 : (cycleGraph 12).Copy H :=
  copyOfNext (n := 10) H face2Labels (by decide) (by decide)

def face3Labels : Fin 12 → Fin 31 := ![1,10,29,28,27,26,25,24,15,3,17,16]
def face3 : (cycleGraph 12).Copy H :=
  copyOfNext (n := 10) H face3Labels (by decide) (by decide)

def indexed : Fin 4 → (cycleGraph 12).Copy H := ![face0,face1,face2,face3]
def copies : List ((cycleGraph 12).Copy H) := [face0,face1,face2,face3]
def faces : List (Fin 12 → Fin 31) := faceFunctions copies
def links : List (PhaseConstraint 4) := [(0,0,1,0),(2,8,3,9)]
def stored : Fin 4 → Fin 2 := ![0,0,0,0]
set_option maxRecDepth 100000 in
theorem links_shared : ∀ c∈links, SharedPhaseConstraint (fun a i => indexed a i) c := by
  unfold SharedPhaseConstraint
  decide
set_option maxRecDepth 100000 in
theorem phases_unique : ∀ sigma : Fin 4 → Fin 2,
    phaseConstraintsBool (fun a i => indexed a i) links sigma=true → sigma=stored := by decide

def phase (A : Fin 12 → Fin 31) : Fin 2 := if A=face0Labels then 0 else (if A=face1Labels then 0 else (if A=face2Labels then 0 else (if A=face3Labels then 0 else (0))))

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
  have hy : (9 : Fin 31)∈Set.range face0 := by decide
  have hn : (9 : Fin 31)∉Set.range face1 := by decide
  rw [h] at hy
  exact hn hy

private theorem family_ne02 : Set.range face0≠Set.range face2 := by
  intro h
  have hy : (12 : Fin 31)∈Set.range face0 := by decide
  have hn : (12 : Fin 31)∉Set.range face2 := by decide
  rw [h] at hy
  exact hn hy

private theorem family_ne12 : Set.range face1≠Set.range face2 := by
  intro h
  have hy : (12 : Fin 31)∈Set.range face1 := by decide
  have hn : (12 : Fin 31)∉Set.range face2 := by decide
  rw [h] at hy
  exact hn hy

def supportVertex : Fin 31 := 0
def family : SupportFamily H supportVertex 3 :=
  familyOfTriple face0 face1 face2 (by decide) (by decide) (by decide) family_ne01 family_ne02 family_ne12
def known : Fin 1 → (cycleGraph 12).Copy H := ![face0]
theorem known_at_center : ∀ A∈copies, center∈Set.range A →
    ∃ j : Fin 1, Set.range A=Set.range (known j) := by
  intro A hA hm
  simp only [copies,List.mem_cons,List.not_mem_nil,or_false] at hA
  rcases hA with rfl | rfl | rfl | rfl
  · exact ⟨0,rfl⟩
  · exact False.elim ((by decide : center∉Set.range face1) hm)
  · exact False.elim ((by decide : center∉Set.range face2) hm)
  · exact False.elim ((by decide : center∉Set.range face3) hm)

def paths : Fin 31 → Fin 31 → List (Fin 31) := ![![[0],[0,2,12,11,10,1],[0,2],[0,13,14,15,3],[0,4],[0,4,5],[0,4,5,6],[0,4,5,6,7],[0,4,5,6,7,8],[0,2,12,11,10,1,9],[0,2,12,11,10],[0,2,12,11],[0,2,12],[0,13],[0,13,14],[0,13,14,15],[0,2,12,11,10,1,16],[0,13,14,15,3,17],[0,2,18],[0,2,18,19],[0,2,18,19,20],[0,2,18,19,20,21],[0,2,18,19,20,21,22],[0,13,14,15,3,23],[0,13,14,15,24],[0,13,14,15,24,25],[0,13,14,15,24,25,26],[0,2,12,11,10,29,28,27],[0,2,12,11,10,29,28],[0,2,12,11,10,29],[0,4,30]],![[1,10,11,12,2,0],[1],[1,10,11,12,2],[1,16,17,3],[1,9,8,7,6,5,4],[1,9,8,7,6,5],[1,9,8,7,6],[1,9,8,7],[1,9,8],[1,9],[1,10],[1,10,11],[1,10,11,12],[1,10,11,12,2,0,13],[1,16,17,3,15,14],[1,16,17,3,15],[1,16],[1,16,17],[1,10,11,12,2,18],[1,10,11,12,2,18,19],[1,10,11,12,2,18,19,20],[1,16,17,3,23,22,21],[1,16,17,3,23,22],[1,16,17,3,23],[1,16,17,3,15,24],[1,10,29,28,27,26,25],[1,10,29,28,27,26],[1,10,29,28,27],[1,10,29,28],[1,10,29],[1,9,8,7,6,5,4,30]],![[2,0],[2,12,11,10,1],[2],[2,0,13,14,15,3],[2,0,4],[2,0,4,5],[2,0,4,5,6],[2,0,4,5,6,7],[2,0,4,5,6,7,8],[2,12,11,10,1,9],[2,12,11,10],[2,12,11],[2,12],[2,0,13],[2,0,13,14],[2,0,13,14,15],[2,12,11,10,1,16],[2,0,13,14,15,3,17],[2,18],[2,18,19],[2,18,19,20],[2,18,19,20,21],[2,18,19,20,21,22],[2,0,13,14,15,3,23],[2,0,13,14,15,24],[2,0,13,14,15,24,25],[2,0,13,14,15,24,25,26],[2,12,11,10,29,28,27],[2,12,11,10,29,28],[2,12,11,10,29],[2,0,4,30]],![[3,15,14,13,0],[3,17,16,1],[3,15,14,13,0,2],[3],[3,15,14,13,0,4],[3,15,14,13,0,4,5],[3,15,14,13,0,4,5,6],[3,17,16,1,9,8,7],[3,17,16,1,9,8],[3,17,16,1,9],[3,17,16,1,10],[3,17,16,1,10,11],[3,15,14,13,0,2,12],[3,15,14,13],[3,15,14],[3,15],[3,17,16],[3,17],[3,15,14,13,0,2,18],[3,23,22,21,20,19],[3,23,22,21,20],[3,23,22,21],[3,23,22],[3,23],[3,15,24],[3,15,24,25],[3,15,24,25,26],[3,15,24,25,26,27],[3,15,24,25,26,27,28],[3,17,16,1,10,29],[3,15,14,13,0,4,30]],![[4,0],[4,0,2,12,11,10,1],[4,0,2],[4,0,13,14,15,3],[4],[4,5],[4,5,6],[4,5,6,7],[4,5,6,7,8],[4,5,6,7,8,9],[4,0,2,12,11,10],[4,0,2,12,11],[4,0,2,12],[4,0,13],[4,0,13,14],[4,0,13,14,15],[4,0,2,12,11,10,1,16],[4,0,13,14,15,3,17],[4,0,2,18],[4,0,2,18,19],[4,0,2,18,19,20],[4,0,2,18,19,20,21],[4,0,2,18,19,20,21,22],[4,0,13,14,15,3,23],[4,0,13,14,15,24],[4,0,13,14,15,24,25],[4,0,13,14,15,24,25,26],[4,0,2,12,11,10,29,28,27],[4,0,2,12,11,10,29,28],[4,0,2,12,11,10,29],[4,30]],![[5,4,0],[5,6,7,8,9,1],[5,4,0,2],[5,4,0,13,14,15,3],[5,4],[5],[5,6],[5,6,7],[5,6,7,8],[5,6,7,8,9],[5,4,0,2,12,11,10],[5,4,0,2,12,11],[5,4,0,2,12],[5,4,0,13],[5,4,0,13,14],[5,4,0,13,14,15],[5,6,7,8,9,1,16],[5,4,0,13,14,15,3,17],[5,4,0,2,18],[5,4,0,2,18,19],[5,4,0,2,18,19,20],[5,4,0,2,18,19,20,21],[5,4,0,2,18,19,20,21,22],[5,4,0,13,14,15,3,23],[5,4,0,13,14,15,24],[5,4,0,13,14,15,24,25],[5,4,0,13,14,15,24,25,26],[5,4,0,2,12,11,10,29,28,27],[5,4,0,2,12,11,10,29,28],[5,4,0,2,12,11,10,29],[5,4,30]],![[6,5,4,0],[6,7,8,9,1],[6,5,4,0,2],[6,5,4,0,13,14,15,3],[6,5,4],[6,5],[6],[6,7],[6,7,8],[6,7,8,9],[6,7,8,9,1,10],[6,5,4,0,2,12,11],[6,5,4,0,2,12],[6,5,4,0,13],[6,5,4,0,13,14],[6,5,4,0,13,14,15],[6,7,8,9,1,16],[6,7,8,9,1,16,17],[6,5,4,0,2,18],[6,5,4,0,2,18,19],[6,5,4,0,2,18,19,20],[6,5,4,0,2,18,19,20,21],[6,5,4,0,2,18,19,20,21,22],[6,5,4,0,13,14,15,3,23],[6,5,4,0,13,14,15,24],[6,5,4,0,13,14,15,24,25],[6,5,4,0,13,14,15,24,25,26],[6,7,8,9,1,10,29,28,27],[6,7,8,9,1,10,29,28],[6,7,8,9,1,10,29],[6,5,4,30]],![[7,6,5,4,0],[7,8,9,1],[7,6,5,4,0,2],[7,8,9,1,16,17,3],[7,6,5,4],[7,6,5],[7,6],[7],[7,8],[7,8,9],[7,8,9,1,10],[7,8,9,1,10,11],[7,6,5,4,0,2,12],[7,6,5,4,0,13],[7,6,5,4,0,13,14],[7,6,5,4,0,13,14,15],[7,8,9,1,16],[7,8,9,1,16,17],[7,6,5,4,0,2,18],[7,6,5,4,0,2,18,19],[7,6,5,4,0,2,18,19,20],[7,6,5,4,0,2,18,19,20,21],[7,8,9,1,16,17,3,23,22],[7,8,9,1,16,17,3,23],[7,6,5,4,0,13,14,15,24],[7,6,5,4,0,13,14,15,24,25],[7,8,9,1,10,29,28,27,26],[7,8,9,1,10,29,28,27],[7,8,9,1,10,29,28],[7,8,9,1,10,29],[7,6,5,4,30]],![[8,7,6,5,4,0],[8,9,1],[8,7,6,5,4,0,2],[8,9,1,16,17,3],[8,7,6,5,4],[8,7,6,5],[8,7,6],[8,7],[8],[8,9],[8,9,1,10],[8,9,1,10,11],[8,9,1,10,11,12],[8,7,6,5,4,0,13],[8,7,6,5,4,0,13,14],[8,9,1,16,17,3,15],[8,9,1,16],[8,9,1,16,17],[8,7,6,5,4,0,2,18],[8,7,6,5,4,0,2,18,19],[8,7,6,5,4,0,2,18,19,20],[8,9,1,16,17,3,23,22,21],[8,9,1,16,17,3,23,22],[8,9,1,16,17,3,23],[8,9,1,16,17,3,15,24],[8,9,1,10,29,28,27,26,25],[8,9,1,10,29,28,27,26],[8,9,1,10,29,28,27],[8,9,1,10,29,28],[8,9,1,10,29],[8,7,6,5,4,30]],![[9,1,10,11,12,2,0],[9,1],[9,1,10,11,12,2],[9,1,16,17,3],[9,8,7,6,5,4],[9,8,7,6,5],[9,8,7,6],[9,8,7],[9,8],[9],[9,1,10],[9,1,10,11],[9,1,10,11,12],[9,1,10,11,12,2,0,13],[9,1,16,17,3,15,14],[9,1,16,17,3,15],[9,1,16],[9,1,16,17],[9,1,10,11,12,2,18],[9,1,10,11,12,2,18,19],[9,1,10,11,12,2,18,19,20],[9,1,16,17,3,23,22,21],[9,1,16,17,3,23,22],[9,1,16,17,3,23],[9,1,16,17,3,15,24],[9,1,10,29,28,27,26,25],[9,1,10,29,28,27,26],[9,1,10,29,28,27],[9,1,10,29,28],[9,1,10,29],[9,8,7,6,5,4,30]],![[10,11,12,2,0],[10,1],[10,11,12,2],[10,1,16,17,3],[10,11,12,2,0,4],[10,1,9,8,7,6,5],[10,1,9,8,7,6],[10,1,9,8,7],[10,1,9,8],[10,1,9],[10],[10,11],[10,11,12],[10,11,12,2,0,13],[10,1,16,17,3,15,14],[10,1,16,17,3,15],[10,1,16],[10,1,16,17],[10,11,12,2,18],[10,11,12,2,18,19],[10,11,12,2,18,19,20],[10,1,16,17,3,23,22,21],[10,1,16,17,3,23,22],[10,1,16,17,3,23],[10,1,16,17,3,15,24],[10,29,28,27,26,25],[10,29,28,27,26],[10,29,28,27],[10,29,28],[10,29],[10,11,12,2,0,4,30]],![[11,12,2,0],[11,10,1],[11,12,2],[11,10,1,16,17,3],[11,12,2,0,4],[11,12,2,0,4,5],[11,10,1,9,8,7,6],[11,10,1,9,8,7],[11,10,1,9,8],[11,10,1,9],[11,10],[11],[11,12],[11,12,2,0,13],[11,12,2,0,13,14],[11,10,1,16,17,3,15],[11,10,1,16],[11,10,1,16,17],[11,12,2,18],[11,12,2,18,19],[11,12,2,18,19,20],[11,12,2,18,19,20,21],[11,10,1,16,17,3,23,22],[11,10,1,16,17,3,23],[11,10,1,16,17,3,15,24],[11,10,29,28,27,26,25],[11,10,29,28,27,26],[11,10,29,28,27],[11,10,29,28],[11,10,29],[11,12,2,0,4,30]],![[12,2,0],[12,11,10,1],[12,2],[12,2,0,13,14,15,3],[12,2,0,4],[12,2,0,4,5],[12,2,0,4,5,6],[12,2,0,4,5,6,7],[12,11,10,1,9,8],[12,11,10,1,9],[12,11,10],[12,11],[12],[12,2,0,13],[12,2,0,13,14],[12,2,0,13,14,15],[12,11,10,1,16],[12,11,10,1,16,17],[12,2,18],[12,2,18,19],[12,2,18,19,20],[12,2,18,19,20,21],[12,2,18,19,20,21,22],[12,2,0,13,14,15,3,23],[12,2,0,13,14,15,24],[12,2,0,13,14,15,24,25],[12,11,10,29,28,27,26],[12,11,10,29,28,27],[12,11,10,29,28],[12,11,10,29],[12,2,0,4,30]],![[13,0],[13,0,2,12,11,10,1],[13,0,2],[13,14,15,3],[13,0,4],[13,0,4,5],[13,0,4,5,6],[13,0,4,5,6,7],[13,0,4,5,6,7,8],[13,0,2,12,11,10,1,9],[13,0,2,12,11,10],[13,0,2,12,11],[13,0,2,12],[13],[13,14],[13,14,15],[13,14,15,3,17,16],[13,14,15,3,17],[13,0,2,18],[13,0,2,18,19],[13,0,2,18,19,20],[13,0,2,18,19,20,21],[13,14,15,3,23,22],[13,14,15,3,23],[13,14,15,24],[13,14,15,24,25],[13,14,15,24,25,26],[13,14,15,24,25,26,27],[13,0,2,12,11,10,29,28],[13,0,2,12,11,10,29],[13,0,4,30]],![[14,13,0],[14,15,3,17,16,1],[14,13,0,2],[14,15,3],[14,13,0,4],[14,13,0,4,5],[14,13,0,4,5,6],[14,13,0,4,5,6,7],[14,13,0,4,5,6,7,8],[14,15,3,17,16,1,9],[14,13,0,2,12,11,10],[14,13,0,2,12,11],[14,13,0,2,12],[14,13],[14],[14,15],[14,15,3,17,16],[14,15,3,17],[14,13,0,2,18],[14,13,0,2,18,19],[14,13,0,2,18,19,20],[14,15,3,23,22,21],[14,15,3,23,22],[14,15,3,23],[14,15,24],[14,15,24,25],[14,15,24,25,26],[14,15,24,25,26,27],[14,15,24,25,26,27,28],[14,13,0,2,12,11,10,29],[14,13,0,4,30]],![[15,14,13,0],[15,3,17,16,1],[15,14,13,0,2],[15,3],[15,14,13,0,4],[15,14,13,0,4,5],[15,14,13,0,4,5,6],[15,3,17,16,1,9,8,7],[15,3,17,16,1,9,8],[15,3,17,16,1,9],[15,3,17,16,1,10],[15,3,17,16,1,10,11],[15,14,13,0,2,12],[15,14,13],[15,14],[15],[15,3,17,16],[15,3,17],[15,14,13,0,2,18],[15,3,23,22,21,20,19],[15,3,23,22,21,20],[15,3,23,22,21],[15,3,23,22],[15,3,23],[15,24],[15,24,25],[15,24,25,26],[15,24,25,26,27],[15,24,25,26,27,28],[15,3,17,16,1,10,29],[15,14,13,0,4,30]],![[16,1,10,11,12,2,0],[16,1],[16,1,10,11,12,2],[16,17,3],[16,1,9,8,7,6,5,4],[16,1,9,8,7,6,5],[16,1,9,8,7,6],[16,1,9,8,7],[16,1,9,8],[16,1,9],[16,1,10],[16,1,10,11],[16,1,10,11,12],[16,17,3,15,14,13],[16,17,3,15,14],[16,17,3,15],[16],[16,17],[16,1,10,11,12,2,18],[16,1,10,11,12,2,18,19],[16,17,3,23,22,21,20],[16,17,3,23,22,21],[16,17,3,23,22],[16,17,3,23],[16,17,3,15,24],[16,17,3,15,24,25],[16,1,10,29,28,27,26],[16,1,10,29,28,27],[16,1,10,29,28],[16,1,10,29],[16,1,9,8,7,6,5,4,30]],![[17,3,15,14,13,0],[17,16,1],[17,3,15,14,13,0,2],[17,3],[17,3,15,14,13,0,4],[17,3,15,14,13,0,4,5],[17,16,1,9,8,7,6],[17,16,1,9,8,7],[17,16,1,9,8],[17,16,1,9],[17,16,1,10],[17,16,1,10,11],[17,16,1,10,11,12],[17,3,15,14,13],[17,3,15,14],[17,3,15],[17,16],[17],[17,3,15,14,13,0,2,18],[17,3,23,22,21,20,19],[17,3,23,22,21,20],[17,3,23,22,21],[17,3,23,22],[17,3,23],[17,3,15,24],[17,3,15,24,25],[17,3,15,24,25,26],[17,3,15,24,25,26,27],[17,16,1,10,29,28],[17,16,1,10,29],[17,3,15,14,13,0,4,30]],![[18,2,0],[18,2,12,11,10,1],[18,2],[18,2,0,13,14,15,3],[18,2,0,4],[18,2,0,4,5],[18,2,0,4,5,6],[18,2,0,4,5,6,7],[18,2,0,4,5,6,7,8],[18,2,12,11,10,1,9],[18,2,12,11,10],[18,2,12,11],[18,2,12],[18,2,0,13],[18,2,0,13,14],[18,2,0,13,14,15],[18,2,12,11,10,1,16],[18,2,0,13,14,15,3,17],[18],[18,19],[18,19,20],[18,19,20,21],[18,19,20,21,22],[18,19,20,21,22,23],[18,2,0,13,14,15,24],[18,2,0,13,14,15,24,25],[18,2,0,13,14,15,24,25,26],[18,2,12,11,10,29,28,27],[18,2,12,11,10,29,28],[18,2,12,11,10,29],[18,2,0,4,30]],![[19,18,2,0],[19,18,2,12,11,10,1],[19,18,2],[19,20,21,22,23,3],[19,18,2,0,4],[19,18,2,0,4,5],[19,18,2,0,4,5,6],[19,18,2,0,4,5,6,7],[19,18,2,0,4,5,6,7,8],[19,18,2,12,11,10,1,9],[19,18,2,12,11,10],[19,18,2,12,11],[19,18,2,12],[19,18,2,0,13],[19,18,2,0,13,14],[19,18,2,0,13,14,15],[19,18,2,12,11,10,1,16],[19,20,21,22,23,3,17],[19,18],[19],[19,20],[19,20,21],[19,20,21,22],[19,20,21,22,23],[19,18,2,0,13,14,15,24],[19,18,2,0,13,14,15,24,25],[19,18,2,0,13,14,15,24,25,26],[19,18,2,12,11,10,29,28,27],[19,18,2,12,11,10,29,28],[19,18,2,12,11,10,29],[19,18,2,0,4,30]],![[20,19,18,2,0],[20,19,18,2,12,11,10,1],[20,19,18,2],[20,21,22,23,3],[20,19,18,2,0,4],[20,19,18,2,0,4,5],[20,19,18,2,0,4,5,6],[20,19,18,2,0,4,5,6,7],[20,19,18,2,0,4,5,6,7,8],[20,19,18,2,12,11,10,1,9],[20,19,18,2,12,11,10],[20,19,18,2,12,11],[20,19,18,2,12],[20,19,18,2,0,13],[20,19,18,2,0,13,14],[20,21,22,23,3,15],[20,21,22,23,3,17,16],[20,21,22,23,3,17],[20,19,18],[20,19],[20],[20,21],[20,21,22],[20,21,22,23],[20,21,22,23,3,15,24],[20,21,22,23,3,15,24,25],[20,21,22,23,3,15,24,25,26],[20,19,18,2,12,11,10,29,28,27],[20,19,18,2,12,11,10,29,28],[20,19,18,2,12,11,10,29],[20,19,18,2,0,4,30]],![[21,20,19,18,2,0],[21,22,23,3,17,16,1],[21,20,19,18,2],[21,22,23,3],[21,20,19,18,2,0,4],[21,20,19,18,2,0,4,5],[21,20,19,18,2,0,4,5,6],[21,20,19,18,2,0,4,5,6,7],[21,22,23,3,17,16,1,9,8],[21,22,23,3,17,16,1,9],[21,20,19,18,2,12,11,10],[21,20,19,18,2,12,11],[21,20,19,18,2,12],[21,20,19,18,2,0,13],[21,22,23,3,15,14],[21,22,23,3,15],[21,22,23,3,17,16],[21,22,23,3,17],[21,20,19,18],[21,20,19],[21,20],[21],[21,22],[21,22,23],[21,22,23,3,15,24],[21,22,23,3,15,24,25],[21,22,23,3,15,24,25,26],[21,22,23,3,15,24,25,26,27],[21,20,19,18,2,12,11,10,29,28],[21,20,19,18,2,12,11,10,29],[21,20,19,18,2,0,4,30]],![[22,21,20,19,18,2,0],[22,23,3,17,16,1],[22,21,20,19,18,2],[22,23,3],[22,21,20,19,18,2,0,4],[22,21,20,19,18,2,0,4,5],[22,21,20,19,18,2,0,4,5,6],[22,23,3,17,16,1,9,8,7],[22,23,3,17,16,1,9,8],[22,23,3,17,16,1,9],[22,23,3,17,16,1,10],[22,21,20,19,18,2,12,11],[22,21,20,19,18,2,12],[22,23,3,15,14,13],[22,23,3,15,14],[22,23,3,15],[22,23,3,17,16],[22,23,3,17],[22,21,20,19,18],[22,21,20,19],[22,21,20],[22,21],[22],[22,23],[22,23,3,15,24],[22,23,3,15,24,25],[22,23,3,15,24,25,26],[22,23,3,15,24,25,26,27],[22,23,3,15,24,25,26,27,28],[22,23,3,17,16,1,10,29],[22,21,20,19,18,2,0,4,30]],![[23,3,15,14,13,0],[23,3,17,16,1],[23,3,15,14,13,0,2],[23,3],[23,3,15,14,13,0,4],[23,3,15,14,13,0,4,5],[23,3,15,14,13,0,4,5,6],[23,3,17,16,1,9,8,7],[23,3,17,16,1,9,8],[23,3,17,16,1,9],[23,3,17,16,1,10],[23,3,17,16,1,10,11],[23,3,15,14,13,0,2,12],[23,3,15,14,13],[23,3,15,14],[23,3,15],[23,3,17,16],[23,3,17],[23,22,21,20,19,18],[23,22,21,20,19],[23,22,21,20],[23,22,21],[23,22],[23],[23,3,15,24],[23,3,15,24,25],[23,3,15,24,25,26],[23,3,15,24,25,26,27],[23,3,15,24,25,26,27,28],[23,3,17,16,1,10,29],[23,3,15,14,13,0,4,30]],![[24,15,14,13,0],[24,15,3,17,16,1],[24,15,14,13,0,2],[24,15,3],[24,15,14,13,0,4],[24,15,14,13,0,4,5],[24,15,14,13,0,4,5,6],[24,15,3,17,16,1,9,8,7],[24,15,3,17,16,1,9,8],[24,15,3,17,16,1,9],[24,15,3,17,16,1,10],[24,15,3,17,16,1,10,11],[24,15,14,13,0,2,12],[24,15,14,13],[24,15,14],[24,15],[24,15,3,17,16],[24,15,3,17],[24,15,14,13,0,2,18],[24,15,3,23,22,21,20,19],[24,15,3,23,22,21,20],[24,15,3,23,22,21],[24,15,3,23,22],[24,15,3,23],[24],[24,25],[24,25,26],[24,25,26,27],[24,25,26,27,28],[24,25,26,27,28,29],[24,15,14,13,0,4,30]],![[25,24,15,14,13,0],[25,24,15,3,17,16,1],[25,24,15,14,13,0,2],[25,24,15,3],[25,24,15,14,13,0,4],[25,24,15,14,13,0,4,5],[25,24,15,14,13,0,4,5,6],[25,24,15,3,17,16,1,9,8,7],[25,24,15,3,17,16,1,9,8],[25,24,15,3,17,16,1,9],[25,26,27,28,29,10],[25,26,27,28,29,10,11],[25,24,15,14,13,0,2,12],[25,24,15,14,13],[25,24,15,14],[25,24,15],[25,24,15,3,17,16],[25,24,15,3,17],[25,24,15,14,13,0,2,18],[25,24,15,3,23,22,21,20,19],[25,24,15,3,23,22,21,20],[25,24,15,3,23,22,21],[25,24,15,3,23,22],[25,24,15,3,23],[25,24],[25],[25,26],[25,26,27],[25,26,27,28],[25,26,27,28,29],[25,24,15,14,13,0,4,30]],![[26,25,24,15,14,13,0],[26,27,28,29,10,1],[26,25,24,15,14,13,0,2],[26,25,24,15,3],[26,25,24,15,14,13,0,4],[26,25,24,15,14,13,0,4,5],[26,25,24,15,14,13,0,4,5,6],[26,27,28,29,10,1,9,8,7],[26,27,28,29,10,1,9,8],[26,27,28,29,10,1,9],[26,27,28,29,10],[26,27,28,29,10,11],[26,27,28,29,10,11,12],[26,25,24,15,14,13],[26,25,24,15,14],[26,25,24,15],[26,25,24,15,3,17,16],[26,25,24,15,3,17],[26,25,24,15,14,13,0,2,18],[26,25,24,15,3,23,22,21,20,19],[26,25,24,15,3,23,22,21,20],[26,25,24,15,3,23,22,21],[26,25,24,15,3,23,22],[26,25,24,15,3,23],[26,25,24],[26,25],[26],[26,27],[26,27,28],[26,27,28,29],[26,25,24,15,14,13,0,4,30]],![[27,26,25,24,15,14,13,0],[27,28,29,10,1],[27,28,29,10,11,12,2],[27,26,25,24,15,3],[27,26,25,24,15,14,13,0,4],[27,26,25,24,15,14,13,0,4,5],[27,28,29,10,1,9,8,7,6],[27,28,29,10,1,9,8,7],[27,28,29,10,1,9,8],[27,28,29,10,1,9],[27,28,29,10],[27,28,29,10,11],[27,28,29,10,11,12],[27,26,25,24,15,14,13],[27,26,25,24,15,14],[27,26,25,24,15],[27,28,29,10,1,16],[27,26,25,24,15,3,17],[27,28,29,10,11,12,2,18],[27,28,29,10,11,12,2,18,19],[27,26,25,24,15,3,23,22,21,20],[27,26,25,24,15,3,23,22,21],[27,26,25,24,15,3,23,22],[27,26,25,24,15,3,23],[27,26,25,24],[27,26,25],[27,26],[27],[27,28],[27,28,29],[27,26,25,24,15,14,13,0,4,30]],![[28,29,10,11,12,2,0],[28,29,10,1],[28,29,10,11,12,2],[28,27,26,25,24,15,3],[28,29,10,11,12,2,0,4],[28,29,10,1,9,8,7,6,5],[28,29,10,1,9,8,7,6],[28,29,10,1,9,8,7],[28,29,10,1,9,8],[28,29,10,1,9],[28,29,10],[28,29,10,11],[28,29,10,11,12],[28,27,26,25,24,15,14,13],[28,27,26,25,24,15,14],[28,27,26,25,24,15],[28,29,10,1,16],[28,29,10,1,16,17],[28,29,10,11,12,2,18],[28,29,10,11,12,2,18,19],[28,29,10,11,12,2,18,19,20],[28,27,26,25,24,15,3,23,22,21],[28,27,26,25,24,15,3,23,22],[28,27,26,25,24,15,3,23],[28,27,26,25,24],[28,27,26,25],[28,27,26],[28,27],[28],[28,29],[28,29,10,11,12,2,0,4,30]],![[29,10,11,12,2,0],[29,10,1],[29,10,11,12,2],[29,10,1,16,17,3],[29,10,11,12,2,0,4],[29,10,1,9,8,7,6,5],[29,10,1,9,8,7,6],[29,10,1,9,8,7],[29,10,1,9,8],[29,10,1,9],[29,10],[29,10,11],[29,10,11,12],[29,10,11,12,2,0,13],[29,10,1,16,17,3,15,14],[29,10,1,16,17,3,15],[29,10,1,16],[29,10,1,16,17],[29,10,11,12,2,18],[29,10,11,12,2,18,19],[29,10,11,12,2,18,19,20],[29,10,1,16,17,3,23,22,21],[29,10,1,16,17,3,23,22],[29,10,1,16,17,3,23],[29,28,27,26,25,24],[29,28,27,26,25],[29,28,27,26],[29,28,27],[29,28],[29],[29,10,11,12,2,0,4,30]],![[30,4,0],[30,4,0,2,12,11,10,1],[30,4,0,2],[30,4,0,13,14,15,3],[30,4],[30,4,5],[30,4,5,6],[30,4,5,6,7],[30,4,5,6,7,8],[30,4,5,6,7,8,9],[30,4,0,2,12,11,10],[30,4,0,2,12,11],[30,4,0,2,12],[30,4,0,13],[30,4,0,13,14],[30,4,0,13,14,15],[30,4,0,2,12,11,10,1,16],[30,4,0,13,14,15,3,17],[30,4,0,2,18],[30,4,0,2,18,19],[30,4,0,2,18,19,20],[30,4,0,2,18,19,20,21],[30,4,0,2,18,19,20,21,22],[30,4,0,13,14,15,3,23],[30,4,0,13,14,15,24],[30,4,0,13,14,15,24,25],[30,4,0,13,14,15,24,25,26],[30,4,0,2,12,11,10,29,28,27],[30,4,0,2,12,11,10,29,28],[30,4,0,2,12,11,10,29],[30]]]
def oracle (u v : Fin 31) : Option (List (Fin 31)) := some (paths u v)
def distance : Fin 31 → Fin 31 → ℕ := ![![0,5,1,4,1,2,3,4,5,6,4,3,2,1,2,3,6,5,2,3,4,5,6,5,4,5,6,7,6,5,2],![5,0,4,3,6,5,4,3,2,1,1,2,3,6,5,4,1,2,5,6,7,6,5,4,5,6,5,4,3,2,7],![1,4,0,5,2,3,4,5,6,5,3,2,1,2,3,4,5,6,1,2,3,4,5,6,5,6,7,6,5,4,3],![4,3,5,0,5,6,7,6,5,4,4,5,6,3,2,1,2,1,6,5,4,3,2,1,2,3,4,5,6,5,6],![1,6,2,5,0,1,2,3,4,5,5,4,3,2,3,4,7,6,3,4,5,6,7,6,5,6,7,8,7,6,1],![2,5,3,6,1,0,1,2,3,4,6,5,4,3,4,5,6,7,4,5,6,7,8,7,6,7,8,9,8,7,2],![3,4,4,7,2,1,0,1,2,3,5,6,5,4,5,6,5,6,5,6,7,8,9,8,7,8,9,8,7,6,3],![4,3,5,6,3,2,1,0,1,2,4,5,6,5,6,7,4,5,6,7,8,9,8,7,8,9,8,7,6,5,4],![5,2,6,5,4,3,2,1,0,1,3,4,5,6,7,6,3,4,7,8,9,8,7,6,7,8,7,6,5,4,5],![6,1,5,4,5,4,3,2,1,0,2,3,4,7,6,5,2,3,6,7,8,7,6,5,6,7,6,5,4,3,6],![4,1,3,4,5,6,5,4,3,2,0,1,2,5,6,5,2,3,4,5,6,7,6,5,6,5,4,3,2,1,6],![3,2,2,5,4,5,6,5,4,3,1,0,1,4,5,6,3,4,3,4,5,6,7,6,7,6,5,4,3,2,5],![2,3,1,6,3,4,5,6,5,4,2,1,0,3,4,5,4,5,2,3,4,5,6,7,6,7,6,5,4,3,4],![1,6,2,3,2,3,4,5,6,7,5,4,3,0,1,2,5,4,3,4,5,6,5,4,3,4,5,6,7,6,3],![2,5,3,2,3,4,5,6,7,6,6,5,4,1,0,1,4,3,4,5,6,5,4,3,2,3,4,5,6,7,4],![3,4,4,1,4,5,6,7,6,5,5,6,5,2,1,0,3,2,5,6,5,4,3,2,1,2,3,4,5,6,5],![6,1,5,2,7,6,5,4,3,2,2,3,4,5,4,3,0,1,6,7,6,5,4,3,4,5,6,5,4,3,8],![5,2,6,1,6,7,6,5,4,3,3,4,5,4,3,2,1,0,7,6,5,4,3,2,3,4,5,6,5,4,7],![2,5,1,6,3,4,5,6,7,6,4,3,2,3,4,5,6,7,0,1,2,3,4,5,6,7,8,7,6,5,4],![3,6,2,5,4,5,6,7,8,7,5,4,3,4,5,6,7,6,1,0,1,2,3,4,7,8,9,8,7,6,5],![4,7,3,4,5,6,7,8,9,8,6,5,4,5,6,5,6,5,2,1,0,1,2,3,6,7,8,9,8,7,6],![5,6,4,3,6,7,8,9,8,7,7,6,5,6,5,4,5,4,3,2,1,0,1,2,5,6,7,8,9,8,7],![6,5,5,2,7,8,9,8,7,6,6,7,6,5,4,3,4,3,4,3,2,1,0,1,4,5,6,7,8,7,8],![5,4,6,1,6,7,8,7,6,5,5,6,7,4,3,2,3,2,5,4,3,2,1,0,3,4,5,6,7,6,7],![4,5,5,2,5,6,7,8,7,6,6,7,6,3,2,1,4,3,6,7,6,5,4,3,0,1,2,3,4,5,6],![5,6,6,3,6,7,8,9,8,7,5,6,7,4,3,2,5,4,7,8,7,6,5,4,1,0,1,2,3,4,7],![6,5,7,4,7,8,9,8,7,6,4,5,6,5,4,3,6,5,8,9,8,7,6,5,2,1,0,1,2,3,8],![7,4,6,5,8,9,8,7,6,5,3,4,5,6,5,4,5,6,7,8,9,8,7,6,3,2,1,0,1,2,9],![6,3,5,6,7,8,7,6,5,4,2,3,4,7,6,5,4,5,6,7,8,9,8,7,4,3,2,1,0,1,8],![5,2,4,5,6,7,6,5,4,3,1,2,3,6,7,6,3,4,5,6,7,8,7,6,5,4,3,2,1,0,7],![2,7,3,6,1,2,3,4,5,6,6,5,4,3,4,5,8,7,4,5,6,7,8,7,6,7,8,9,8,7,0]]
def lengths (u v : Fin 31) : Option ℕ := some (distance u v)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem neighbors_valid : ∀ u v, v∈neighbors u → H.Adj u v := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem path_row0 : ∀ v : Fin 31, OldPathValid H 0 v (paths 0 v) := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem path_row1 : ∀ v : Fin 31, OldPathValid H 1 v (paths 1 v) := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem path_row2 : ∀ v : Fin 31, OldPathValid H 2 v (paths 2 v) := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem path_row3 : ∀ v : Fin 31, OldPathValid H 3 v (paths 3 v) := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem path_row4 : ∀ v : Fin 31, OldPathValid H 4 v (paths 4 v) := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem path_row5 : ∀ v : Fin 31, OldPathValid H 5 v (paths 5 v) := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem path_row6 : ∀ v : Fin 31, OldPathValid H 6 v (paths 6 v) := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem path_row7 : ∀ v : Fin 31, OldPathValid H 7 v (paths 7 v) := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem path_row8 : ∀ v : Fin 31, OldPathValid H 8 v (paths 8 v) := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem path_row9 : ∀ v : Fin 31, OldPathValid H 9 v (paths 9 v) := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem path_row10 : ∀ v : Fin 31, OldPathValid H 10 v (paths 10 v) := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem path_row11 : ∀ v : Fin 31, OldPathValid H 11 v (paths 11 v) := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem path_row12 : ∀ v : Fin 31, OldPathValid H 12 v (paths 12 v) := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem path_row13 : ∀ v : Fin 31, OldPathValid H 13 v (paths 13 v) := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem path_row14 : ∀ v : Fin 31, OldPathValid H 14 v (paths 14 v) := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem path_row15 : ∀ v : Fin 31, OldPathValid H 15 v (paths 15 v) := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem path_row16 : ∀ v : Fin 31, OldPathValid H 16 v (paths 16 v) := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem path_row17 : ∀ v : Fin 31, OldPathValid H 17 v (paths 17 v) := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem path_row18 : ∀ v : Fin 31, OldPathValid H 18 v (paths 18 v) := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem path_row19 : ∀ v : Fin 31, OldPathValid H 19 v (paths 19 v) := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem path_row20 : ∀ v : Fin 31, OldPathValid H 20 v (paths 20 v) := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem path_row21 : ∀ v : Fin 31, OldPathValid H 21 v (paths 21 v) := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem path_row22 : ∀ v : Fin 31, OldPathValid H 22 v (paths 22 v) := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem path_row23 : ∀ v : Fin 31, OldPathValid H 23 v (paths 23 v) := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem path_row24 : ∀ v : Fin 31, OldPathValid H 24 v (paths 24 v) := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem path_row25 : ∀ v : Fin 31, OldPathValid H 25 v (paths 25 v) := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem path_row26 : ∀ v : Fin 31, OldPathValid H 26 v (paths 26 v) := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem path_row27 : ∀ v : Fin 31, OldPathValid H 27 v (paths 27 v) := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem path_row28 : ∀ v : Fin 31, OldPathValid H 28 v (paths 28 v) := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem path_row29 : ∀ v : Fin 31, OldPathValid H 29 v (paths 29 v) := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem path_row30 : ∀ v : Fin 31, OldPathValid H 30 v (paths 30 v) := by decide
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

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem path_lengths : ∀ u v : Fin 31, (paths u v).length-1=distance u v := by decide
theorem lengths_valid : LengthSummaryValid oracle lengths := by
  intro u v d hd
  refine ⟨paths u v,rfl,?_⟩
  change some (distance u v)=some d at hd
  exact (path_lengths u v).trans (Option.some.inj hd)

def S : Finset (Fin 31) := {0, 4, 5, 30}
def rootM (other : Fin 31) : Fin 12 → Option (Fin 31) :=
  rowRootAssignment center anchor other
def allow (A : Fin 12 → Fin 31) (p : OverlapPattern) : Bool := patternMatePhase (phase A) p
def prune (state : PartialState (Fin 31)) : Bool := allNecessaryPrune neighbors anchor lengths state
def stream (other : Fin 31) : List (PartialState (Fin 31)) :=
  enumerateFilteredStates allow prune S (rootM other) faces

def portP : Fin 31 := 0
def portQ : Fin 31 := 30
def centerFace : Fin 4 := 0
def centerPos : Fin 12 := 11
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

def expected0 : List (PartialState (Fin 31)) := [(Finset.univ,![some 4,some 5,none,none,none,none,none,none,none,none,some 2,some 0]),(Finset.univ,![some 4,some 5,none,none,some 27,some 26,none,none,none,none,some 2,some 0]),(Finset.univ,![some 4,some 5,none,none,none,none,none,none,some 19,some 18,some 2,some 0]),(Finset.univ,![some 4,some 5,none,none,some 27,some 26,none,none,some 19,some 18,some 2,some 0]),(Finset.univ,![some 4,some 5,none,none,none,none,some 21,some 20,some 19,some 18,some 2,some 0]),(Finset.univ,![some 4,some 5,some 6,some 7,none,none,none,none,none,none,some 2,some 0]),(Finset.univ,![some 4,some 5,some 6,some 7,none,none,none,none,some 19,some 18,some 2,some 0]),(Finset.univ,![some 4,some 5,some 6,some 7,none,none,some 21,some 20,some 19,some 18,some 2,some 0]),(Finset.univ,![some 4,some 5,none,none,none,none,none,none,some 11,some 12,some 2,some 0])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem stream0_exact : stream 0=expected0 := by decide
def input0 : List Char := "D20CIeD20CIeN90123456789ABCDEFGHIJKLMNOPQRSTcbaZYXCW02CBATSRYX567891GH3NMLKJcbQPOFEDCG198765XYZaLMN3HGD20CIeCG1987ZabcJKLMN3HGNH0123456789ABCDEFGHIJKLMNOPQRSTaZCW045XYZabcBC2IJKLMN3HG1ATSRQPOFED".toList
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem leaves0_checked : foldStates (fun state => checkLeaf (RowTargets.targets.drop 11)
    (extensionEdges edges (cycleLabel state.2)) [] (cycleLabel state.2)) expected0 input0=some [] := by decide
theorem enumeration0_checked : checkEnumeration (RowTargets.targets.drop 11)
    edges [] allow prune S (rootM 0) faces input0=some [] := by
  rw [checkEnumeration,←foldFilteredEnumeration_eq,show enumerateFilteredStates allow prune S (rootM 0) faces=expected0 from stream0_exact]
  exact leaves0_checked

def expected30 : List (PartialState (Fin 31)) := [(Finset.univ,![some 4,some 5,none,none,none,none,none,none,none,none,none,some 30]),(Finset.univ,![some 4,some 5,none,none,some 27,some 26,none,none,none,none,none,some 30]),(Finset.univ,![some 4,some 5,none,none,none,none,some 29,some 28,none,none,none,some 30]),(Finset.univ,![some 4,some 5,none,none,none,none,some 27,some 26,none,none,none,some 30]),(Finset.univ,![some 4,some 5,none,none,none,none,some 23,some 22,none,none,none,some 30]),(Finset.univ,![some 4,some 5,none,none,none,none,some 17,some 16,none,none,none,some 30]),(Finset.univ,![some 4,some 5,some 6,some 7,none,none,none,none,none,none,none,some 30]),(Finset.univ,![some 4,some 5,some 6,some 7,some 8,some 9,none,none,none,none,none,some 30])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem stream30_exact : stream 30=expected30 := by decide
def input30 : List Char := "CW02CBATSRQPOF3HG198765XYZabcdefU4CG02CBATSRQbcdefU4CW02IJKLMN3HG1ATaZYX54UfedSRQPOFEDCW02IJKLMN3HG1ATSRaZYX54UfedQPOFEDCG02CBA1GH3NMdefU4CG02IJKLMN3HGdefU4NA0123456789ABCDEFGHIJKLMNOPQRSTUfedcbaZCG04Ufedcb91GH3FED".toList
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem leaves30_checked : foldStates (fun state => checkLeaf (RowTargets.targets.drop 11)
    (extensionEdges edges (cycleLabel state.2)) [] (cycleLabel state.2)) expected30 input30=some [] := by decide
theorem enumeration30_checked : checkEnumeration (RowTargets.targets.drop 11)
    edges [] allow prune S (rootM 30) faces input30=some [] := by
  rw [checkEnumeration,←foldFilteredEnumeration_eq,show enumerateFilteredStates allow prune S (rootM 30) faces=expected30 from stream30_exact]
  exact leaves30_checked

#print axioms oracle_valid
#print axioms enumeration0_checked
#print axioms enumeration30_checked
end ThetaFiveMissing.RowData10
