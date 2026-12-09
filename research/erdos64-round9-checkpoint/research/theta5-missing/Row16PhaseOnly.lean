import RowTargets
import FiniteGraphHelpers
import OddAllPrunes
import OddRowRoots
import OddSupportChoice
import OddPhaseConstraints
import OddPhaseLabels
import RowPhaseCertificatesFast

namespace ThetaFiveMissing.RowData16
open SimpleGraph Function OddContact DistinctSupportIncidence
open Fin.NatCast

def edges : List (ℕ × ℕ) := [(0,2),(0,4),(0,13),(1,9),(1,10),(1,14),(2,12),(2,18),(3,13),(3,17),(3,25),(4,5),(5,6),(6,7),(7,8),(8,9),(8,31),(10,11),(11,12),(11,35),(12,26),(14,15),(15,16),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23),(23,24),(24,25),(24,32),(26,27),(27,28),(28,29),(29,30),(30,31),(32,33),(33,34),(34,35)]
abbrev H := OddContact.natEdgeGraph 36 edges
def center : Fin 36 := 8
def anchor : Fin 36 := 9
def neighbors : Fin 36 → Finset (Fin 36) := ![{2,4,13},{9,10,14},{0,12,18},{13,17,25},{0,5},{4,6},{5,7},{6,8},{7,9,31},{1,8},{1,11},{10,12,35},{2,11,26},{0,3},{1,15},{14,16},{15,17},{3,16},{2,19},{18,20},{19,21},{20,22},{21,23},{22,24},{23,25,32},{3,24},{12,27},{26,28},{27,29},{28,30},{29,31},{8,30},{24,33},{32,34},{33,35},{11,34}]

def face0Labels : Fin 12 → Fin 36 := ![0,2,12,11,10,1,9,8,7,6,5,4]
def face0 : (cycleGraph 12).Copy H :=
  copyOfNext (n := 10) H face0Labels (by decide) (by decide)

def face1Labels : Fin 12 → Fin 36 := ![1,9,8,31,30,29,28,27,26,12,11,10]
def face1 : (cycleGraph 12).Copy H :=
  copyOfNext (n := 10) H face1Labels (by decide) (by decide)

def face2Labels : Fin 12 → Fin 36 := ![0,2,12,11,10,1,14,15,16,17,3,13]
def face2 : (cycleGraph 12).Copy H :=
  copyOfNext (n := 10) H face2Labels (by decide) (by decide)

def face3Labels : Fin 12 → Fin 36 := ![0,2,12,11,35,34,33,32,24,25,3,13]
def face3 : (cycleGraph 12).Copy H :=
  copyOfNext (n := 10) H face3Labels (by decide) (by decide)

def face4Labels : Fin 12 → Fin 36 := ![0,2,18,19,20,21,22,23,24,25,3,13]
def face4 : (cycleGraph 12).Copy H :=
  copyOfNext (n := 10) H face4Labels (by decide) (by decide)

def indexed : Fin 5 → (cycleGraph 12).Copy H := ![face0,face1,face2,face3,face4]
def copies : List ((cycleGraph 12).Copy H) := [face0,face1,face2,face3,face4]
def faces : List (Fin 12 → Fin 36) := faceFunctions copies
def links : List (PhaseConstraint 5) := [(0,2,1,9),(2,3,3,3),(0,0,4,0)]
def stored : Fin 5 → Fin 2 := ![0,1,0,0,0]
set_option maxRecDepth 100000 in
theorem links_shared : ∀ c∈links, SharedPhaseConstraint (fun a i => indexed a i) c := by
  intro c hc
  simp only [links,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl
  all_goals unfold SharedPhaseConstraint; decide
set_option maxRecDepth 100000 in
theorem phases_unique : ∀ sigma : Fin 5 → Fin 2,
    phaseConstraintsBool (fun a i => indexed a i) links sigma=true → sigma=stored := by
  intro sigma hs
  apply OddContact.RowPhaseCertificatesFast.R_incidence2_0.unique sigma
  change phaseConstraintsBool (fun a i => (indexed a i).val) links sigma=true
  rw [phaseConstraintsBool_map Fin.val Fin.val_injective]
  exact hs


#print axioms phases_unique
end ThetaFiveMissing.RowData16
