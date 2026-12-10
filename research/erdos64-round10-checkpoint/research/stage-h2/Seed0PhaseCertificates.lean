import OddPhaseLabels
/-! Literal finite matching-phase constraints from the row catalogue.
Each shared label and unique compatible assignment is kernel checked below.
The JSON and Python are data generation only; actual-graph use additionally
requires an explicit injective-label binding to the recorded cycle copies. -/
namespace OddContact.RowPhaseCertificatesFast
open Fin.NatCast
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

namespace R_incidence1_0
-- Source: facesl-incidence1-0.json; SHA256 ff815ae4ac407826ae74b5ebb3e5dc49df184c543306d705128d9db9a0314e76
def faces : Fin 4 → Fin 12 → ℕ := ![![0,2,12,11,10,1,14,15,16,17,3,13],![0,2,18,19,20,21,22,23,24,25,3,13],![0,2,12,11,10,1,9,8,7,6,5,4],![1,9,8,31,30,29,28,27,26,12,11,10]]
def constraints : List (PhaseConstraint 4) := [(0,1,1,1),(2,2,3,9)]
def stored : Fin 4 → Fin 2 := ![0,0,0,1]
theorem shared : ∀ c∈constraints, SharedPhaseConstraint faces c := by
  intro c hc
  simp only [constraints,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl <;> unfold SharedPhaseConstraint <;> decide
private theorem force0 : ∀ x y : Fin 2,
    phaseNeighbor (faces 0) x 1=phaseNeighbor (faces 1) y 1 → x=0 ∧ y=0 := by
  decide
private theorem force1 : ∀ x y : Fin 2,
    phaseNeighbor (faces 2) x 2=phaseNeighbor (faces 3) y 9 → x=0 ∧ y=1 := by
  decide
theorem unique : ∀ sigma : Fin 4 → Fin 2,
    phaseConstraintsBool faces constraints sigma=true → sigma=stored := by
  intro sigma hs
  have match0 : phaseNeighbor (faces 0) (sigma 0) 1=
      phaseNeighbor (faces 1) (sigma 1) 1 :=
    of_decide_eq_true (List.all_eq_true.mp hs (0,1,1,1) (by decide))
  have forced0 := force0 (sigma 0) (sigma 1) match0
  have match1 : phaseNeighbor (faces 2) (sigma 2) 2=
      phaseNeighbor (faces 3) (sigma 3) 9 :=
    of_decide_eq_true (List.all_eq_true.mp hs (2,2,3,9) (by decide))
  have forced1 := force1 (sigma 2) (sigma 3) match1
  funext a
  fin_cases a
  · exact forced0.1
  · exact forced0.2
  · exact forced1.1
  · exact forced1.2
end R_incidence1_0

namespace R_incidence1_1
-- Source: facesl-incidence1-1.json; SHA256 9fd466b08893adef16ab8a6bd2008c7a59353bf9337f6230d06eac37c5f5dcd1
def faces : Fin 4 → Fin 12 → ℕ := ![![0,2,12,11,10,1,14,15,16,17,3,13],![0,2,18,19,20,21,22,23,24,25,3,13],![0,2,12,11,10,1,9,8,7,6,5,4],![1,9,8,7,6,31,30,29,28,27,26,10]]
def constraints : List (PhaseConstraint 4) := [(0,1,1,1),(2,4,3,11)]
def stored : Fin 4 → Fin 2 := ![0,0,0,1]
theorem shared : ∀ c∈constraints, SharedPhaseConstraint faces c := by
  intro c hc
  simp only [constraints,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl <;> unfold SharedPhaseConstraint <;> decide
private theorem force0 : ∀ x y : Fin 2,
    phaseNeighbor (faces 0) x 1=phaseNeighbor (faces 1) y 1 → x=0 ∧ y=0 := by
  decide
private theorem force1 : ∀ x y : Fin 2,
    phaseNeighbor (faces 2) x 4=phaseNeighbor (faces 3) y 11 → x=0 ∧ y=1 := by
  decide
theorem unique : ∀ sigma : Fin 4 → Fin 2,
    phaseConstraintsBool faces constraints sigma=true → sigma=stored := by
  intro sigma hs
  have match0 : phaseNeighbor (faces 0) (sigma 0) 1=
      phaseNeighbor (faces 1) (sigma 1) 1 :=
    of_decide_eq_true (List.all_eq_true.mp hs (0,1,1,1) (by decide))
  have forced0 := force0 (sigma 0) (sigma 1) match0
  have match1 : phaseNeighbor (faces 2) (sigma 2) 4=
      phaseNeighbor (faces 3) (sigma 3) 11 :=
    of_decide_eq_true (List.all_eq_true.mp hs (2,4,3,11) (by decide))
  have forced1 := force1 (sigma 2) (sigma 3) match1
  funext a
  fin_cases a
  · exact forced0.1
  · exact forced0.2
  · exact forced1.1
  · exact forced1.2
end R_incidence1_1

namespace R_incidence1_2
-- Source: facesl-incidence1-2.json; SHA256 2ad443942e396c517e23b57aeebcd10fa14086599aed9f9b05d8343efaf7a085
def faces : Fin 4 → Fin 12 → ℕ := ![![0,2,12,11,10,1,14,15,16,17,3,13],![0,2,18,19,20,21,22,23,24,25,3,13],![0,2,12,11,10,1,9,8,7,6,5,4],![1,9,8,33,32,31,30,29,28,27,26,10]]
def constraints : List (PhaseConstraint 4) := [(0,1,1,1),(2,4,3,11)]
def stored : Fin 4 → Fin 2 := ![0,0,0,1]
theorem shared : ∀ c∈constraints, SharedPhaseConstraint faces c := by
  intro c hc
  simp only [constraints,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl <;> unfold SharedPhaseConstraint <;> decide
private theorem force0 : ∀ x y : Fin 2,
    phaseNeighbor (faces 0) x 1=phaseNeighbor (faces 1) y 1 → x=0 ∧ y=0 := by
  decide
private theorem force1 : ∀ x y : Fin 2,
    phaseNeighbor (faces 2) x 4=phaseNeighbor (faces 3) y 11 → x=0 ∧ y=1 := by
  decide
theorem unique : ∀ sigma : Fin 4 → Fin 2,
    phaseConstraintsBool faces constraints sigma=true → sigma=stored := by
  intro sigma hs
  have match0 : phaseNeighbor (faces 0) (sigma 0) 1=
      phaseNeighbor (faces 1) (sigma 1) 1 :=
    of_decide_eq_true (List.all_eq_true.mp hs (0,1,1,1) (by decide))
  have forced0 := force0 (sigma 0) (sigma 1) match0
  have match1 : phaseNeighbor (faces 2) (sigma 2) 4=
      phaseNeighbor (faces 3) (sigma 3) 11 :=
    of_decide_eq_true (List.all_eq_true.mp hs (2,4,3,11) (by decide))
  have forced1 := force1 (sigma 2) (sigma 3) match1
  funext a
  fin_cases a
  · exact forced0.1
  · exact forced0.2
  · exact forced1.1
  · exact forced1.2
end R_incidence1_2

namespace R_incidence1_3
-- Source: facesl-incidence1-3.json; SHA256 a8c59dc597e46db7c760e29a8f741dc5cecf447e19738076d791312a956fac67
def faces : Fin 4 → Fin 12 → ℕ := ![![0,2,12,11,10,1,14,15,16,17,3,13],![0,2,18,19,20,21,22,23,24,25,3,13],![0,2,12,11,10,1,9,8,7,6,5,4],![1,10,11,12,31,30,29,28,27,26,15,14]]
def constraints : List (PhaseConstraint 4) := [(0,1,1,1),(2,2,3,3)]
def stored : Fin 4 → Fin 2 := ![0,0,0,0]
theorem shared : ∀ c∈constraints, SharedPhaseConstraint faces c := by
  intro c hc
  simp only [constraints,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl <;> unfold SharedPhaseConstraint <;> decide
private theorem force0 : ∀ x y : Fin 2,
    phaseNeighbor (faces 0) x 1=phaseNeighbor (faces 1) y 1 → x=0 ∧ y=0 := by
  decide
private theorem force1 : ∀ x y : Fin 2,
    phaseNeighbor (faces 2) x 2=phaseNeighbor (faces 3) y 3 → x=0 ∧ y=0 := by
  decide
theorem unique : ∀ sigma : Fin 4 → Fin 2,
    phaseConstraintsBool faces constraints sigma=true → sigma=stored := by
  intro sigma hs
  have match0 : phaseNeighbor (faces 0) (sigma 0) 1=
      phaseNeighbor (faces 1) (sigma 1) 1 :=
    of_decide_eq_true (List.all_eq_true.mp hs (0,1,1,1) (by decide))
  have forced0 := force0 (sigma 0) (sigma 1) match0
  have match1 : phaseNeighbor (faces 2) (sigma 2) 2=
      phaseNeighbor (faces 3) (sigma 3) 3 :=
    of_decide_eq_true (List.all_eq_true.mp hs (2,2,3,3) (by decide))
  have forced1 := force1 (sigma 2) (sigma 3) match1
  funext a
  fin_cases a
  · exact forced0.1
  · exact forced0.2
  · exact forced1.1
  · exact forced1.2
end R_incidence1_3

namespace R_incidence2_0
-- Source: facesl-incidence2-0.json; SHA256 8a73547566b136fb37f7435a0228ec76da97e6cdf4f55cf4aed5ab36e7cd4e3d
def faces : Fin 5 → Fin 12 → ℕ := ![![0,2,12,11,10,1,9,8,7,6,5,4],![1,9,8,31,30,29,28,27,26,12,11,10],![0,2,12,11,10,1,14,15,16,17,3,13],![0,2,12,11,35,34,33,32,24,25,3,13],![0,2,18,19,20,21,22,23,24,25,3,13]]
def constraints : List (PhaseConstraint 5) := [(0,2,1,9),(2,3,3,3),(0,0,4,0)]
def stored : Fin 5 → Fin 2 := ![0,1,0,0,0]
theorem shared : ∀ c∈constraints, SharedPhaseConstraint faces c := by
  intro c hc
  simp only [constraints,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl <;> unfold SharedPhaseConstraint <;> decide
private theorem force0 : ∀ x y : Fin 2,
    phaseNeighbor (faces 0) x 2=phaseNeighbor (faces 1) y 9 → x=0 ∧ y=1 := by
  decide
private theorem force1 : ∀ x y : Fin 2,
    phaseNeighbor (faces 2) x 3=phaseNeighbor (faces 3) y 3 → x=0 ∧ y=0 := by
  decide
private theorem force2 : ∀ x y : Fin 2,
    phaseNeighbor (faces 0) x 0=phaseNeighbor (faces 4) y 0 → x=0 ∧ y=0 := by
  decide
theorem unique : ∀ sigma : Fin 5 → Fin 2,
    phaseConstraintsBool faces constraints sigma=true → sigma=stored := by
  intro sigma hs
  have match0 : phaseNeighbor (faces 0) (sigma 0) 2=
      phaseNeighbor (faces 1) (sigma 1) 9 :=
    of_decide_eq_true (List.all_eq_true.mp hs (0,2,1,9) (by decide))
  have forced0 := force0 (sigma 0) (sigma 1) match0
  have match1 : phaseNeighbor (faces 2) (sigma 2) 3=
      phaseNeighbor (faces 3) (sigma 3) 3 :=
    of_decide_eq_true (List.all_eq_true.mp hs (2,3,3,3) (by decide))
  have forced1 := force1 (sigma 2) (sigma 3) match1
  have match2 : phaseNeighbor (faces 0) (sigma 0) 0=
      phaseNeighbor (faces 4) (sigma 4) 0 :=
    of_decide_eq_true (List.all_eq_true.mp hs (0,0,4,0) (by decide))
  have forced2 := force2 (sigma 0) (sigma 4) match2
  funext a
  fin_cases a
  · exact forced0.1
  · exact forced0.2
  · exact forced1.1
  · exact forced1.2
  · exact forced2.2
end R_incidence2_0

namespace R_incidence2_1
-- Source: facesl-incidence2-1.json; SHA256 b52fd53e1ef0572f9c68c9e29a2930e994b0ef8d1f7d8d9dd1011aea86efda76
def faces : Fin 5 → Fin 12 → ℕ := ![![0,2,12,11,10,1,14,15,16,17,3,13],![1,10,11,12,31,30,29,28,27,26,15,14],![0,2,12,11,10,1,9,8,7,6,5,4],![0,2,12,11,35,34,33,32,24,25,3,13],![0,2,18,19,20,21,22,23,24,25,3,13]]
def constraints : List (PhaseConstraint 5) := [(0,2,1,3),(2,0,3,0),(0,0,4,0)]
def stored : Fin 5 → Fin 2 := ![0,0,0,0,0]
theorem shared : ∀ c∈constraints, SharedPhaseConstraint faces c := by
  intro c hc
  simp only [constraints,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl <;> unfold SharedPhaseConstraint <;> decide
private theorem force0 : ∀ x y : Fin 2,
    phaseNeighbor (faces 0) x 2=phaseNeighbor (faces 1) y 3 → x=0 ∧ y=0 := by
  decide
private theorem force1 : ∀ x y : Fin 2,
    phaseNeighbor (faces 2) x 0=phaseNeighbor (faces 3) y 0 → x=0 ∧ y=0 := by
  decide
private theorem force2 : ∀ x y : Fin 2,
    phaseNeighbor (faces 0) x 0=phaseNeighbor (faces 4) y 0 → x=y := by
  decide
theorem unique : ∀ sigma : Fin 5 → Fin 2,
    phaseConstraintsBool faces constraints sigma=true → sigma=stored := by
  intro sigma hs
  have match0 : phaseNeighbor (faces 0) (sigma 0) 2=
      phaseNeighbor (faces 1) (sigma 1) 3 :=
    of_decide_eq_true (List.all_eq_true.mp hs (0,2,1,3) (by decide))
  have forced0 := force0 (sigma 0) (sigma 1) match0
  have match1 : phaseNeighbor (faces 2) (sigma 2) 0=
      phaseNeighbor (faces 3) (sigma 3) 0 :=
    of_decide_eq_true (List.all_eq_true.mp hs (2,0,3,0) (by decide))
  have forced1 := force1 (sigma 2) (sigma 3) match1
  have match2 : phaseNeighbor (faces 0) (sigma 0) 0=
      phaseNeighbor (faces 4) (sigma 4) 0 :=
    of_decide_eq_true (List.all_eq_true.mp hs (0,0,4,0) (by decide))
  have forced2 := force2 (sigma 0) (sigma 4) match2
  funext a
  fin_cases a
  · exact forced0.1
  · exact forced0.2
  · exact forced1.1
  · exact forced1.2
  · exact forced2.symm.trans (forced0.1)
end R_incidence2_1

#print axioms R_incidence2_1.unique
end OddContact.RowPhaseCertificatesFast
