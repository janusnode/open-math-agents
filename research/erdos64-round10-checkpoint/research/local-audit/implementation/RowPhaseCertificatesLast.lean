import OddPhaseLabels
/-! Literal finite matching-phase constraints from the row catalogue.
Each shared label and unique compatible assignment is kernel checked below.
The JSON and Python are data generation only; actual-graph use additionally
requires an explicit injective-label binding to the recorded cycle copies. -/
namespace OddContact.RowPhaseCertificatesFast
open Fin.NatCast
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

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

namespace R_incidence2_2
-- Source: facesl-incidence2-2.json; SHA256 b333b754283ea0916c89ddcab781cc9c3126c0a9a84864fc1f701556af1d6c71
def faces : Fin 5 → Fin 12 → ℕ := ![![0,2,12,11,10,1,9,8,7,6,5,4],![1,9,8,29,28,27,26,25,24,12,11,10],![0,2,12,11,10,1,16,17,3,15,14,13],![0,2,18,19,20,21,22,23,3,15,14,13],![3,15,14,13,35,34,33,32,31,30,22,23]]
def constraints : List (PhaseConstraint 5) := [(0,2,1,9),(2,1,3,1),(2,8,4,0)]
def stored : Fin 5 → Fin 2 := ![0,1,0,0,0]
theorem shared : ∀ c∈constraints, SharedPhaseConstraint faces c := by
  intro c hc
  simp only [constraints,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl <;> unfold SharedPhaseConstraint <;> decide
private theorem force0 : ∀ x y : Fin 2,
    phaseNeighbor (faces 0) x 2=phaseNeighbor (faces 1) y 9 → x=0 ∧ y=1 := by
  decide
private theorem force1 : ∀ x y : Fin 2,
    phaseNeighbor (faces 2) x 1=phaseNeighbor (faces 3) y 1 → x=0 ∧ y=0 := by
  decide
private theorem force2 : ∀ x y : Fin 2,
    phaseNeighbor (faces 2) x 8=phaseNeighbor (faces 4) y 0 → x=0 ∧ y=0 := by
  decide
theorem unique : ∀ sigma : Fin 5 → Fin 2,
    phaseConstraintsBool faces constraints sigma=true → sigma=stored := by
  intro sigma hs
  have match0 : phaseNeighbor (faces 0) (sigma 0) 2=
      phaseNeighbor (faces 1) (sigma 1) 9 :=
    of_decide_eq_true (List.all_eq_true.mp hs (0,2,1,9) (by decide))
  have forced0 := force0 (sigma 0) (sigma 1) match0
  have match1 : phaseNeighbor (faces 2) (sigma 2) 1=
      phaseNeighbor (faces 3) (sigma 3) 1 :=
    of_decide_eq_true (List.all_eq_true.mp hs (2,1,3,1) (by decide))
  have forced1 := force1 (sigma 2) (sigma 3) match1
  have match2 : phaseNeighbor (faces 2) (sigma 2) 8=
      phaseNeighbor (faces 4) (sigma 4) 0 :=
    of_decide_eq_true (List.all_eq_true.mp hs (2,8,4,0) (by decide))
  have forced2 := force2 (sigma 2) (sigma 4) match2
  funext a
  fin_cases a
  · exact forced0.1
  · exact forced0.2
  · exact forced1.1
  · exact forced1.2
  · exact forced2.2
end R_incidence2_2

namespace R_incidence2_3
-- Source: facesl-incidence2-3.json; SHA256 46d9ecd6947bda48d435af63d6789b07e506874478e2d7ced93818b37c6b01cf
def faces : Fin 5 → Fin 12 → ℕ := ![![0,2,12,11,10,1,9,8,7,6,5,4],![1,9,8,31,30,29,28,27,26,25,24,10],![0,2,12,11,10,1,16,17,3,15,14,13],![0,2,18,19,20,21,22,23,3,15,14,13],![1,10,24,25,32,33,34,35,15,3,17,16]]
def constraints : List (PhaseConstraint 5) := [(0,4,1,11),(2,1,3,1),(0,4,4,1)]
def stored : Fin 5 → Fin 2 := ![0,1,0,0,0]
theorem shared : ∀ c∈constraints, SharedPhaseConstraint faces c := by
  intro c hc
  simp only [constraints,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl <;> unfold SharedPhaseConstraint <;> decide
private theorem force0 : ∀ x y : Fin 2,
    phaseNeighbor (faces 0) x 4=phaseNeighbor (faces 1) y 11 → x=0 ∧ y=1 := by
  decide
private theorem force1 : ∀ x y : Fin 2,
    phaseNeighbor (faces 2) x 1=phaseNeighbor (faces 3) y 1 → x=0 ∧ y=0 := by
  decide
private theorem force2 : ∀ x y : Fin 2,
    phaseNeighbor (faces 0) x 4=phaseNeighbor (faces 4) y 1 → x=0 ∧ y=0 := by
  decide
theorem unique : ∀ sigma : Fin 5 → Fin 2,
    phaseConstraintsBool faces constraints sigma=true → sigma=stored := by
  intro sigma hs
  have match0 : phaseNeighbor (faces 0) (sigma 0) 4=
      phaseNeighbor (faces 1) (sigma 1) 11 :=
    of_decide_eq_true (List.all_eq_true.mp hs (0,4,1,11) (by decide))
  have forced0 := force0 (sigma 0) (sigma 1) match0
  have match1 : phaseNeighbor (faces 2) (sigma 2) 1=
      phaseNeighbor (faces 3) (sigma 3) 1 :=
    of_decide_eq_true (List.all_eq_true.mp hs (2,1,3,1) (by decide))
  have forced1 := force1 (sigma 2) (sigma 3) match1
  have match2 : phaseNeighbor (faces 0) (sigma 0) 4=
      phaseNeighbor (faces 4) (sigma 4) 1 :=
    of_decide_eq_true (List.all_eq_true.mp hs (0,4,4,1) (by decide))
  have forced2 := force2 (sigma 0) (sigma 4) match2
  funext a
  fin_cases a
  · exact forced0.1
  · exact forced0.2
  · exact forced1.1
  · exact forced1.2
  · exact forced2.2
end R_incidence2_3

namespace R_incidence2_4
-- Source: facesl-incidence2-4.json; SHA256 77628190c34d6f5e936ca80e4f558773b7f1c71ce1ba71e78152606978e4960f
def faces : Fin 5 → Fin 12 → ℕ := ![![0,2,12,11,10,1,9,8,7,6,5,4],![0,2,18,19,30,31,32,33,34,35,5,4],![0,2,12,11,10,1,16,17,3,15,14,13],![0,2,18,19,20,21,22,23,3,15,14,13],![1,10,29,28,27,26,25,24,15,3,17,16]]
def constraints : List (PhaseConstraint 5) := [(0,1,1,1),(2,1,3,1),(0,4,4,1)]
def stored : Fin 5 → Fin 2 := ![0,0,0,0,0]
theorem shared : ∀ c∈constraints, SharedPhaseConstraint faces c := by
  intro c hc
  simp only [constraints,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl <;> unfold SharedPhaseConstraint <;> decide
private theorem force0 : ∀ x y : Fin 2,
    phaseNeighbor (faces 0) x 1=phaseNeighbor (faces 1) y 1 → x=0 ∧ y=0 := by
  decide
private theorem force1 : ∀ x y : Fin 2,
    phaseNeighbor (faces 2) x 1=phaseNeighbor (faces 3) y 1 → x=0 ∧ y=0 := by
  decide
private theorem force2 : ∀ x y : Fin 2,
    phaseNeighbor (faces 0) x 4=phaseNeighbor (faces 4) y 1 → x=0 ∧ y=0 := by
  decide
theorem unique : ∀ sigma : Fin 5 → Fin 2,
    phaseConstraintsBool faces constraints sigma=true → sigma=stored := by
  intro sigma hs
  have match0 : phaseNeighbor (faces 0) (sigma 0) 1=
      phaseNeighbor (faces 1) (sigma 1) 1 :=
    of_decide_eq_true (List.all_eq_true.mp hs (0,1,1,1) (by decide))
  have forced0 := force0 (sigma 0) (sigma 1) match0
  have match1 : phaseNeighbor (faces 2) (sigma 2) 1=
      phaseNeighbor (faces 3) (sigma 3) 1 :=
    of_decide_eq_true (List.all_eq_true.mp hs (2,1,3,1) (by decide))
  have forced1 := force1 (sigma 2) (sigma 3) match1
  have match2 : phaseNeighbor (faces 0) (sigma 0) 4=
      phaseNeighbor (faces 4) (sigma 4) 1 :=
    of_decide_eq_true (List.all_eq_true.mp hs (0,4,4,1) (by decide))
  have forced2 := force2 (sigma 0) (sigma 4) match2
  funext a
  fin_cases a
  · exact forced0.1
  · exact forced0.2
  · exact forced1.1
  · exact forced1.2
  · exact forced2.2
end R_incidence2_4

namespace R_incidence2_5
-- Source: facesl-incidence2-5.json; SHA256 9e12151d56699446c9a18c589d5812f8a3437dafc454d04476a76f8460c4a9f3
def faces : Fin 5 → Fin 12 → ℕ := ![![0,2,12,11,10,1,9,8,7,6,5,4],![4,5,6,7,37,36,35,34,33,32,31,30],![0,2,12,11,10,1,16,17,3,15,14,13],![0,2,18,19,20,21,22,23,3,15,14,13],![1,10,29,28,27,26,25,24,15,3,17,16]]
def constraints : List (PhaseConstraint 5) := [(0,8,1,3),(2,1,3,1),(0,4,4,1)]
def stored : Fin 5 → Fin 2 := ![0,0,0,0,0]
theorem shared : ∀ c∈constraints, SharedPhaseConstraint faces c := by
  intro c hc
  simp only [constraints,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl <;> unfold SharedPhaseConstraint <;> decide
private theorem force0 : ∀ x y : Fin 2,
    phaseNeighbor (faces 0) x 8=phaseNeighbor (faces 1) y 3 → x=0 ∧ y=0 := by
  decide
private theorem force1 : ∀ x y : Fin 2,
    phaseNeighbor (faces 2) x 1=phaseNeighbor (faces 3) y 1 → x=0 ∧ y=0 := by
  decide
private theorem force2 : ∀ x y : Fin 2,
    phaseNeighbor (faces 0) x 4=phaseNeighbor (faces 4) y 1 → x=0 ∧ y=0 := by
  decide
theorem unique : ∀ sigma : Fin 5 → Fin 2,
    phaseConstraintsBool faces constraints sigma=true → sigma=stored := by
  intro sigma hs
  have match0 : phaseNeighbor (faces 0) (sigma 0) 8=
      phaseNeighbor (faces 1) (sigma 1) 3 :=
    of_decide_eq_true (List.all_eq_true.mp hs (0,8,1,3) (by decide))
  have forced0 := force0 (sigma 0) (sigma 1) match0
  have match1 : phaseNeighbor (faces 2) (sigma 2) 1=
      phaseNeighbor (faces 3) (sigma 3) 1 :=
    of_decide_eq_true (List.all_eq_true.mp hs (2,1,3,1) (by decide))
  have forced1 := force1 (sigma 2) (sigma 3) match1
  have match2 : phaseNeighbor (faces 0) (sigma 0) 4=
      phaseNeighbor (faces 4) (sigma 4) 1 :=
    of_decide_eq_true (List.all_eq_true.mp hs (0,4,4,1) (by decide))
  have forced2 := force2 (sigma 0) (sigma 4) match2
  funext a
  fin_cases a
  · exact forced0.1
  · exact forced0.2
  · exact forced1.1
  · exact forced1.2
  · exact forced2.2
end R_incidence2_5

namespace R_incidence2_6
-- Source: facesl-incidence2-6.json; SHA256 0e7d8de3d19be684d6942313149f45aa7446c365353bb155937c3ab145133c0b
def faces : Fin 5 → Fin 12 → ℕ := ![![0,4,5,6,7,8,9,1,12,2,11,10],![1,9,8,29,28,27,26,25,24,11,2,12],![0,10,11,2,12,1,14,15,16,17,3,13],![0,10,11,2,18,19,20,21,22,23,3,13],![0,10,35,34,33,32,31,30,16,17,3,13]]
def constraints : List (PhaseConstraint 5) := [(0,5,1,2),(2,3,3,3),(0,0,4,0)]
def stored : Fin 5 → Fin 2 := ![1,1,0,0,0]
theorem shared : ∀ c∈constraints, SharedPhaseConstraint faces c := by
  intro c hc
  simp only [constraints,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl <;> unfold SharedPhaseConstraint <;> decide
private theorem force0 : ∀ x y : Fin 2,
    phaseNeighbor (faces 0) x 5=phaseNeighbor (faces 1) y 2 → x=1 ∧ y=1 := by
  decide
private theorem force1 : ∀ x y : Fin 2,
    phaseNeighbor (faces 2) x 3=phaseNeighbor (faces 3) y 3 → x=0 ∧ y=0 := by
  decide
private theorem force2 : ∀ x y : Fin 2,
    phaseNeighbor (faces 0) x 0=phaseNeighbor (faces 4) y 0 → x=1 ∧ y=0 := by
  decide
theorem unique : ∀ sigma : Fin 5 → Fin 2,
    phaseConstraintsBool faces constraints sigma=true → sigma=stored := by
  intro sigma hs
  have match0 : phaseNeighbor (faces 0) (sigma 0) 5=
      phaseNeighbor (faces 1) (sigma 1) 2 :=
    of_decide_eq_true (List.all_eq_true.mp hs (0,5,1,2) (by decide))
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
end R_incidence2_6

namespace R_incidence2_7
-- Source: facesl-incidence2-7.json; SHA256 325cd1ad32aaee46545619ad098acf20e29b18005cf2d99936ca185bca00c03a
def faces : Fin 5 → Fin 12 → ℕ := ![![0,4,5,6,7,8,9,1,12,2,11,10],![1,9,8,29,28,27,26,25,24,11,2,12],![0,10,11,2,12,1,14,15,16,17,3,13],![0,10,11,2,18,19,20,21,22,23,3,13],![0,10,35,34,33,32,31,30,22,23,3,13]]
def constraints : List (PhaseConstraint 5) := [(0,5,1,2),(2,3,3,3),(0,0,4,0)]
def stored : Fin 5 → Fin 2 := ![1,1,0,0,0]
theorem shared : ∀ c∈constraints, SharedPhaseConstraint faces c := by
  intro c hc
  simp only [constraints,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl <;> unfold SharedPhaseConstraint <;> decide
private theorem force0 : ∀ x y : Fin 2,
    phaseNeighbor (faces 0) x 5=phaseNeighbor (faces 1) y 2 → x=1 ∧ y=1 := by
  decide
private theorem force1 : ∀ x y : Fin 2,
    phaseNeighbor (faces 2) x 3=phaseNeighbor (faces 3) y 3 → x=0 ∧ y=0 := by
  decide
private theorem force2 : ∀ x y : Fin 2,
    phaseNeighbor (faces 0) x 0=phaseNeighbor (faces 4) y 0 → x=1 ∧ y=0 := by
  decide
theorem unique : ∀ sigma : Fin 5 → Fin 2,
    phaseConstraintsBool faces constraints sigma=true → sigma=stored := by
  intro sigma hs
  have match0 : phaseNeighbor (faces 0) (sigma 0) 5=
      phaseNeighbor (faces 1) (sigma 1) 2 :=
    of_decide_eq_true (List.all_eq_true.mp hs (0,5,1,2) (by decide))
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
end R_incidence2_7

namespace R_incidence2_8
-- Source: facesl-incidence2-8.json; SHA256 e245a1e1dcd89c93e37416043caebf8ae2f2d32f8b2a13321143d22cd968c13e
def faces : Fin 5 → Fin 12 → ℕ := ![![0,10,11,2,12,1,14,15,16,17,3,13],![1,12,2,11,29,28,27,26,25,24,15,14],![0,4,5,6,7,8,9,1,12,2,11,10],![0,10,11,2,18,19,20,21,22,23,3,13],![0,10,35,34,33,32,31,30,22,23,3,13]]
def constraints : List (PhaseConstraint 5) := [(0,2,1,3),(2,0,3,0),(0,0,4,0)]
def stored : Fin 5 → Fin 2 := ![0,0,1,0,0]
theorem shared : ∀ c∈constraints, SharedPhaseConstraint faces c := by
  intro c hc
  simp only [constraints,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl <;> unfold SharedPhaseConstraint <;> decide
private theorem force0 : ∀ x y : Fin 2,
    phaseNeighbor (faces 0) x 2=phaseNeighbor (faces 1) y 3 → x=0 ∧ y=0 := by
  decide
private theorem force1 : ∀ x y : Fin 2,
    phaseNeighbor (faces 2) x 0=phaseNeighbor (faces 3) y 0 → x=1 ∧ y=0 := by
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
end R_incidence2_8

namespace R_incidence2_9
-- Source: facesl-incidence2-9.json; SHA256 926f3364f3bf0b1f1b48fbb391354eb738e99a6a2859f03983a7e04b50a25da5
def faces : Fin 5 → Fin 12 → ℕ := ![![0,10,11,2,12,1,14,15,16,17,3,13],![1,12,31,30,29,28,27,26,25,24,15,14],![3,13,39,38,37,36,35,34,33,32,16,17],![0,4,5,6,7,8,9,1,12,2,11,10],![0,10,11,2,18,19,20,21,22,23,3,13]]
def constraints : List (PhaseConstraint 5) := [(0,4,1,1),(2,0,4,10),(0,0,3,0)]
def stored : Fin 5 → Fin 2 := ![0,0,0,1,0]
theorem shared : ∀ c∈constraints, SharedPhaseConstraint faces c := by
  intro c hc
  simp only [constraints,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl <;> unfold SharedPhaseConstraint <;> decide
private theorem force0 : ∀ x y : Fin 2,
    phaseNeighbor (faces 0) x 4=phaseNeighbor (faces 1) y 1 → x=0 ∧ y=0 := by
  decide
private theorem force1 : ∀ x y : Fin 2,
    phaseNeighbor (faces 2) x 0=phaseNeighbor (faces 4) y 10 → x=0 ∧ y=0 := by
  decide
private theorem force2 : ∀ x y : Fin 2,
    phaseNeighbor (faces 0) x 0=phaseNeighbor (faces 3) y 0 → x=0 ∧ y=1 := by
  decide
theorem unique : ∀ sigma : Fin 5 → Fin 2,
    phaseConstraintsBool faces constraints sigma=true → sigma=stored := by
  intro sigma hs
  have match0 : phaseNeighbor (faces 0) (sigma 0) 4=
      phaseNeighbor (faces 1) (sigma 1) 1 :=
    of_decide_eq_true (List.all_eq_true.mp hs (0,4,1,1) (by decide))
  have forced0 := force0 (sigma 0) (sigma 1) match0
  have match1 : phaseNeighbor (faces 2) (sigma 2) 0=
      phaseNeighbor (faces 4) (sigma 4) 10 :=
    of_decide_eq_true (List.all_eq_true.mp hs (2,0,4,10) (by decide))
  have forced1 := force1 (sigma 2) (sigma 4) match1
  have match2 : phaseNeighbor (faces 0) (sigma 0) 0=
      phaseNeighbor (faces 3) (sigma 3) 0 :=
    of_decide_eq_true (List.all_eq_true.mp hs (0,0,3,0) (by decide))
  have forced2 := force2 (sigma 0) (sigma 3) match2
  funext a
  fin_cases a
  · exact forced0.1
  · exact forced0.2
  · exact forced1.1
  · exact forced2.2
  · exact forced1.2
end R_incidence2_9

#print axioms R_incidence2_9.unique
end OddContact.RowPhaseCertificatesFast
