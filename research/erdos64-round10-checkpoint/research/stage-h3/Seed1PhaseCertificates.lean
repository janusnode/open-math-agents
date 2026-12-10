import OddPhaseLabels
/-! Literal finite matching-phase constraints from the row catalogue.
Each shared label and unique compatible assignment is kernel checked below.
The JSON and Python are data generation only; actual-graph use additionally
requires an explicit injective-label binding to the recorded cycle copies. -/
namespace OddContact.RowPhaseCertificatesFast
open Fin.NatCast
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

namespace R_stage2_1_4
-- Source: facesl-stage2-1-4.json; SHA256 9caeec056a04f819344ebadd36e885e7192c14c7bc2d6761cf0fb3814f238a0a
def faces : Fin 3 → Fin 12 → ℕ := ![![0,2,12,11,10,1,9,8,7,6,5,4],![0,2,12,11,10,1,16,17,3,15,14,13],![0,2,18,19,20,21,22,23,3,15,14,13]]
def constraints : List (PhaseConstraint 3) := [(0,0,1,0),(0,0,2,0)]
def stored : Fin 3 → Fin 2 := ![0,0,0]
theorem shared : ∀ c∈constraints, SharedPhaseConstraint faces c := by
  intro c hc
  simp only [constraints,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl <;> unfold SharedPhaseConstraint <;> decide
private theorem force0 : ∀ x y : Fin 2,
    phaseNeighbor (faces 0) x 0=phaseNeighbor (faces 1) y 0 → x=0 ∧ y=0 := by
  decide
private theorem force1 : ∀ x y : Fin 2,
    phaseNeighbor (faces 0) x 0=phaseNeighbor (faces 2) y 0 → x=0 ∧ y=0 := by
  decide
theorem unique : ∀ sigma : Fin 3 → Fin 2,
    phaseConstraintsBool faces constraints sigma=true → sigma=stored := by
  intro sigma hs
  have match0 : phaseNeighbor (faces 0) (sigma 0) 0=
      phaseNeighbor (faces 1) (sigma 1) 0 :=
    of_decide_eq_true (List.all_eq_true.mp hs (0,0,1,0) (by decide))
  have forced0 := force0 (sigma 0) (sigma 1) match0
  have match1 : phaseNeighbor (faces 0) (sigma 0) 0=
      phaseNeighbor (faces 2) (sigma 2) 0 :=
    of_decide_eq_true (List.all_eq_true.mp hs (0,0,2,0) (by decide))
  have forced1 := force1 (sigma 0) (sigma 2) match1
  funext a
  fin_cases a
  · exact forced0.1
  · exact forced0.2
  · exact forced1.2
end R_stage2_1_4

namespace R_incidence1_4
-- Source: facesl-incidence1-4.json; SHA256 b2b1f146b80503fe4e2d05dbfd27edfd311337b654c8e0a829712b2f5ccaf195
def faces : Fin 4 → Fin 12 → ℕ := ![![0,2,12,11,10,1,16,17,3,15,14,13],![0,2,18,19,20,21,22,23,3,15,14,13],![0,2,12,11,10,1,9,8,7,6,5,4],![1,9,8,29,28,27,26,25,24,12,11,10]]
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
end R_incidence1_4

namespace R_incidence1_5
-- Source: facesl-incidence1-5.json; SHA256 d212daf62a0a7e378699798e24577b191574993960ca7fe1fad0522dd8b9b7be
def faces : Fin 4 → Fin 12 → ℕ := ![![0,2,12,11,10,1,16,17,3,15,14,13],![0,2,18,19,20,21,22,23,3,15,14,13],![0,2,12,11,10,1,9,8,7,6,5,4],![1,9,8,7,6,29,28,27,26,25,24,10]]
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
end R_incidence1_5

namespace R_incidence1_6
-- Source: facesl-incidence1-6.json; SHA256 1299c1ddcb6d112449d87b393c06d0a56c613ebd3c05c295429ff174f60d69fc
def faces : Fin 4 → Fin 12 → ℕ := ![![0,2,12,11,10,1,16,17,3,15,14,13],![0,2,18,19,20,21,22,23,3,15,14,13],![0,2,12,11,10,1,9,8,7,6,5,4],![1,9,8,31,30,29,28,27,26,25,24,10]]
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
end R_incidence1_6

namespace R_incidence1_7
-- Source: facesl-incidence1-7.json; SHA256 3eccbf9d6a81a2220155bca4aaf9c1b2c9086c9584f8da006f83dc5d58bce0e6
def faces : Fin 4 → Fin 12 → ℕ := ![![0,2,12,11,10,1,9,8,7,6,5,4],![0,2,12,11,10,1,16,17,3,15,14,13],![0,2,18,19,20,21,22,23,3,15,14,13],![1,10,29,28,27,26,25,24,15,3,17,16]]
def constraints : List (PhaseConstraint 4) := [(0,0,1,0),(2,8,3,9)]
def stored : Fin 4 → Fin 2 := ![0,0,0,0]
theorem shared : ∀ c∈constraints, SharedPhaseConstraint faces c := by
  intro c hc
  simp only [constraints,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl <;> unfold SharedPhaseConstraint <;> decide
private theorem force0 : ∀ x y : Fin 2,
    phaseNeighbor (faces 0) x 0=phaseNeighbor (faces 1) y 0 → x=0 ∧ y=0 := by
  decide
private theorem force1 : ∀ x y : Fin 2,
    phaseNeighbor (faces 2) x 8=phaseNeighbor (faces 3) y 9 → x=0 ∧ y=0 := by
  decide
theorem unique : ∀ sigma : Fin 4 → Fin 2,
    phaseConstraintsBool faces constraints sigma=true → sigma=stored := by
  intro sigma hs
  have match0 : phaseNeighbor (faces 0) (sigma 0) 0=
      phaseNeighbor (faces 1) (sigma 1) 0 :=
    of_decide_eq_true (List.all_eq_true.mp hs (0,0,1,0) (by decide))
  have forced0 := force0 (sigma 0) (sigma 1) match0
  have match1 : phaseNeighbor (faces 2) (sigma 2) 8=
      phaseNeighbor (faces 3) (sigma 3) 9 :=
    of_decide_eq_true (List.all_eq_true.mp hs (2,8,3,9) (by decide))
  have forced1 := force1 (sigma 2) (sigma 3) match1
  funext a
  fin_cases a
  · exact forced0.1
  · exact forced0.2
  · exact forced1.1
  · exact forced1.2
end R_incidence1_7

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

#print axioms R_incidence2_5.unique
end OddContact.RowPhaseCertificatesFast
