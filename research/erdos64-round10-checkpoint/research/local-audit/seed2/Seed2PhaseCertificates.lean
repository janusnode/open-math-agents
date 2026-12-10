import OddPhaseLabels
/-! Literal finite matching-phase constraints from the row catalogue.
Each shared label and unique compatible assignment is kernel checked below.
The JSON and Python are data generation only; actual-graph use additionally
requires an explicit injective-label binding to the recorded cycle copies. -/
namespace OddContact.RowPhaseCertificatesFast
open Fin.NatCast
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

namespace R_stage2_3_2
-- Source: facesl-stage2-3-2.json; SHA256 d1882cd978feb9e74d78de3575372f1f86fe505989296acd58695886d7b5e78a
def faces : Fin 3 → Fin 12 → ℕ := ![![0,4,5,6,7,8,9,1,12,2,11,10],![0,10,11,2,12,1,14,15,16,17,3,13],![0,10,11,2,18,19,20,21,22,23,3,13]]
def constraints : List (PhaseConstraint 3) := [(0,0,1,0),(0,0,2,0)]
def stored : Fin 3 → Fin 2 := ![1,0,0]
theorem shared : ∀ c∈constraints, SharedPhaseConstraint faces c := by
  intro c hc
  simp only [constraints,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl <;> unfold SharedPhaseConstraint <;> decide
private theorem force0 : ∀ x y : Fin 2,
    phaseNeighbor (faces 0) x 0=phaseNeighbor (faces 1) y 0 → x=1 ∧ y=0 := by
  decide
private theorem force1 : ∀ x y : Fin 2,
    phaseNeighbor (faces 0) x 0=phaseNeighbor (faces 2) y 0 → x=1 ∧ y=0 := by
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
end R_stage2_3_2

namespace R_incidence1_8
-- Source: facesl-incidence1-8.json; SHA256 32f5e9cb66bbac240bd32e63f127d04b49788c1e843f9d95c16e8e4dc376570a
def faces : Fin 4 → Fin 12 → ℕ := ![![0,10,11,2,12,1,14,15,16,17,3,13],![0,10,11,2,18,19,20,21,22,23,3,13],![0,4,5,6,7,8,9,1,12,2,11,10],![1,9,8,29,28,27,26,25,24,11,2,12]]
def constraints : List (PhaseConstraint 4) := [(0,3,1,3),(2,5,3,2)]
def stored : Fin 4 → Fin 2 := ![0,0,1,1]
theorem shared : ∀ c∈constraints, SharedPhaseConstraint faces c := by
  intro c hc
  simp only [constraints,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl <;> unfold SharedPhaseConstraint <;> decide
private theorem force0 : ∀ x y : Fin 2,
    phaseNeighbor (faces 0) x 3=phaseNeighbor (faces 1) y 3 → x=0 ∧ y=0 := by
  decide
private theorem force1 : ∀ x y : Fin 2,
    phaseNeighbor (faces 2) x 5=phaseNeighbor (faces 3) y 2 → x=1 ∧ y=1 := by
  decide
theorem unique : ∀ sigma : Fin 4 → Fin 2,
    phaseConstraintsBool faces constraints sigma=true → sigma=stored := by
  intro sigma hs
  have match0 : phaseNeighbor (faces 0) (sigma 0) 3=
      phaseNeighbor (faces 1) (sigma 1) 3 :=
    of_decide_eq_true (List.all_eq_true.mp hs (0,3,1,3) (by decide))
  have forced0 := force0 (sigma 0) (sigma 1) match0
  have match1 : phaseNeighbor (faces 2) (sigma 2) 5=
      phaseNeighbor (faces 3) (sigma 3) 2 :=
    of_decide_eq_true (List.all_eq_true.mp hs (2,5,3,2) (by decide))
  have forced1 := force1 (sigma 2) (sigma 3) match1
  funext a
  fin_cases a
  · exact forced0.1
  · exact forced0.2
  · exact forced1.1
  · exact forced1.2
end R_incidence1_8

namespace R_incidence1_9
-- Source: facesl-incidence1-9.json; SHA256 3c5415b4f02043e49ab1ab57b844caeb012fc9bf67e0ef2a641c7ae8054743b6
def faces : Fin 4 → Fin 12 → ℕ := ![![0,10,11,2,12,1,14,15,16,17,3,13],![0,10,11,2,18,19,20,21,22,23,3,13],![0,4,5,6,7,8,9,1,12,2,11,10],![1,9,8,7,6,29,28,27,26,25,24,12]]
def constraints : List (PhaseConstraint 4) := [(0,3,1,3),(2,3,3,4)]
def stored : Fin 4 → Fin 2 := ![0,0,1,1]
theorem shared : ∀ c∈constraints, SharedPhaseConstraint faces c := by
  intro c hc
  simp only [constraints,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl <;> unfold SharedPhaseConstraint <;> decide
private theorem force0 : ∀ x y : Fin 2,
    phaseNeighbor (faces 0) x 3=phaseNeighbor (faces 1) y 3 → x=0 ∧ y=0 := by
  decide
private theorem force1 : ∀ x y : Fin 2,
    phaseNeighbor (faces 2) x 3=phaseNeighbor (faces 3) y 4 → x=1 ∧ y=1 := by
  decide
theorem unique : ∀ sigma : Fin 4 → Fin 2,
    phaseConstraintsBool faces constraints sigma=true → sigma=stored := by
  intro sigma hs
  have match0 : phaseNeighbor (faces 0) (sigma 0) 3=
      phaseNeighbor (faces 1) (sigma 1) 3 :=
    of_decide_eq_true (List.all_eq_true.mp hs (0,3,1,3) (by decide))
  have forced0 := force0 (sigma 0) (sigma 1) match0
  have match1 : phaseNeighbor (faces 2) (sigma 2) 3=
      phaseNeighbor (faces 3) (sigma 3) 4 :=
    of_decide_eq_true (List.all_eq_true.mp hs (2,3,3,4) (by decide))
  have forced1 := force1 (sigma 2) (sigma 3) match1
  funext a
  fin_cases a
  · exact forced0.1
  · exact forced0.2
  · exact forced1.1
  · exact forced1.2
end R_incidence1_9

namespace R_incidence1_10
-- Source: facesl-incidence1-10.json; SHA256 5a6ac5624e1d9242b0e0d16fc6c88d42e9f380073ca661b9c074f8a23efaefb6
def faces : Fin 4 → Fin 12 → ℕ := ![![0,10,11,2,12,1,14,15,16,17,3,13],![0,10,11,2,18,19,20,21,22,23,3,13],![0,4,5,6,7,8,9,1,12,2,11,10],![1,9,8,31,30,29,28,27,26,25,24,12]]
def constraints : List (PhaseConstraint 4) := [(0,3,1,3),(2,5,3,2)]
def stored : Fin 4 → Fin 2 := ![0,0,1,1]
theorem shared : ∀ c∈constraints, SharedPhaseConstraint faces c := by
  intro c hc
  simp only [constraints,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl <;> unfold SharedPhaseConstraint <;> decide
private theorem force0 : ∀ x y : Fin 2,
    phaseNeighbor (faces 0) x 3=phaseNeighbor (faces 1) y 3 → x=0 ∧ y=0 := by
  decide
private theorem force1 : ∀ x y : Fin 2,
    phaseNeighbor (faces 2) x 5=phaseNeighbor (faces 3) y 2 → x=1 ∧ y=1 := by
  decide
theorem unique : ∀ sigma : Fin 4 → Fin 2,
    phaseConstraintsBool faces constraints sigma=true → sigma=stored := by
  intro sigma hs
  have match0 : phaseNeighbor (faces 0) (sigma 0) 3=
      phaseNeighbor (faces 1) (sigma 1) 3 :=
    of_decide_eq_true (List.all_eq_true.mp hs (0,3,1,3) (by decide))
  have forced0 := force0 (sigma 0) (sigma 1) match0
  have match1 : phaseNeighbor (faces 2) (sigma 2) 5=
      phaseNeighbor (faces 3) (sigma 3) 2 :=
    of_decide_eq_true (List.all_eq_true.mp hs (2,5,3,2) (by decide))
  have forced1 := force1 (sigma 2) (sigma 3) match1
  funext a
  fin_cases a
  · exact forced0.1
  · exact forced0.2
  · exact forced1.1
  · exact forced1.2
end R_incidence1_10

namespace R_incidence1_11
-- Source: facesl-incidence1-11.json; SHA256 9d580a617ee8b25cb5c9af5767326265c80dd4a0d3fb0e22265159e90363f98f
def faces : Fin 4 → Fin 12 → ℕ := ![![0,10,11,2,12,1,14,15,16,17,3,13],![0,10,11,2,18,19,20,21,22,23,3,13],![0,4,5,6,7,8,9,1,12,2,11,10],![1,12,2,11,29,28,27,26,25,24,15,14]]
def constraints : List (PhaseConstraint 4) := [(0,3,1,3),(2,7,3,0)]
def stored : Fin 4 → Fin 2 := ![0,0,1,0]
theorem shared : ∀ c∈constraints, SharedPhaseConstraint faces c := by
  intro c hc
  simp only [constraints,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl <;> unfold SharedPhaseConstraint <;> decide
private theorem force0 : ∀ x y : Fin 2,
    phaseNeighbor (faces 0) x 3=phaseNeighbor (faces 1) y 3 → x=0 ∧ y=0 := by
  decide
private theorem force1 : ∀ x y : Fin 2,
    phaseNeighbor (faces 2) x 7=phaseNeighbor (faces 3) y 0 → x=1 ∧ y=0 := by
  decide
theorem unique : ∀ sigma : Fin 4 → Fin 2,
    phaseConstraintsBool faces constraints sigma=true → sigma=stored := by
  intro sigma hs
  have match0 : phaseNeighbor (faces 0) (sigma 0) 3=
      phaseNeighbor (faces 1) (sigma 1) 3 :=
    of_decide_eq_true (List.all_eq_true.mp hs (0,3,1,3) (by decide))
  have forced0 := force0 (sigma 0) (sigma 1) match0
  have match1 : phaseNeighbor (faces 2) (sigma 2) 7=
      phaseNeighbor (faces 3) (sigma 3) 0 :=
    of_decide_eq_true (List.all_eq_true.mp hs (2,7,3,0) (by decide))
  have forced1 := force1 (sigma 2) (sigma 3) match1
  funext a
  fin_cases a
  · exact forced0.1
  · exact forced0.2
  · exact forced1.1
  · exact forced1.2
end R_incidence1_11

namespace R_incidence1_12
-- Source: facesl-incidence1-12.json; SHA256 81272e791356ba29be788a7f48cf9496f01826e0ac15711a1df6acac250006cd
def faces : Fin 4 → Fin 12 → ℕ := ![![0,10,11,2,12,1,14,15,16,17,3,13],![0,10,11,2,18,19,20,21,22,23,3,13],![0,4,5,6,7,8,9,1,12,2,11,10],![1,12,31,30,29,28,27,26,25,24,15,14]]
def constraints : List (PhaseConstraint 4) := [(0,3,1,3),(2,7,3,0)]
def stored : Fin 4 → Fin 2 := ![0,0,1,0]
theorem shared : ∀ c∈constraints, SharedPhaseConstraint faces c := by
  intro c hc
  simp only [constraints,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl <;> unfold SharedPhaseConstraint <;> decide
private theorem force0 : ∀ x y : Fin 2,
    phaseNeighbor (faces 0) x 3=phaseNeighbor (faces 1) y 3 → x=0 ∧ y=0 := by
  decide
private theorem force1 : ∀ x y : Fin 2,
    phaseNeighbor (faces 2) x 7=phaseNeighbor (faces 3) y 0 → x=1 ∧ y=0 := by
  decide
theorem unique : ∀ sigma : Fin 4 → Fin 2,
    phaseConstraintsBool faces constraints sigma=true → sigma=stored := by
  intro sigma hs
  have match0 : phaseNeighbor (faces 0) (sigma 0) 3=
      phaseNeighbor (faces 1) (sigma 1) 3 :=
    of_decide_eq_true (List.all_eq_true.mp hs (0,3,1,3) (by decide))
  have forced0 := force0 (sigma 0) (sigma 1) match0
  have match1 : phaseNeighbor (faces 2) (sigma 2) 7=
      phaseNeighbor (faces 3) (sigma 3) 0 :=
    of_decide_eq_true (List.all_eq_true.mp hs (2,7,3,0) (by decide))
  have forced1 := force1 (sigma 2) (sigma 3) match1
  funext a
  fin_cases a
  · exact forced0.1
  · exact forced0.2
  · exact forced1.1
  · exact forced1.2
end R_incidence1_12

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
