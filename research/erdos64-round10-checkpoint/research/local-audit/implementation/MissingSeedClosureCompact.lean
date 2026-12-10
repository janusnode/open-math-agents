import ConcreteTransitionsCompact
import InitialPatchModelsStandalone

namespace MissingSeedClosure
open SimpleGraph OddContact OldOrFresh ThetaFiveMissing
open RowTargets

theorem incidence_suffix_closed {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (ctx : Context G) :
    ClosedList G (targets.drop 16) := by
  have h26 : ClosedList G (targets.drop 26) := terminal_suffix_closed ctx
  have c25 : NoTargetCopy G target25 :=
    close_from_next_suffix target25 (targets.drop 26) (next_target25 ctx) h26
  have h25 : ClosedList G (targets.drop 25) := by
    change ClosedList G (target25 :: targets.drop 26)
    exact closedList_cons c25 h26
  have c24 : NoTargetCopy G target24 :=
    close_from_next_suffix target24 (targets.drop 25) (next_target24 ctx) h25
  have h24 : ClosedList G (targets.drop 24) := by
    change ClosedList G (target24 :: targets.drop 25)
    exact closedList_cons c24 h25
  have c23 : NoTargetCopy G target23 :=
    close_from_next_suffix target23 (targets.drop 24) (next_target23 ctx) h24
  have h23 : ClosedList G (targets.drop 23) := by
    change ClosedList G (target23 :: targets.drop 24)
    exact closedList_cons c23 h24
  have c22 : NoTargetCopy G target22 :=
    close_from_next_suffix target22 (targets.drop 23) (next_target22 ctx) h23
  have h22 : ClosedList G (targets.drop 22) := by
    change ClosedList G (target22 :: targets.drop 23)
    exact closedList_cons c22 h23
  have c21 : NoTargetCopy G target21 :=
    close_from_next_suffix target21 (targets.drop 22) (next_target21 ctx) h22
  have h21 : ClosedList G (targets.drop 21) := by
    change ClosedList G (target21 :: targets.drop 22)
    exact closedList_cons c21 h22
  have c20 : NoTargetCopy G target20 :=
    close_from_next_suffix target20 (targets.drop 21) (next_target20 ctx) h21
  have h20 : ClosedList G (targets.drop 20) := by
    change ClosedList G (target20 :: targets.drop 21)
    exact closedList_cons c20 h21
  have c19 : NoTargetCopy G target19 :=
    close_from_next_suffix target19 (targets.drop 20) (next_target19 ctx) h20
  have h19 : ClosedList G (targets.drop 19) := by
    change ClosedList G (target19 :: targets.drop 20)
    exact closedList_cons c19 h20
  have c18 : NoTargetCopy G target18 :=
    close_from_next_suffix target18 (targets.drop 19) (next_target18 ctx) h19
  have h18 : ClosedList G (targets.drop 18) := by
    change ClosedList G (target18 :: targets.drop 19)
    exact closedList_cons c18 h19
  have c17 : NoTargetCopy G target17 :=
    close_from_next_suffix target17 (targets.drop 18) (next_target17 ctx) h18
  have h17 : ClosedList G (targets.drop 17) := by
    change ClosedList G (target17 :: targets.drop 18)
    exact closedList_cons c17 h18
  have c16 : NoTargetCopy G target16 :=
    close_from_next_suffix target16 (targets.drop 17) (next_target16 ctx) h17
  have h16 : ClosedList G (targets.drop 16) := by
    change ClosedList G (target16 :: targets.drop 17)
    exact closedList_cons c16 h17
  exact h16

theorem stage2_closed_of_suffix16 {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (ctx : Context G)
    (h16 : ClosedList G (targets.drop 16)) : ClosedList G (targets.drop 3) := by
  have c15 : NoTargetCopy G target15 :=
    close_from_next_suffix target15 (targets.drop 16) (next_target15 ctx) h16
  have h15 : ClosedList G (targets.drop 15) := by
    change ClosedList G (target15 :: targets.drop 16)
    exact closedList_cons c15 h16
  have c14 : NoTargetCopy G target14 :=
    close_from_next_suffix target14 (targets.drop 15) (next_target14 ctx) h15
  have h14 : ClosedList G (targets.drop 14) := by
    change ClosedList G (target14 :: targets.drop 15)
    exact closedList_cons c14 h15
  have c13 : NoTargetCopy G target13 :=
    close_from_next_suffix target13 (targets.drop 14) (next_target13 ctx) h14
  have h13 : ClosedList G (targets.drop 13) := by
    change ClosedList G (target13 :: targets.drop 14)
    exact closedList_cons c13 h14
  have c12 : NoTargetCopy G target12 :=
    close_from_next_suffix target12 (targets.drop 13) (next_target12 ctx) h13
  have h12 : ClosedList G (targets.drop 12) := by
    change ClosedList G (target12 :: targets.drop 13)
    exact closedList_cons c12 h13
  have c11 : NoTargetCopy G target11 :=
    close_from_next_suffix target11 (targets.drop 12) (next_target11 ctx) h12
  have h11 : ClosedList G (targets.drop 11) := by
    change ClosedList G (target11 :: targets.drop 12)
    exact closedList_cons c11 h12
  have c10 : NoTargetCopy G target10 :=
    close_from_next_suffix target10 (targets.drop 11) (next_target10 ctx) h11
  have h10 : ClosedList G (targets.drop 10) := by
    change ClosedList G (target10 :: targets.drop 11)
    exact closedList_cons c10 h11
  have c9 : NoTargetCopy G target9 :=
    close_from_next_suffix target9 (targets.drop 10) (next_target9 ctx) h10
  have h9 : ClosedList G (targets.drop 9) := by
    change ClosedList G (target9 :: targets.drop 10)
    exact closedList_cons c9 h10
  have c8 : NoTargetCopy G target8 :=
    close_from_next_suffix target8 (targets.drop 9) (next_target8 ctx) h9
  have h8 : ClosedList G (targets.drop 8) := by
    change ClosedList G (target8 :: targets.drop 9)
    exact closedList_cons c8 h9
  have c7 : NoTargetCopy G target7 :=
    close_from_next_suffix target7 (targets.drop 8) (next_target7 ctx) h8
  have h7 : ClosedList G (targets.drop 7) := by
    change ClosedList G (target7 :: targets.drop 8)
    exact closedList_cons c7 h8
  have c6 : NoTargetCopy G target6 :=
    close_from_next_suffix target6 (targets.drop 7) (next_target6 ctx) h7
  have h6 : ClosedList G (targets.drop 6) := by
    change ClosedList G (target6 :: targets.drop 7)
    exact closedList_cons c6 h7
  have c5 : NoTargetCopy G target5 :=
    close_from_next_suffix target5 (targets.drop 6) (next_target5 ctx) h6
  have h5 : ClosedList G (targets.drop 5) := by
    change ClosedList G (target5 :: targets.drop 6)
    exact closedList_cons c5 h6
  have c4 : NoTargetCopy G target4 :=
    close_from_next_suffix target4 (targets.drop 5) (next_target4 ctx) h5
  have h4 : ClosedList G (targets.drop 4) := by
    change ClosedList G (target4 :: targets.drop 5)
    exact closedList_cons c4 h5
  have c3 : NoTargetCopy G target3 :=
    close_from_next_suffix target3 (targets.drop 4) (next_target3 ctx) h4
  have h3 : ClosedList G (targets.drop 3) := by
    change ClosedList G (target3 :: targets.drop 4)
    exact closedList_cons c3 h4
  exact h3

theorem seed_targets_closed_of_suffix3 {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (ctx : Context G)
    (h3 : ClosedList G (targets.drop 3)) : ClosedList G targets := by
  have c2 : NoTargetCopy G target2 :=
    close_from_next_suffix target2 (targets.drop 3) (next_target2 ctx) h3
  have h2 : ClosedList G (targets.drop 2) := by
    change ClosedList G (target2 :: targets.drop 3)
    exact closedList_cons c2 h3
  have c1 : NoTargetCopy G target1 :=
    close_from_next_suffix target1 (targets.drop 2) (next_target1 ctx) h2
  have h1 : ClosedList G (targets.drop 1) := by
    change ClosedList G (target1 :: targets.drop 2)
    exact closedList_cons c1 h2
  have c0 : NoTargetCopy G target0 :=
    close_from_next_suffix target0 (targets.drop 1) (next_target0 ctx) h1
  have h0 : ClosedList G (targets.drop 0) := by
    change ClosedList G (target0 :: targets.drop 1)
    exact closedList_cons c0 h1
  exact h0

theorem all_targets_closed {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (ctx : Context G) : ClosedList G targets :=
  seed_targets_closed_of_suffix3 ctx (stage2_closed_of_suffix16 ctx (incidence_suffix_closed ctx))

theorem initial_seeds_no_copies {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (ctx : Context G) :
    ¬Nonempty (InitialPatches.Prefix12.graph.Copy G) ∧
    ¬Nonempty (InitialPatches.Prefix14.graph.Copy G) ∧
    ¬Nonempty (InitialPatches.Prefix32.graph.Copy G) := by
  have hall := all_targets_closed ctx
  have h0 : NoTargetCopy G target0 := hall target0 (by simp [targets])
  have h1 : NoTargetCopy G target1 := hall target1 (by simp [targets])
  have h2 : NoTargetCopy G target2 := hall target2 (by simp [targets])
  exact ⟨h0,h1,h2⟩

#print axioms incidence_suffix_closed
#print axioms stage2_closed_of_suffix16
#print axioms seed_targets_closed_of_suffix3
#print axioms all_targets_closed
#print axioms initial_seeds_no_copies
end MissingSeedClosure
