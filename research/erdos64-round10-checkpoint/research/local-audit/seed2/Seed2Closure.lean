import SeedContext
import Seed2RowInstance02
import Seed2RowInstance11
import Seed2RowInstance12
import Seed2RowInstance13
import Seed2RowInstance14
import Seed2RowInstance15
import Seed2RowInstance22
import Seed2RowInstance23
import Seed2RowInstance24
import Seed2RowInstance25

namespace StageH4
open SimpleGraph OddContact OldOrFresh MissingSeedClosure

theorem no_copy_25 {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (ctx : Context G) : NoTargetCopy G target25 :=
  close_from_next_suffix target25 successors25
    (fun f => Instance25.next_copy ctx.avoid ctx.matching ctx.degree ctx.transitive f)
    closedList_nil

theorem no_copy_24 {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (ctx : Context G) : NoTargetCopy G target24 :=
  close_from_next_suffix target24 successors24
    (fun f => Instance24.next_copy ctx.avoid ctx.matching ctx.degree ctx.transitive f)
    closedList_nil

theorem no_copy_23 {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (ctx : Context G) : NoTargetCopy G target23 :=
  close_from_next_suffix target23 successors23
    (fun f => Instance23.next_copy ctx.avoid ctx.matching ctx.degree ctx.transitive f)
    closedList_nil

theorem no_copy_22 {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (ctx : Context G) : NoTargetCopy G target22 :=
  close_from_next_suffix target22 successors22
    (fun f => Instance22.next_copy ctx.avoid ctx.matching ctx.degree ctx.transitive f)
    closedList_nil

theorem no_copy_15 {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (ctx : Context G) : NoTargetCopy G target15 :=
  close_from_next_suffix target15 successors15
    (fun f => Instance15.next_copy ctx.avoid ctx.matching ctx.degree ctx.transitive f)
    (closedList_cons (no_copy_25 ctx) closedList_nil)

theorem no_copy_14 {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (ctx : Context G) : NoTargetCopy G target14 :=
  close_from_next_suffix target14 successors14
    (fun f => Instance14.next_copy ctx.avoid ctx.matching ctx.degree ctx.transitive f)
    (closedList_cons (no_copy_24 ctx) closedList_nil)

theorem no_copy_13 {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (ctx : Context G) : NoTargetCopy G target13 :=
  close_from_next_suffix target13 successors13
    (fun f => Instance13.next_copy ctx.avoid ctx.matching ctx.degree ctx.transitive f)
    closedList_nil

theorem no_copy_12 {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (ctx : Context G) : NoTargetCopy G target12 :=
  close_from_next_suffix target12 successors12
    (fun f => Instance12.next_copy ctx.avoid ctx.matching ctx.degree ctx.transitive f)
    closedList_nil

theorem no_copy_11 {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (ctx : Context G) : NoTargetCopy G target11 :=
  close_from_next_suffix target11 successors11
    (fun f => Instance11.next_copy ctx.avoid ctx.matching ctx.degree ctx.transitive f)
    (closedList_cons (no_copy_22 ctx) (closedList_cons (no_copy_23 ctx) closedList_nil))

theorem no_copy_2 {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (ctx : Context G) : NoTargetCopy G target2 :=
  close_from_next_suffix target2 successors02
    (fun f => Instance02.next_copy ctx.avoid ctx.matching ctx.degree ctx.transitive f)
    (closedList_cons (no_copy_11 ctx) (closedList_cons (no_copy_12 ctx) (closedList_cons (no_copy_13 ctx) (closedList_cons (no_copy_14 ctx) (closedList_cons (no_copy_15 ctx) closedList_nil)))))

#print axioms no_copy_2
end StageH4
