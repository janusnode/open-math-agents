import LiftAction
import LiftFace
import G22Tiling
/-!
# A cycle in the nonmatching edges gives a partition

This applies in particular to a framed word consisting of twenty forward
steps. A return with reversed frame would violate cyclic reduction, hence
a projected collision with a matching reversal needs no extra case.
-/
namespace TwentyTwo.Framed
open SimpleGraph Function Ports
open Fin.NatCast
open TwentyTwo.Labels (Letter Word Tiling seq seq_succ)
variable {V F : Type} {G : SimpleGraph V} {M : V → V}
variable {t : Bool} {f : Letter → F → F} {R : F → F} {π : F → V}
variable {c : Ring V}

def Away (M : V → V) (c : Ring V) := ∀ i, c (i+1) ≠ M (c i)

lemma toCopy (A : Good G c) :
    ∃ C : (cycleGraph 22).Copy G, ∀ i, C i=c i := by
  refine ⟨{toHom := {toFun := c,map_rel' := ?_},injective' := A.inj},fun _ => rfl⟩
  intro i j h
  rw [cycleGraph_adj] at h
  rcases h with h|h
  · rw [show i=j+1 from (sub_eq_iff_eq_add').mp h]
    exact (A.step j).symm
  · rw [show j=i+1 from (sub_eq_iff_eq_add').mp h]
    exact A.step i

variable [Fintype V] [DecidableRel G.Adj]

lemma Away.stay (S : Action G M) (B : (cycleGraph 22).Copy G) (hb : Away M B)
    {x y : V} (hx : x ∈ Set.range B) (h : G.Adj x y) (hn : y ≠ M x) :
    y ∈ Set.range B := by
  obtain ⟨i,rfl⟩ := hx
  have g := goodCopy B
  have e : i+21+1=i := (by decide : ∀ j : Fin 22, j+21+1=j) i
  have back := (g.step (i+21)).symm
  rw [e] at back
  have n : B (i+21) ≠ M (B i) := by
    intro t
    apply hb (i+21)
    rw [e,t,S.inv]
  have ne : B (i+1) ≠ B (i+21) :=
    B.injective.ne ((by decide : ∀ j : Fin 22, j+1 ≠ j+21) i)
  rcases three S.hd (S.ma _) (g.step i) back h (hb i).symm n.symm ne with h|h|h
  · exact (hn h).elim
  · exact ⟨_,h.symm⟩
  · exact ⟨_,h.symm⟩

lemma Away.propagate (S : Action G M) (A B : (cycleGraph 22).Copy G)
    (ha : Away M A) (hb : Away M B) (x : V) (hx : x ∈ Set.range A)
    (hy : x ∈ Set.range B) : Set.range A ⊆ Set.range B := by
  obtain ⟨i,rfl⟩ := hx
  have all (n : ℕ) : A (i + (n : Fin 22)) ∈ Set.range B := by
    induction n with
    | zero => simpa using hy
    | succ n ih =>
      rw [Nat.cast_succ,← add_assoc]
      exact hb.stay S B ih ((goodCopy A).step _) (ha _)
  rintro _ ⟨j,rfl⟩
  simpa using all (j-i).val

theorem Away.tiling (S : Action G M) (A : Good G c) (a : Away M c) : Tiling G := by
  classical
  let I := { D : Set V // ∃ B : (cycleGraph 22).Copy G, Away M B ∧ Set.range B = D }
  have existsB (i : I) : ∃ B : (cycleGraph 22).Copy G, Away M B ∧ Set.range B = i.val :=
    i.property
  choose p ok range_p using existsB
  refine ⟨I,inferInstance,p,?_⟩
  intro y
  obtain ⟨r,hr⟩ := Frame.onto S (c 0)
  obtain ⟨s,hs⟩ := Frame.onto S y
  obtain ⟨g,gr⟩ := Frame.reach S r s
  have e : g (c 0)=y := by rw [← hr,← hs];exact congrArg Frame.root gr
  obtain ⟨C,t⟩ := toCopy (A.map g)
  have hc : Away M C := by
    intro i
    rw [t,t,comp_apply,comp_apply,S.equiv]
    exact g.injective.ne (a i)
  let i : I := ⟨Set.range C,C,hc,rfl⟩
  have hi : y ∈ Set.range (p i) := by
    rw [range_p i]
    exact ⟨0,(t 0).trans e⟩
  refine ⟨i,hi,?_⟩
  intro j hj
  apply Subtype.ext
  rw [← range_p j,← range_p i]
  exact Set.Subset.antisymm
    (Away.propagate S _ _ (ok j) (ok i) y hj hi)
    (Away.propagate S _ _ (ok i) (ok j) y hi hj)

omit [Fintype V] [DecidableRel G.Adj] in
lemma replicate_comm (f : Letter → F → F) (i : Letter) (x : F) (n : ℕ) :
    Labels.follow f (List.replicate n i) (f i x) =
      f i (Labels.follow f (List.replicate n i) x) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ,Labels.follow,Labels.follow];exact ih _

theorem Uniform.repeat_tiling (S : Action G M) (U : Uniform G t f R π) (x : F)
    (ma : ∀ p, π (f 0 p) = M (π p)) {e : Bool}
    (h : Closed f R (List.replicate 22 1,e)) : Tiling G := by
  let v : Word := List.replicate 22 1
  have red : cyclic (v,e)=true := by
    cases e
    · unfold v;decide
    have h' (p : F) : Labels.follow f v p = R p := h p
    have b := replicate_comm f 1 x 22
    change Labels.follow f v (f 1 x) = f 1 (Labels.follow f v x) at b
    rw [h',h'] at b
    have d : (2 : Letter) = 1 := U.inj (R x) (congrArg π ((U.commute 1 x).trans b))
    exact (by decide : (2 : Letter) ≠ 1) d |>.elim
  have A := U.makeFace S.hg rfl h red
  apply Away.tiling S (A.good x)
  intro i
  have r : trace f π v x (i+1).val = trace f π v x (i.val+1) := by
    rw [Fin.val_add,show (1 : Fin 22).val = 1 by rfl]
    by_cases sub : i.val+1 < 22
    · rw [Nat.mod_eq_of_lt sub]
    rw [show i.val+1=22 by omega,Nat.mod_self]
    exact (h.finish U x).symm
  change trace f π v x (i+1).val ≠ M (trace f π v x i.val)
  rw [r,trace,trace,seq_succ f x i.val (by simp [v]),← ma]
  exact (U.inj _).ne (by rw [List.getElem_replicate];decide)

end TwentyTwo.Framed
