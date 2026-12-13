import LiftFrame
/-!
# The lifted alphabet

Letter 0 crosses the matching. Letter 1 continues along the chosen
direction of the complementary 2-factor, and 2 goes backwards.
-/
namespace TwentyTwo.Framed.Frame
open SimpleGraph Function Ports
open TwentyTwo.Labels (Word Letter follow)
variable {V : Type} {G : SimpleGraph V} {M : V → V}
variable [Fintype V] [DecidableRel G.Adj]
variable {S : Action G M} {A : Frame G M → Frame G M}

noncomputable def labels (S : Action G M) (A : Frame G M → Frame G M)
    (i : Letter) (p : Frame G M) : Frame G M :=
  if i=0 then A p else if i=1 then Frame.rev S (exchange S p) else exchange S (Frame.rev S p)

lemma Transfer.via_letter (T : Transfer S A) (i : Letter) (g : G ≃g G) (p : Frame G M) :
    via S g (labels S A i p) = labels S A i (via S g p) := by
  fin_cases i
  · exact T.2 _ _
  · exact (via_rev S g (exchange S p)).trans (congrArg (Frame.rev S) (via_exchange S g p))
  exact (via_exchange S g (Frame.rev S p)).trans (congrArg (exchange S) (via_rev S g p))

lemma Transfer.via_word (T : Transfer S A) (w : Word) (g : G ≃g G) (p : Frame G M) :
    via S g (follow (labels S A) w p) = follow (labels S A) w (via S g p) := by
  induction w generalizing p with
  | nil => rfl
  | cons i w ih => rw [follow,follow,ih,T.via_letter]

lemma Transfer.transport (T : Transfer S A) (w : Word) (p : Frame G M)
    (h : (follow (labels S A) w p).root = p.root) :
    ∃ e, Closed (labels S A) (Frame.rev S) (w,e) := by
  obtain ⟨e,q⟩ : ∃ e, follow (labels S A) w p = swap (Frame.rev S) e p := by
    by_cases j : follow (labels S A) w p=p
    · exact ⟨false,j⟩
    exact ⟨true,fiber S h j⟩
  refine ⟨e,?_⟩
  intro r
  obtain ⟨g,rfl⟩ := reach S p r
  dsimp only
  rw [← T.via_word,q]
  cases e
  · rfl
  exact via_rev S g p

lemma Transfer.distinct (T : Transfer S A) (p : Frame G M) :
    Injective (fun i => (labels S A i p).root) := by
  have a : (labels S A 0 p).root = M p.root := T.1 p
  have b : (labels S A 1 p).root = p.tip := rev_root S (exchange S p)
  have c : (labels S A 2 p).root = (Frame.rev S p).tip := rfl
  have d := (Frame.rev S p).other
  rw [rev_root] at d
  intro i j h
  fin_cases i <;> fin_cases j <;> first
    | rfl
    | exact (p.other ((b.symm.trans h).trans a)).elim
    | exact (p.other ((b.symm.trans h.symm).trans a)).elim
    | exact (d ((c.symm.trans h).trans a)).elim
    | exact (d ((c.symm.trans h.symm).trans a)).elim
    | exact (rev_tip S p ((c.symm.trans h).trans b)).elim
    | exact (rev_tip S p ((c.symm.trans h.symm).trans b)).elim

lemma Transfer.adj (T : Transfer S A) (p : Frame G M) (i : Letter) :
    G.Adj p.root (labels S A i p).root := by
  fin_cases i
  · change G.Adj p.root (A p).root
    rw [T.1]
    exact S.ma _
  · change G.Adj p.root (Frame.rev S (exchange S p)).root
    rw [rev_root]
    exact p.edge
  have h := (Frame.rev S p).edge
  rw [rev_root] at h
  exact h

lemma Transfer.uniform (T : Transfer S A) (C : Coupled G M) (p : Frame G M) :
    ∃ t, Uniform G t (labels S A) (Frame.rev S) root := by
  obtain ⟨t,twice⟩ := T.square p
  refine ⟨t,rev_rev S,rev_ne S,rev_root S,T.distinct,T.adj,?_,?_,T.transport⟩
  · intro i q
    fin_cases i
    · change A (A q) = swap (Frame.rev S) (tag t 0) q
      simpa only [tag,decide_true,Bool.and_true] using twice q
    · cases t <;> change exchange S (Frame.rev S (Frame.rev S (exchange S q))) = q
      all_goals rw [rev_rev,exchange_twice]
    cases t <;> change Frame.rev S (exchange S (exchange S (Frame.rev S q))) = q
    all_goals rw [exchange_twice,rev_rev]
  intro i q
  fin_cases i
  · exact T.rev C q
  · change exchange S (Frame.rev S (Frame.rev S q)) = Frame.rev S (Frame.rev S (exchange S q))
    rw [rev_rev,rev_rev]
  rfl

lemma make (S : Action G M) (C : Coupled G M) (x : V) :
    ∃ (t : Bool) (f : Letter → Frame G M → Frame G M), Uniform G t f (Frame.rev S) root ∧
      ∀ p, (f 0 p).root = M p.root := by
  obtain ⟨A,T⟩ := transfer S C x
  obtain ⟨p,_⟩ := onto S x
  obtain ⟨t,U⟩ := T.uniform C p
  exact ⟨t,labels S A,U,T.1⟩

end TwentyTwo.Framed.Frame
