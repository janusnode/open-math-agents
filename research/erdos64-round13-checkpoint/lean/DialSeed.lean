import DialSwarm
/-!
# Reading a 22-cycle from homogeneous frames

At any frame the two signs reach exactly the two neighbours other than
the incoming one. Thus every simple cycle based at that vertex gives a
word. The closing turn can be adjusted by homogeneity.
-/
open SimpleGraph Function
namespace TwentyTwo.Dial.Frame
variable {V F : Type} {G : SimpleGraph V} {d : Mode} {π : F → V}
  {R T : Op F} {H : Phase → Op F} {c : Ring V}
variable [Fintype V] [DecidableRel G.Adj]
variable (S : Frame G d π R T H)
include S

lemma choose (hd : ∀ t, G.degree t=3) (x : F) (v : V)
    (ha : G.Adj (π x) v) (hn : π (x ⬝ᵣ T)≠v) :
    ∃ a, π (x ⬝ᵣ turn R a ⬝ᵣ T)=v := by
  have step (a : Bool) : G.Adj (π x) (π (x ⬝ᵣ turn R a ⬝ᵣ T)) := by
    simpa only [S.fixed_turn] using S.adj (x ⬝ᵣ turn R a)
  have h := S.diff (x ⬝ᵣ turn R false) false
  have q := S.turns false
  rw [turn_inv,Bool.not_not] at q
  rw [← act_mul x _ (turn R false),q] at h
  rcases three hd (S.adj x) (step false) (step true) ha (S.diff x _) (S.diff x _) h with e|e|e
  · exact (hn e.symm).elim
  · exact ⟨false,e.symm⟩
  · exact ⟨true,e.symm⟩

lemma read (hd : ∀ t, G.degree t=3) (x : F) (f : ℕ → V) (n : ℕ)
    (p : Path G f n) (e : π x=f 0) (ne : π (x ⬝ᵣ T)≠f 1) :
    ∃ u : Text, u.length=n ∧ ∀ j, j ≤ n → trace π R T x u j=f j := by
  induction n generalizing x f with
  | zero =>
    refine ⟨[],rfl,fun j hj => ?_⟩
    rw [show j=0 by omega,trace_zero,e]
  | succ n ih =>
    obtain ⟨a,ea⟩ := S.choose hd x (f 1) (e.symm ▸ p.step 0 (by omega)) ne
    by_cases h : n=0
    · subst n
      refine ⟨[a],rfl,fun j hj => ?_⟩
      rcases (show j=0 ∨ j=1 by omega) with rfl|rfl
      · rw [trace_zero,e]
      · exact ea
    have q : Path G (fun i => f (i+1)) n := by
      constructor
      · intro i hi
        exact p.step _ (by omega)
      · intro i hi
        exact p.nb (i+1) (by omega)
    have hne : π (x ⬝ᵣ turn R a ⬝ᵣ T ⬝ᵣ T)≠f 2 := by
      rw [S.back_step,S.fixed_turn,e]
      exact p.nb 0 (by omega)
    obtain ⟨u,hu,ok⟩ := ih _ _ q ea hne
    refine ⟨a::u,by simp [hu],fun j hj => ?_⟩
    cases j with
    | zero => rw [trace_zero,e]
    | succ j =>
      simp only [trace,List.take_succ_cons,draw,act_mul]
      exact ok j (by omega)

theorem seed (hd : ∀ t, G.degree t=3) (onto : Surjective π) (hc : Good G c) :
    ∃ u : Word, u.w.length=22 ∧ ok d u.h ∧ Closed R T H u := by
  obtain ⟨y,ey⟩ := onto (c 0)
  have ex : ∃ x, π x=c 0 ∧ π (x ⬝ᵣ T)≠c 1 := by
    by_cases h : π (y ⬝ᵣ T)=c 1
    · exact ⟨y ⬝ᵣ R,(S.fixed _).trans ey,(S.diff y false).symm.trans_eq h⟩
    · exact ⟨y,ey,h⟩
  obtain ⟨x,hx,hn⟩ := ex
  obtain ⟨u,s,ht⟩ := S.read hd x _ 22 (hc.path 22) hx hn
  have he : trace π R T x u u.length=π x := by
    rw [s,ht _ le_rfl,hx]
    rfl
  have hne : trace π R T x u 1≠trace π R T x u 21 := by
    rw [ht _ (by decide),ht _ (by decide)]
    exact hc.inj.ne (by decide)
  obtain ⟨a,h,hv,hc'⟩ := S.close_at x u 21 s.symm he hne
  exact ⟨_,by simp [s],hv,hc'⟩

end TwentyTwo.Dial.Frame
#print axioms TwentyTwo.Dial.Frame.seed
