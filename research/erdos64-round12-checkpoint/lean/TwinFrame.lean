import TwinFree
/-!
# One matching edge and its two incident nonmatching edges

Independence lets us place any oriented alternating face on any such
frame. If all completions agree at the first free exit then advancing
one matching slot at a time proves that completions are unique.
-/
open SimpleGraph Function
open Fin.NatCast
namespace Twenty.Twin
open Halo
variable {V : Type} {G : SimpleGraph V} {M : V → V}
variable {a b c d : Ring V} {i : Slot}

structure Frame (a b : Ring V) : Prop where
  zero : a 0=b 0
  one : a 1=b 1
  left : a 19=b 19
  right : a 2=b 2

def Rigid (G : SimpleGraph V) (M : V → V) :=
  ∀ a b, Face G M a → Face G M b → Frame a b → a=b

lemma Frame.sym (h : Frame a b) : Frame b a :=
  ⟨h.zero.symm,h.one.symm,h.left.symm,h.right.symm⟩

lemma Frame.trans (h : Frame a b) (k : Frame b c) : Frame a c :=
  ⟨h.zero.trans k.zero,h.one.trans k.one,h.left.trans k.left,h.right.trans k.right⟩

lemma Frame.map (h : Frame a b) (g : G ≃g G) : Frame (g ∘ a) (g ∘ b) :=
  ⟨congrArg g h.zero,congrArg g h.one,congrArg g h.left,congrArg g h.right⟩

lemma Frame.rev (h : Frame a b) : Frame (Twenty.rev a) (Twenty.rev b) :=
  ⟨h.one,h.zero,h.right,h.left⟩

lemma Frame.transfer (h : Frame b c) (P : Petal G M a i b) (f : Face G M c)
    (g : Face G M a) (hg : Girth G) : Petal G M a i c := by
  refine ⟨f,strict g.good f.good hg ?_ ?_ ?_⟩
  · intro z hz
    change z.val<2 at hz
    rcases (by decide : ∀ z : Pos, z.val<2 → z=0 ∨ z=1) z hz with rfl|rfl
    · exact (P.edge.eq 0 (show (0:Pos).val<2 by decide)).trans h.zero
    · exact (P.edge.eq 1 (show (1:Pos).val<2 by decide)).trans h.one
  · exact fun u => P.edge.privateLeft 19 (u.trans h.left.symm)
  · exact fun u => P.edge.privateRight 2 (u.trans h.right.symm)

variable [Fintype V] [DecidableRel G.Adj] (S : Rules G M)
include S

lemma Face.place (f : Face G M a) (x u v : V) (hu : G.Adj x u)
    (nu : u≠M x) (hv : G.Adj (M x) v) (nv : v≠x) :
    ∃ g : G ≃g G, g (a 0)=x ∧ g (a 1)=M x ∧ g (a 19)=u ∧ g (a 2)=v := by
  obtain ⟨g,h0,h9,h2⟩ := S.act (a 0) (a 19) (a 2) x u v (f.good.step 19).symm f.before
    (by rw [← f.entry];exact f.good.step 1) f.after hu nu hv nv
  exact ⟨g,h0,by rw [f.entry,← S.equiv,h0],h9,h2⟩

lemma Face.align (f : Face G M a) (g : Face G M b) :
    ∃ u : G ≃g G, Frame (u ∘ a) b := by
  obtain ⟨u,h0,h1,h9,h2⟩ := f.place S (b 0) (b 19) (b 2) (g.good.step 19).symm g.before
    (by rw [← g.entry];exact g.good.step 1) g.after
  exact ⟨u,h0,h1.trans g.entry.symm,h9,h2⟩

lemma Rigid.moves (h : Rigid G M) (f : Face G M a) (g : Face G M b) :
    ∃ u : G ≃g G, u ∘ a=b := by
  obtain ⟨u,e⟩ := f.align S g
  exact ⟨u,h _ _ (f.map S u) g e⟩

lemma exterior (f : Face G M a) (i : Slot) : ∃ b, Petal G M a i b := by
  let c := atIndex a (pos i)
  have g : Face G M c := f.shift S i
  obtain ⟨u,hu,h1,h9⟩ := fourth S.hd (g.good.step 0) (g.good.step 19).symm
    (g.good.inj.ne (by decide))
  obtain ⟨v,hv,h0,h2⟩ := fourth S.hd (g.good.step 0).symm (g.good.step 1)
    (g.good.inj.ne (by decide))
  obtain ⟨t,e0,e1,e9,e2⟩ := f.place S (c 0) u v hu (by rw [← g.entry];exact h1.symm)
    (by rw [← g.entry];exact hv) h0.symm
  refine ⟨t ∘ a,f.map S t,strict f.good (f.map S t).good S.hg ?_ ?_ ?_⟩
  · intro z hz
    change z.val<2 at hz
    rcases (by decide : ∀ z : Pos, z.val<2 → z=0 ∨ z=1) z hz with rfl|rfl
    · exact e0.symm
    · exact g.entry.trans e1.symm
  · exact fun e => h9 (e.trans e9)
  · exact fun e => h2 (e.trans e2)

lemma Frame.more (f : Face G M a) (g : Face G M b) (h : Frame a b) :
    a 3=b 3 ∧ a 18=b 18 := by
  have p : a 3=M (a 2) := f.slot S 1
  have q : b 3=M (b 2) := g.slot S 1
  have u : a 18=M (a 19) := S.flip_match (f.slot S 9)
  have v : b 18=M (b 19) := S.flip_match (g.slot S 9)
  exact ⟨by rw [p,q,h.right],by rw [u,v,h.left]⟩

lemma rigid_of_step (step : ∀ a b, Face G M a → Face G M b → Frame a b → a 4=b 4) :
    Rigid G M := by
  intro a b f g h
  have all (n : ℕ) : Frame (atIndex a (pos ↑n)) (atIndex b (pos ↑n)) := by
    induction n with
    | zero =>
      have t (z : Ring V) : atIndex z 0=z := by funext w;simp [atIndex]
      simpa [t,show pos 0=0 from rfl] using h
    | succ n ih =>
      have ff := f.shift S ↑n
      have gg := g.shift S ↑n
      have x := (ih.more S ff gg).1
      have y := step _ _ ff gg ih
      have inc (z : Pos) : z+pos ↑(n+1:ℕ)=z+2+pos ↑n := by
        rw [Nat.cast_succ,pos_add,show pos 1=2 by decide]
        abel
      constructor
      all_goals
        rw [atIndex,atIndex,inc]
        first | exact ih.right | exact ih.one | exact x | exact y
  funext z
  obtain ⟨i,e|e⟩ := (by decide : ∀ j : Pos, ∃ i : Slot, j=0+pos i ∨ j=1+pos i) z
  · rw [e]
    have H := all i.val
    simp only [Fin.cast_val_eq_self] at H
    exact H.zero
  · rw [e]
    have H := all i.val
    simp only [Fin.cast_val_eq_self] at H
    exact H.one

end Twenty.Twin
