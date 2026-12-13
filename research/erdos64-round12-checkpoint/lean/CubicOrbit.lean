import CubicFan
/-!
# A two-to-one equivariant projection

If the total space is not transitive, each of its two orbits is a
section. The section is unique once its orbit is fixed.
-/
open SimpleGraph Function
namespace Twenty.Compass

theorem selector {A B : Type} (p : A → B) (s : A → A) (r : A → A → Prop)
    (eqv : Equivalence r) (inv : ∀ a, s (s a)=a) (stay : ∀ a, p (s a)=p a)
    (pres : ∀ a b, r a b → r (s a) (s b)) (onto : Surjective p)
    (pair : ∀ a b, p a=p b → a=b ∨ a=s b) (base : ∀ a b, r a b ∨ r a (s b))
    (lack : ¬∀ a b, r a b) :
    (∀ a, ¬ r a (s a)) ∧ ∃ j : B → A, (∀ b, p (j b)=b) ∧ (∀ a b, r (j a) (j b)) ∧
      (∀ a b, r (j a) b → j (p b)=b) := by
  have separate (a : A) : ¬ r a (s a) := by
    intro h
    have all (b) : r a b := by
      rcases base a b with t|t
      · exact t
      · exact eqv.trans h (by simpa only [inv] using pres _ _ t)
    exact lack (fun b c => eqv.trans (eqv.symm (all b)) (all c))
  refine ⟨separate,?_⟩
  push Not at lack
  obtain ⟨a,-⟩ := lack
  have choose (b : B) : ∃ v, p v=b ∧ r a v := by
    obtain ⟨u,rfl⟩ := onto b
    rcases base a u with e|e
    · exact ⟨u,rfl,e⟩
    · exact ⟨s u,stay _,e⟩
  choose j hj rel using choose
  refine ⟨j,hj,fun b c => eqv.trans (eqv.symm (rel b)) (rel c),?_⟩
  intro u v h
  rcases pair _ _ (hj (p v)) with t|t
  · exact t
  · have q := eqv.trans (eqv.symm (eqv.trans (rel u) h)) (rel (p v))
    rw [t] at q
    exact (separate _ q).elim

variable {V : Type} {G : SimpleGraph V}
namespace Fan

theorem equivalence : Equivalence (Related (G:=G)) := by
  refine ⟨Related.refl,?_,?_⟩
  · rintro a _ ⟨g,rfl⟩
    exact ⟨g.symm,equal (g.symm_apply_apply _) (g.symm_apply_apply _)
      (g.symm_apply_apply _) (g.symm_apply_apply _)⟩
  · rintro a _ _ ⟨g,rfl⟩ ⟨h,rfl⟩
    exact ⟨g.trans h,rfl⟩

end Fan
variable [Fintype V] [DecidableRel G.Adj]

theorem dart (hd : ∀ x, G.degree x=3) (ha : Arc G) (no : ¬Pairs G) : Result G .dart := by
  obtain ⟨sep,j,hj,_,unique⟩ := selector (Fan.toArrow (G:=G)) Fan.sw Fan.Related
    Fan.equivalence (fun _ => rfl) (fun _ => rfl) (fun _ _ => Fan.Related.sw)
    (Fan.extend hd) (fun _ _ h => Fan.pair hd (congrArg Arrow.x h) (congrArg Arrow.y h))
    (Fan.related_or hd ha) no
  have rot (a : Fan G) : Fan.Related a a.rot := by
    rcases Fan.related_or hd ha a a.rot with e|⟨g,h⟩
    · exact e
    exfalso
    apply sep (a.rot.rot)
    refine ⟨g,?_⟩
    exact congrArg (fun b : Fan G => b.rot.rot) h
  let r (a) := (j a).rot.toArrow
  have move (a) : j (r a)=(j a).rot := unique _ _ (rot _)
  have cube (a) : r (r (r a))=a := by
    unfold r at *
    rw [move,move]
    exact hj a
  have nat (a) (g : G ≃g G) : (r a).map g=r (Arrow.map a g) := by
    have t := unique a ((j a).map g) ⟨g,rfl⟩
    change j ((j a).toArrow.map g)=_ at t
    rw [hj] at t
    unfold r
    rw [t]
    rfl
  have M : Machine G .dart Arrow.x Arrow.y r Arrow.rev (fun _ a => a) := by
    refine ⟨cube,fun _ => rfl,fun _ => rfl,fun _ _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl,
      fun a => (show Arrow.x (j a).toArrow=a.x from congrArg Arrow.x (hj a)),fun _ _ => rfl,Arrow.e,fun _ => rfl,?_,?_,?_⟩
    · intro a
      exact (congrArg Arrow.y (hj a)).symm.trans_ne (j a).yp
    · intro a b e f
      exact ⟨Dial.zero,rfl,(Arrow.equal e f).symm⟩
    · intro a b
      obtain ⟨g,e,f⟩ := ha _ _ _ _ a.e b.e
      exact ⟨fun d => d.map g,Arrow.equal e f,fun u => nat u g,fun _ => rfl,fun _ _ => rfl⟩
  exact M.result hd (onto hd)

end Twenty.Compass
#print axioms Twenty.Compass.dart
