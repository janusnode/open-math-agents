import DartPeriod22
import Thread22Return

/-!
# Following the unique neighbouring chart

Under two-edge uniqueness, there is just one possible successor of a
chart at the specified seam. Its first turn has the sign of the second
turn of the old chart. Successors go around a single central 22-cycle.
-/
open SimpleGraph Function
open Fin.NatCast
namespace TwentyTwo.Single
open Thread
variable {V : Type} {G : SimpleGraph V} {a b c : Ring V} {f : Ring V → Bool}

abbrev Face (G : SimpleGraph V) := {a : Ring V // Good G a}

structure Next (G : SimpleGraph V) (f : Ring V → Bool) (F : Face G → Face G) : Prop where
  goes : ∀ A, Step A.val (F A).val
  sign : ∀ A, f (F A).val=f (shift A.val)

lemma exists_next (T : Ports.ArcTrans G) (C : Coloring G f) (U : Unique2 G) :
    ∃ F : Face G → Face G, Next G f F := by
  have aux (A : Face G) : ∃ B : Face G,
      Step A.val B.val ∧ f B.val=f (shift A.val) := by
    obtain ⟨a,ga⟩ := A
    obtain ⟨g,x,y⟩ := T _ _ _ _ (ga.shift.step 0) (ga.step 2).symm
    let b := g ∘ shift a
    have gb : Good G b := ga.shift.map g
    have e : f b=f (shift a) := (C.invariant (same_map g (shift a))).symm
    have z : b 2≠a 1 := by
      intro h
      have m : f b=f (rho (shift a)) := (C.agree gb (ga.shift.atIndex 2).flip x y).mpr h
      rw [C.flipbit ga.shift,e] at m
      exact (by decide : ∀ x : Bool, x≠(!x)) _ m
    have w : b 21≠a 4 := fun h =>
      z (congrFun (U _ _ (gb.atIndex 21) (ga.atIndex 4).flip h x y) 3)
    refine ⟨⟨b,gb⟩,⟨le_rfl,by decide,?_,z.symm,w.symm⟩,e⟩
    intro j hj
    interval_cases j
    · exact y.symm
    · exact x.symm
  choose F hF using aux
  exact ⟨F,fun A => (hF A).1,fun A => (hF A).2⟩

structure Around (a c : Ring V) : Prop where
  x : a 1=c 0
  y : a 2=c 1
  z : a 3≠c 2
  w : a 0≠c 21

variable {F : Face G → Face G}

lemma Next.center (N : Next G f F) (A : Face G) :
    ∃ c, Good G c ∧ Around A.val c := by
  let X : Face G := ⟨_,A.property.atIndex 21⟩
  have m := N.goes X
  exact ⟨_,(F X).property.rev,m.beginning.2.symm,m.beginning.1.symm,m.right,m.left⟩

variable [Fintype V] [DecidableRel G.Adj]

lemma successor_unique (hd : ∀ x, G.degree x=3) (U : Unique2 G)
    (ga : Good G a) (gb : Good G b) (gc : Good G c)
    (e : Step a b) (d : Step a c) : b=c := by
  have x := e.beginning.1.trans d.beginning.1.symm
  have y := e.beginning.2.trans d.beginning.2.symm
  apply U _ _ gb gc x y
  exact third_eq hd (q:=a 3) (ga.step 1).symm (ga.step 2)
    (e.beginning.2 ▸ gb.step 1) (d.beginning.2 ▸ gc.step 1)
    (ga.inj.ne (by decide)) e.left.symm (by rw [← e.beginning.1];exact gb.inj.ne (by decide))
    d.left.symm (by rw [← d.beginning.1];exact gc.inj.ne (by decide))

lemma Around.advance (u : Around a c) (hd : ∀ x, G.degree x=3) (U : Unique2 G)
    (ga : Good G a) (gb : Good G b) (gc : Good G c) (e : Step a b) :
    Around b (shift c) := by
  have k : b 2=c 2 := third_eq hd (q:=a 3) (ga.step 1).symm (ga.step 2)
    (e.beginning.2 ▸ gb.step 1) (u.y.symm ▸ gc.step 1)
    (ga.inj.ne (by decide)) e.left.symm (by rw [← e.beginning.1];exact gb.inj.ne (by decide))
    (by rw [u.x];exact gc.inj.ne (by decide)) u.z.symm
  refine ⟨e.beginning.2.trans u.y,k,?_,?_⟩
  · intro h
    have t := U _ _ gb.shift gc.shift (e.beginning.2.trans u.y) k h
    exact ga.inj.ne (by decide : (3:Fin 22)≠1)
      (e.beginning.1.symm.trans ((congrFun t 21).trans u.x.symm))
  exact fun h => ga.inj.ne (by decide : (3:Fin 22)≠1) (e.beginning.1.symm.trans (h.trans u.x.symm))

lemma Around.unique (u : Around a c) (v : Around b c) (hd : ∀ x, G.degree x=3)
    (U : Unique2 G) (ga : Good G a) (gb : Good G b) (gc : Good G c) : a=b := by
  have x : a 0=b 0 := third_eq hd (p:=c 1) (gc.step 0) (gc.step 21).symm
    (u.x ▸ (ga.step 0).symm) (v.x ▸ (gb.step 0).symm) (gc.inj.ne (by decide))
    (by rw [← u.y];exact ga.inj.ne (by decide)) u.w
    (by rw [← v.y];exact gb.inj.ne (by decide)) v.w
  exact U _ _ ga gb x (u.x.trans v.x.symm) (u.y.trans v.y.symm)

lemma Next.closed (N : Next G f F) (hd : ∀ x, G.degree x=3) (U : Unique2 G) :
    F^[22]=id := by
  funext A
  obtain ⟨c,gc,u⟩ := N.center A
  have aux (n : ℕ) : Around (F^[n] A).val (atIndex c ↑n) := by
    induction n with
    | zero => simpa only [Nat.cast_zero,at_zero,iterate_zero_apply] using u
    | succ n ih =>
      have rot : atIndex c ↑(n+1)=shift (atIndex c ↑n) := by
        funext j
        simp [atIndex,shift,add_assoc,add_comm (1:Fin 22) (↑n:Fin 22)]
      rw [rot,iterate_succ_apply']
      exact ih.advance hd U (F^[n] A).property (F _).property (gc.atIndex _) (N.goes _)
  have v : Around (F^[22] A).val c := by
    simpa only [show ((22:ℕ):Fin 22)=0 by decide,at_zero] using aux 22
  exact Subtype.ext (v.unique u hd U (F^[22] A).property A.property gc)

end TwentyTwo.Single
#print axioms TwentyTwo.Single.Next.closed
