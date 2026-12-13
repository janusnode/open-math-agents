import DialFrame
import TwentyArcLow
/-!
# Equivariant instructions for a frame

A frame points along an edge. Rotation cycles the three outgoing edges.
The four possible phase changes act transitively on frames over the
same pointed edge. The remaining laws are checked on functions before
passing to the opposite permutation group.
-/
open SimpleGraph Function
namespace Twenty.Compass
open Dial
variable {V F : Type} {G : SimpleGraph V}

def Result (G : SimpleGraph V) (d : Mode) :=
  ∃ (F : Type) (π : F → V) (R T : Op F) (H : Phase → Op F),
    Frame G d π R T H ∧ Surjective π

structure Machine (G : SimpleGraph V) (d : Mode) (x y : F → V)
    (r t : F → F) (h : Phase → F → F) : Prop where
  cube : ∀ a, r (r (r a))=a
  cross : ∀ a, t (t a)=h (twist d) a
  unit : ∀ a, h zero a=a
  mult : ∀ p q a, h q (h p a)=h (combine p q) a
  move : ∀ p a, t (h p a)=h (swap d p) (t a)
  roll : ∀ p a, r (h p a)=h p (if bit d p then r (r a) else r a)
  fixed : ∀ a, x (r a)=x a
  stay : ∀ p a, x (h p a)=x a
  adj : ∀ a, G.Adj (x a) (y a)
  point : ∀ a, x (t a)=y a
  ne : ∀ a, y a ≠ y (r a)
  cover : ∀ a b, x a=x b → y a=y b → ∃ p, ok d p ∧ b=h p a
  trans : ∀ a b, ∃ g : F → F, g a=b ∧ (∀ u, g (r u)=r (g u)) ∧
    (∀ u, g (t u)=t (g u)) ∧ ∀ u p, g (h p u)=h p (g u)

variable [Fintype V] [DecidableRel G.Adj]
theorem Machine.result {d : Mode} {x y : F → V} {r t : F → F} {h : Phase → F → F}
    (A : Machine G d x y r t h) (hd : ∀ v, G.degree v=3) (sur : Surjective x) :
    Result G d := by
  have hh (p : Phase) (a : F) : h p (h p a)=a := by rw [A.mult,comb_self,A.unit]
  let R : Op F := MulOpposite.op (Equiv.mk r (fun a => r (r a)) A.cube A.cube)
  let T : Op F := MulOpposite.op (Equiv.mk t (fun a => t (t (t a)))
    (fun a => by change t (t (t (t a)))=a;rw [A.cross,A.cross,hh]) (fun a => by change t (t (t (t a)))=a;rw [A.cross,A.cross,hh]))
  let H : Phase → Op F := fun p => MulOpposite.op (Equiv.mk (h p) (h p) (hh p) (hh p))
  have turnR (a : F) (s : Bool) : act a (Dial.turn R s) = if s then r (r a) else r a := by
    cases s <;> rfl
  have ne2 (a : F) : y a ≠ y (r (r a)) := by
    simpa only [A.cube] using (A.ne (r (r a))).symm
  have laws : Laws d R T H := by
    refine ⟨act_ext A.cube,act_ext A.cross,act_ext A.unit,fun p q => act_ext (A.mult p q),
      fun p => act_ext (A.move p),?_⟩
    intro p s
    apply act_ext
    intro a
    rw [act_mul,act_mul,turnR,turnR]
    change (if s then r (r (h p a)) else r (h p a)) =
      h p (if s ^^ bit d p then r (r a) else r a)
    cases s <;> cases e : bit d p <;>
      simp only [A.roll,e,Bool.false_eq_true,↓reduceIte,Bool.false_xor,Bool.xor_false,
        Bool.true_xor,Bool.not_true,A.cube]
  refine ⟨F,x,R,T,H,⟨laws,A.fixed,fun a p => A.stay p a,?_,?_,?_,A.trans⟩,sur⟩
  · intro a
    change G.Adj (x a) (x (t a))
    rw [A.point]
    exact A.adj a
  · intro a s
    change x (t a) ≠ x (t (act a (Dial.turn R s)))
    rw [A.point,A.point,turnR]
    cases s
    · exact A.ne a
    · exact ne2 a
  · intro a b eq
    have e1 := A.adj (r a)
    have e2 := A.adj (r (r a))
    have e3 := A.adj b
    rw [A.fixed] at e1
    rw [A.fixed,A.fixed] at e2
    rw [← eq] at e3
    rcases three hd (A.adj a) e1 e2 e3 (A.ne a) (ne2 a) (A.ne (r a)) with e|e|e
    · obtain ⟨p,hp,k⟩ := A.cover a b eq e.symm
      exact ⟨p,hp,.inl k⟩
    · obtain ⟨p,hp,k⟩ := A.cover (r a) b ((A.fixed a).trans eq) e.symm
      exact ⟨p,hp,.inr ⟨false,k⟩⟩
    · obtain ⟨p,hp,k⟩ := A.cover (r (r a)) b (by rw [A.fixed,A.fixed,eq]) e.symm
      exact ⟨p,hp,.inr ⟨true,k⟩⟩

end Twenty.Compass
