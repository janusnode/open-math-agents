import DartStep22

/-!
# A half-turn cannot carry a nine-step transition to one step

The chart dynamics are reversible and commute with automorphisms.
A single antipodal return would therefore force every chart to have
one. This conjugates the successor to its ninth iterate by an
involution. Its order divides both 22 and 80, which is impossible.
-/
open SimpleGraph Function
open Fin.NatCast
namespace TwentyTwo.Single
open Thread
variable {V : Type} {G : SimpleGraph V} {f : Ring V → Bool}
variable {F : Face G → Face G} {A B : Face G}

def R (a : Face G) : Face G := ⟨_,a.property.atIndex 11⟩
def J (a : Face G) : Face G := ⟨_,(a.property.atIndex 3).flip⟩
def liftFace (g : G ≃g G) (a : Face G) : Face G := ⟨_,a.property.map g⟩

lemma RR (a : Face G) : R (R a)=a := by
  apply Subtype.ext
  funext i
  exact congrArg a.val ((by decide : ∀ i : Fin 22, i+11+11=i) i)

lemma RJ (a : Face G) : R (J a)=J (R a) := by
  apply Subtype.ext
  funext i
  exact congrArg a.val ((by decide : ∀ i : Fin 22, -(i+11)+3= -i+3+11) i)

lemma Jstep (h : Step A.val B.val) : Step (J B).val (J A).val := by
  refine ⟨le_rfl,by decide,?_,h.left.symm,h.right.symm⟩
  intro j hj
  interval_cases j
  · exact h.beginning.2
  · exact h.beginning.1

lemma liftStep (g : G ≃g G) (h : Step A.val B.val) :
    Step (liftFace g A).val (liftFace g B).val :=
  ⟨h.lo,h.hi,fun i le => congrArg g (h.eq i le),g.injective.ne h.left,g.injective.ne h.right⟩

lemma liftSame (U : Unique2 G) (h : Same G A.val B.val) :
    ∃ g : G ≃g G, liftFace g A=B := by
  obtain ⟨g,x,y,z⟩ := h
  exact ⟨g,Subtype.ext (U _ _ (A.property.map g) B.property x y z)⟩

def Jump (F : Face G → Face G) (A : Face G) :=
  Step (R A).val (R (F^[9] A)).val

variable [Fintype V] [DecidableRel G.Adj]

lemma next_duo (T : Ports.ArcTrans G) (hd : ∀ x, G.degree x=3) (U : Unique2 G)
    (D : Duo G) : ∃ F : Face G → Face G, Next G (fun _ => false) F := by
  have aux (A : Face G) : ∃ B : Face G, Step A.val B.val := by
    obtain ⟨a,ga⟩ := A
    have gb := (ga.atIndex 3).flip
    obtain ⟨s,x,y,z⟩ := D _ _ gb ga.shift
    obtain ⟨g,p,q,r⟩ := transposition T hd (ga.step 2) (ga.step 1).symm
      (ga.inj.ne (by decide)) s y x z
    let b := g ∘ flip (atIndex a 3)
    have gg : Good G b := gb.map g
    have w : b 21≠a 4 := fun h =>
      r (congrFun (U _ _ (gg.atIndex 21) (ga.atIndex 4).flip h p q) 3)
    refine ⟨⟨b,gg⟩,le_rfl,by decide,?_,r.symm,w.symm⟩
    intro j hj
    interval_cases j
    · exact q.symm
    · exact p.symm
  choose F hF using aux
  exact ⟨F,hF,fun _ => rfl⟩

namespace Next
variable (N : Next G f F) (hd : ∀ x, G.degree x=3) (U : Unique2 G)
include N hd U

lemma determines (h : Step A.val B.val) : F A=B :=
  Subtype.ext (successor_unique hd U A.property (F A).property B.property (N.goes A) h)

lemma undo (n : ℕ) (A : Face G) : F^[n] (J (F^[n] A))=J A := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iterate_succ_apply,iterate_succ_apply',N.determines hd U (Jstep (N.goes _))]
    exact ih

lemma reverse_jump (h : Jump F A) : Jump F (J (F^[9] A)) := by
  unfold Jump
  rw [N.undo hd U,RJ,RJ]
  exact Jstep h

lemma automorphism (g : G ≃g G) : Function.Commute (liftFace g) F := by
  intro A
  exact (N.determines hd U (liftStep g (N.goes A))).symm

lemma transfer (h : Jump F A) (s : Same G A.val B.val) : Jump F B := by
  obtain ⟨g,rfl⟩ := liftSame U s
  unfold Jump
  rw [← (N.automorphism hd U g).iterate_right 9 A]
  exact liftStep g h

lemma every (T : Ports.ArcTrans G) (C : Coloring G f) (h : Jump F A) :
    ∀ B, Jump F B := by
  have prop {X Y : Face G} (e : f X.val=f Y.val) (n : ℕ) :
      f (F^[n] X).val=f (F^[n] Y).val := by
    obtain ⟨g,rfl⟩ := liftSame U (C.same T X.property Y.property e)
    rw [← (N.automorphism hd U g).iterate_right n X]
    exact C.invariant (same_map g _)
  have pair (X : Face G) : f (F (F X)).val=f X.val := by
    have a : f X.val=f (F X).val → f (F X).val=f (F (F X)).val :=
      fun e => prop (X:=X) (Y:=F X) e 1
    have b : f (F X).val=f (F (F X)).val → f X.val=f (F X).val := by
      intro e
      have d := prop (X:=F X) (Y:=F (F X)) e 21
      change f (F^[22] X).val=f (F^[22] (F X)).val at d
      simpa only [N.closed hd U,id_eq] using d
    exact (by decide : ∀ x y z : Bool, (x=y → y=z) → (y=z → x=y) → z=x) _ _ _ a b
  have even (n : ℕ) : f (F^[2*n] A).val=f A.val := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Nat.mul_succ,add_comm,iterate_add_apply]
      exact (pair _).trans ih
  have alt : f (J (F^[9] A)).val= !(f A.val) := by
    have flip : f (J (F^[9] A)).val= !(f (shift (F^[9] A).val)) := by
      have e : (J (F^[9] A)).val=rho (shift (F^[9] A).val) := by
        funext i
        exact congrArg (F^[9] A).val ((by decide : ∀ i : Fin 22, -i+3= -i+2+1) i)
      rw [e,C.flipbit (F^[9] A).property.shift]
    rw [flip,← N.sign]
    rw [← iterate_succ_apply' F 9 A]
    exact congrArg Bool.not (even 5)
  intro B
  by_cases e : f A.val=f B.val
  · exact N.transfer hd U h (C.same T A.property B.property e)
  have d : f (J (F^[9] A)).val=f B.val :=
    alt.trans ((by decide : ∀ x y : Bool, x≠y → (!x)=y) _ _ e)
  exact N.transfer hd U (N.reverse_jump hd U h) (C.same T (J _).property B.property d)

lemma impossible (h : ∀ A, Jump F A) (A : Face G) : False := by
  have e : Semiconj R (F^[9]) F := fun X => (N.determines hd U (h X)).symm
  have eq : F^[81]=F := by
    funext X
    have u : R (F^[81] X)=F^[9] (R X) := by
      rw [show 81=9*9 by decide,iterate_mul]
      exact e.iterate_right 9 X
    rw [← RR (F^[81] X),u,e (R X),RR]
  have d : F^[80]=id := by
    funext X
    have u := congrFun eq X
    rw [show 81=80+1 by decide,iterate_succ_apply'] at u
    have t := congrArg (F^[21]) u
    change F^[22] (F^[80] X)=F^[22] X at t
    simpa only [N.closed hd U,id_eq] using t
  have k : F^[2]=id := calc
    F^[2] = F^[22*29+2] := by rw [iterate_add,iterate_mul,N.closed hd U,iterate_id,id_comp]
    _ = F^[80*8] := rfl
    _ = id := by rw [iterate_mul,d,iterate_id]
  have v : F (F A)=A := congrFun k A
  have s := N.goes (F A)
  rw [v] at s
  exact (N.goes A).left s.beginning.2

end Next
end TwentyTwo.Single
#print axioms TwentyTwo.Single.Next.impossible
