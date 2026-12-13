import DartColor22
import Nested22

/-!
# Two-periodic turn labels

When all shortest cycles have period dividing two, a three-edge path
determines its entire chart. Failure of two-edge uniqueness then gives
an ear on each two-edge path: move a witness or its reversal according
to the sign of that path. Even rotations preserve the two labels, so
the corona theorem applies.
-/
open SimpleGraph Function
open Fin.NatCast
namespace TwentyTwo.Single
variable {V : Type} {G : SimpleGraph V} {a b c : Ring V} {f : Ring V → Bool}

def Paired (G : SimpleGraph V) (f : Ring V → Bool) : Prop :=
  ∀ b, Good G b → ∀ i : Fin 22, f (atIndex b (i+2))=f (atIndex b i)

lemma at_zero (x : Ring V) : atIndex x 0=x := by funext i;simp [atIndex]

lemma Paired.twice (P : Paired G f) (ga : Good G a) : f (shift (shift a))=f a := by
  have e : atIndex a 2=shift (shift a) := by
    funext i
    simp only [atIndex,shift,add_assoc,show (1:Fin 22)+1=2 by decide]
  simpa only [zero_add,e,at_zero] using P _ ga 0

lemma Paired.even (P : Paired G f) (ga : Good G a) (i : Fin 22) (hi : i.val%2=0) :
    f (atIndex a i)=f a := by
  have aux (n : ℕ) : f (atIndex a ↑(n*2))=f a := by
    induction n with
    | zero => simp [at_zero]
    | succ n ih =>
      rw [Nat.succ_mul,Nat.cast_add,Nat.cast_ofNat,P _ ga]
      exact ih
  simpa [show i.val/2*2=i.val by omega] using aux (i.val/2)

lemma Paired.extend (P : Paired G f) (C : Coloring G f) (ga : Good G a) (gb : Good G b)
    (e0 : a 0=b 0) (e1 : a 1=b 1) (h : f a=f b) (k : f (shift a)=f (shift b)) :
    a=b := by
  have aux (n : ℕ) : a ↑n=b ↑n ∧ a (↑n+1)=b (↑n+1) ∧
      f (atIndex a ↑n)=f (atIndex b ↑n) ∧
      f (shift (atIndex a ↑n))=f (shift (atIndex b ↑n)) := by
    induction n with
    | zero => simp only [Nat.cast_zero,at_zero,zero_add];exact ⟨e0,e1,h,k⟩
    | succ n ih =>
      obtain ⟨u,v,p,q⟩ := ih
      have rot (x : Ring V) : atIndex x ↑(n+1)=shift (atIndex x ↑n) := by
        funext j
        simp [atIndex,shift,add_assoc,add_comm (1:Fin 22) (↑n:Fin 22)]
      have w := (C.agree (ga.atIndex ↑n) (gb.atIndex ↑n)
        (by simpa [atIndex]) (by simpa [atIndex,add_comm] using v)).mp p
      rw [rot,rot,P.twice (ga.atIndex _),P.twice (gb.atIndex _)]
      refine ⟨by simpa,?_,q,p⟩
      simp only [atIndex] at w
      rw [Nat.cast_succ,add_assoc,show (1:Fin 22)+1=2 by decide,add_comm]
      exact w
  funext i
  simpa using (aux i.val).1

lemma Paired.three (P : Paired G f) (C : Coloring G f) : Unique3 G := by
  intro a b ga gb e0 e1 e2 e3
  exact P.extend C ga gb e0 e1 ((C.agree ga gb e0 e1).mpr e2)
    ((C.agree ga.shift gb.shift e1 e2).mpr e3)

lemma Paired.spins (P : Paired G f) (C : Coloring G f) (T : Ports.ArcTrans G) : Spins G := by
  intro a ga s hs
  obtain ⟨g,e0,e1⟩ := T _ _ _ _ (ga.step 0) ((ga.atIndex s).step 0)
  have e : shift (atIndex a s)=atIndex (shift a) s := by
    funext i
    exact congrArg a (add_right_comm i 1 s)
  have x := (C.invariant (same_map g a)).symm.trans (P.even ga s hs).symm
  have y := (C.invariant (same_map g (shift a))).symm.trans (P.even ga.shift s hs).symm
  rw [← e] at y
  exact fun_from_extend g (P.extend C (ga.map g) (ga.atIndex s) e0 e1 x y)
where
  fun_from_extend {a : Ring V} {s : Fin 22} (g : G ≃g G) (e : g ∘ a=atIndex a s) :
      ∃ g : G ≃g G, ∀ j, g (a j)=a (j+s) := ⟨g,fun j => congrFun e j⟩

lemma ear_from (T : Ports.ArcTrans G) (C : Coloring G f) (U : Unique3 G)
    (ga : Good G a) (gb : Good G b) (gc : Good G c)
    (e0 : b 0=c 0) (e1 : b 1=c 1) (e2 : b 2=c 2) (ne : b ≠ c) (h : f b=f a) :
    ∃ d, Ear G a 0 d := by
  obtain ⟨g,x,y,z⟩ := C.same T gb ga h
  have make (p : Ring V) (gp : Good G p)
      (p0 : p 0=a 0) (p1 : p 1=a 1) (p2 : p 2=a 2) (q : p 3≠a 3) :
      ∃ d, Ear G a 0 d := by
    refine ⟨_,gp.atIndex 2,p2,p1,p0,q,?_⟩
    intro e
    exact q (congrFun (U _ _ (gp.atIndex 21) (ga.atIndex 21) e p0 p1 p2) 4)
  by_cases q : g (b 3)=a 3
  · exact make _ (gc.map g) ((congrArg g e0.symm).trans x) ((congrArg g e1.symm).trans y)
      ((congrArg g e2.symm).trans z) (fun t => ne (U _ _ gb gc e0 e1 e2
        (g.injective (q.trans t.symm))))
  exact make _ (gb.map g) x y z q

lemma Paired.ears (P : Paired G f) (T : Ports.ArcTrans G) (C : Coloring G f)
    (n : ¬Unique2 G) : AllEars G := by
  unfold Unique2 at n
  push Not at n
  obtain ⟨b,c,gb,gc,e0,e1,e2,ne⟩ := n
  intro a ga
  have U := P.three C
  by_cases h : f b=f a
  · exact ear_from T C U ga gb gc e0 e1 e2 ne h
  have nr : rho b ≠ rho c := fun w => ne (U _ _ gb gc e0 e1 e2 (congrFun w 21))
  have v : f (rho b)=f a := by
    rw [C.flipbit gb]
    cases u : f b <;> cases v : f a <;> simp_all
  exact ear_from T C U ga (gb.atIndex 2).flip (gc.atIndex 2).flip e2 e1 e0 nr v

variable [Fintype V] [DecidableRel G.Adj]

lemma Paired.mixed (P : Paired G f) (T : Ports.ArcTrans G)
    (hd : ∀ x, G.degree x=3) (hg : Girth G) (hb : G.IsBipartite)
    (ga : Good G a) (C : Coloring G f) (n : ¬Unique2 G) :
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ G := by
  by_cases h32 : cycleGraph 32 ⊑ G
  · exact ⟨5,by decide,h32⟩
  have U := P.three C
  have H : Calm G := ⟨hd,hg,Scope.odd_free hb 11 (by decide),h32,P.spins C T,
    fun _ _ p q x y z w _ => U _ _ p q x y z w⟩
  obtain ⟨B,h⟩ := (P.ears T C n).corona ga
  refine ⟨7,by decide,?_⟩
  rcases h.three H U with b|b
  · exact h.rim H b hb Rim.scheduleOne
  · exact h.rim H b hb Rim.schedule

end TwentyTwo.Single
#print axioms TwentyTwo.Single.Paired.mixed
