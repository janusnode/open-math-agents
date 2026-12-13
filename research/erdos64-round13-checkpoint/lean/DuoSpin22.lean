import DuoTag22
import TriFace22
/-!
# Rotations from two-edge transitivity and four-edge uniqueness

There are only four ordered pairs of consecutive binary orbit labels.
Among five consecutive even rotations two must have the same pair.
Then a nonzero even shift lifts, hence every even shift lifts since
11 is prime.
-/
open SimpleGraph Function
open Fin.NatCast
namespace TwentyTwo.Double
variable {V : Type} {G : SimpleGraph V} {a b c : Ring V} {f : Ring V → Bool} {k : Bool}

lemma Tag.rigid (h : Tag G f) (ga : Good G a) (g : G ≃g G)
    (e0 : g (a 0)=a 0) (e1 : g (a 1)=a 1) (e2 : g (a 2)=a 2) : g (a 3)=a 3 :=
  (h.agree (ga.map g) ga e0 e1 e2).mp (h.invariant (same_map g _)).symm

lemma Tag.faces (h : Tag G f) (T : Duo G) (U : Unique4 G) (ga : Good G a) (gb : Good G b)
    (h0 : f a=f b) (h1 : f (shift a)=f (shift b)) : Faces G a b := by
  obtain ⟨g,e0,e1,e2,e3⟩ := h.same T ga gb h0
  have e4 : g (a 4)=b 4 := (h.agree (ga.shift.map g) gb.shift e1 e2 e3).mp
    ((h.invariant (same_map g _)).symm.trans h1)
  have eq := U _ _ (ga.map g) gb e0 e1 e2 e3 e4
  exact ⟨g,fun i => congrFun eq i⟩

lemma Tag.spins (h : Tag G f) (T : Duo G) (U : Unique4 G) : Spins G := by
  intro a ga s hs
  let t : Fin 5 → Fin 22 := fun j => ↑(2*j.val:ℕ)
  let w (j : Fin 5) := (f (atIndex a (t j)), f (shift (atIndex a (t j))))
  obtain ⟨p,q,ne,e⟩ := Fintype.exists_ne_map_eq_of_card_lt w
    (by simp)
  obtain ⟨g,m⟩ := h.faces T U (ga.atIndex (t p)) (ga.atIndex (t q))
    (congrArg Prod.fst e) (congrArg Prod.snd e)
  have aux (n : ℕ) : ∃ z : G ≃g G, ∀ j, z (a j)=a (j+↑n*(t q-t p)) := by
    induction n with
    | zero => exact ⟨SimpleGraph.Iso.refl,fun j => by simp⟩
    | succ n ih =>
      obtain ⟨z,hz⟩ := ih
      refine ⟨z.trans g,fun j => ?_⟩
      have u (y : Fin 22) : g (a y)=a (y+(t q-t p)) := by
        have r := m (y-t p)
        simp only [atIndex,sub_add_cancel] at r
        rw [r]
        congr 1
        abel
      change g (z (a j))=_
      rw [hz,u,Nat.cast_succ,add_mul,one_mul,add_assoc]
  have num : ∀ p q : Fin 5, p≠q → ∀ j : Fin 22, j.val%2=0 →
      ∃ n : Fin 11, (↑n.val:Fin 22)*(↑(2*q.val:ℕ)-↑(2*p.val:ℕ))=j := by decide +kernel
  obtain ⟨n,r⟩ := num p q ne s hs
  change ↑n.val*(t q-t p)=s at r
  simpa only [r] using aux n.val

lemma Tag.two (h : Tag G f) (R : Spins G) (ga : Good G a) :
    f a=f (shift (shift a)) := by
  obtain ⟨g,e⟩ := R a ga 2 (by decide)
  have eq : g ∘ a=shift (shift a) := by
    funext i
    simp only [shift,comp_apply,e,add_assoc,show (1:Fin 22)+1=2 by decide]
  exact eq ▸ h.invariant (same_map g a)

lemma Tag.prev (h : Tag G f) (R : Spins G) (ga : Good G a) :
    bits f a 21=f (shift a) := by
  have e : shift (atIndex a 21)=a := by
    funext i
    simp only [atIndex,shift,add_assoc,show (1:Fin 22)+21=0 by decide,add_zero]
  unfold bits
  simpa only [e] using h.two R (ga.atIndex 21)

lemma Tag.rot (h : Tag G f) (R : Spins G) (ga : Good G a)
    (ha : f a≠f (shift a)) (i : Fin 22) :
    f (atIndex a i)≠f (shift (atIndex a i)) := by
  have rot (n : ℕ) : f (atIndex a ↑n)≠f (shift (atIndex a ↑n)) := by
    induction n with
    | zero =>
      have e : atIndex a 0=a := by funext j;simp [atIndex]
      simpa only [Nat.cast_zero,e] using ha
    | succ n ih =>
      have e : atIndex a ↑(n+1)=shift (atIndex a ↑n) := by
        funext j
        simp only [atIndex,shift,Nat.cast_succ,add_assoc,add_comm (1:Fin 22) (↑n:Fin 22)]
      rw [e]
      exact fun t => ih ((h.two R (ga.atIndex ↑n)).trans t.symm)
  simpa using rot i.val

lemma Coloring.ear (h : Coloring G f k) (T : Duo G) (R : Spins G)
    (ga : Good G a) (gb : Good G b) (e : f a≠f b)
    (d : f (shift a)≠f (shift b)) : ∃ c, Ear G a 0 c := by
  obtain ⟨g,e0,e1,e2⟩ := T _ _ gb ga
  have r : g (b 3)≠a 3 := by
    intro x
    exact e (h.invariant (Same.symm ⟨g,e0,e1,e2,x⟩))
  have l : g (b 21)≠a 21 := by
    intro x
    have m := (h.prior (gb.map g) ga e0 e1 e2).mpr x
    rw [h.mapped,h.prev R gb,h.prev R ga] at m
    exact d m.symm
  exact ⟨_,(gb.map g).atIndex 2,e2,e1,e0,r,l⟩

lemma Coloring.corona (h : Coloring G f k) (T : Duo G) (R : Spins G)
    (nt : ¬ Tri G) : ∃ a B, Corona G a B := by
  have ex : ∃ a, Good G a ∧ ∀ i, ∃ b, Ear G (atIndex a i) 0 b := by
    by_cases w : ∃ a, Good G a ∧ f a≠f (shift a)
    · obtain ⟨a,ga,ne⟩ := w
      refine ⟨a,ga,fun i => ?_⟩
      have x := h.rot R ga ne i
      exact h.ear T R (ga.atIndex i) (ga.atIndex i).shift x
        (fun e => x ((h.two R (ga.atIndex i)).trans e.symm))
    push Not at w
    have first : ∃ a, Good G a := by
      by_contra! none
      exact nt (fun a _ ga => (none a ga).elim)
    obtain ⟨a,ga⟩ := first
    refine ⟨a,ga,fun i => ?_⟩
    have second : ∃ b, Good G b ∧ f (atIndex a i)≠f b := by
      by_contra! all
      exact nt (fun c d gc gd => h.same T gc gd ((all _ gc).symm.trans (all _ gd)))
    obtain ⟨b,gb,e⟩ := second
    exact h.ear T R (ga.atIndex i) gb e
      (fun q => e ((w _ (ga.atIndex i)).trans (q.trans (w _ gb).symm)))
  obtain ⟨a,ga,all⟩ := ex
  choose B hb using all
  refine ⟨a,B,ga,fun i => ?_⟩
  have p := hb i
  refine ⟨p.good,?_,?_,?_,?_,?_⟩
  · simpa [atIndex,add_comm] using p.r
  · simpa [atIndex,add_comm] using p.m
  · simpa [atIndex] using p.l
  · simpa [atIndex,add_comm] using p.top
  · simpa [atIndex,sub_eq_neg_add] using p.bot

end TwentyTwo.Double
#print axioms TwentyTwo.Double.Tag.spins
#print axioms TwentyTwo.Double.Coloring.corona
