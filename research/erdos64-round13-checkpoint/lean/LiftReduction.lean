import LiftSeed
import Paired22
import TwentyTwoWheel

/-! A coupled matching can be handled by a finite list of words.
Only the nonalternating case uses the list. -/
namespace TwentyTwo.Framed
open SimpleGraph Function Ports
open Fin.NatCast
open TwentyTwo.Labels (Letter Tiling)
variable {V : Type} {G : SimpleGraph V} {M : V → V}
variable [Fintype V] [DecidableRel G.Adj]

def Fiber {F V : Type} (R : F → F) (π : F → V) :=
  ∀ x y : F, π x = π y → ∃ e, x=swap R e y

def Covered (t : Bool) (ws : List Tagged) : Prop :=
  ∀ {V F : Type} (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (f : Letter → F → F) (R : F → F) (π : F → V) (_x : F),
    Uniform G t f R π → Fiber R π → (∀ v, G.degree v=3) → Girth G →
    (∀ m : ℕ, 1 ≤ m → ¬cycleGraph (2*m+1) ⊑ G) →
    (∀ k : ℕ, 2 ≤ k → ¬cycleGraph (2^k) ⊑ G) →
    (∀ e, ¬Closed f R (List.replicate 22 1,e)) →
    ∀ w ∈ ws, Closed f R w → False

lemma Covered.append {t : Bool} {a b : List Tagged} (h : Covered t a) (k : Covered t b) :
    Covered t (a++b) := by
  intro V F G _ _ f R π x U B d g o n r w mem
  rcases List.mem_append.mp mem with l|l
  · exact h G f R π x U B d g o n r w l
  exact k G f R π x U B d g o n r w l

lemma Covered.byRows {t : Bool} {ws : List Tagged} (h : Check.All t ws) : Covered t ws := by
  intro V F G _ _ f R π x U _ _ hg odd no rep w mem hw
  exact Check.resolve U x hg odd no rep (h w mem) hw

theorem coupled_reduction (S : Action G M) (C : Coupled G M)
    (odd : ∀ m : ℕ, 1 ≤ m → ¬cycleGraph (2*m+1) ⊑ G)
    (a : (cycleGraph 22).Copy G)
    (checked : ∀ t, Trim.Verified t 21 [0])
    (h : ∀ t, Covered t (Trim.table t).flatten) :
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ G := by
  by_cases alt : Zig.Alternates G M
  · exact S.alternating alt odd (goodCopy a)
  have tile (u : Tiling G) : ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ G := by
    obtain ⟨I,fi,p,m⟩ := u
    exact Wheel22.partition22 (a 0) (fun v => (S.hd v).ge) p m S.hg odd
  obtain ⟨c,g,p,q⟩ := twoFree S alt
  by_cases away : Away M c
  · exact tile (Away.tiling S g away)
  obtain ⟨x,hx⟩ := Frame.onto S (c 0)
  obtain ⟨t,f,U,ma⟩ := Frame.make S C (c 0)
  by_cases rep : ∃ e, Closed f (Frame.rev S) (List.replicate 22 1,e)
  · obtain ⟨e,z⟩ := rep
    exact tile (U.repeat_tiling S x ma z)
  have fiber : Fiber (Frame.rev S) Frame.root := by
    intro v w e
    by_cases r : v=w
    · exact ⟨false,r⟩
    exact ⟨true,Frame.fiber S e r⟩
  obtain ⟨w,A,l⟩ := U.sparse S.hd S.hg ma g x hx p q away
  by_contra deny
  have no (k : ℕ) (hk : 2 ≤ k) : ¬ cycleGraph (2^k) ⊑ G := fun e => deny ⟨k,hk,e⟩
  obtain ⟨z,mem,r⟩ := Trim.reduce U x S.hg (no 5 (by decide)) A l (checked t)
  exact h t G _ _ _ x U fiber S.hd S.hg odd no (not_exists.mp rep) z mem r

end TwentyTwo.Framed
#print axioms TwentyTwo.Framed.coupled_reduction
