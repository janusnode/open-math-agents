import G22PathWord

open SimpleGraph
open Fin.NatCast
namespace TwentyTwo.Labels
open TwentyTwo.Star
variable {V : Type} {G : SimpleGraph V} {A B C : Ring V} {d : Bool}
  {f : Letter → V → V} {l m n : Line} {i j : Index} {x y g : ℕ}

/-- A list entry consists of a key for the proposed contact and a
four-step product instruction for its implied relator. -/
def instruction (p q t : ℕ) (u : Bool) : List ℕ → ℕ
  | [] => 0
  | z::zs =>
    if z%16384 = (if u then 1 else 0) + 2*(p + 22*(q+22*t)) then z/16384
    else instruction p q t u zs

def kill (d : Bool) (l m n : Line) (i : Index) (x g : ℕ) (zs : List ℕ) : Query :=
  fun p q t u => noMatch d m n x p q t u ||
    bad d (sweepMore d (letters l) (contactWord d l m n i x g p q t u)
      (instruction p q t u zs))

abbrev Plan := Bool × List ℕ

def safe (d : Bool) (l m n : Line) (i j : Index) (x y g : ℕ) (pl : Plan) : Bool :=
  if pl.1 then testContacts y x (22-x-y-g) (kill d l n m j y (22-x-y-g) pl.2)
  else testContacts x y g (kill d l m n i x g pl.2)

variable [Fintype V] [DecidableRel G.Adj]

theorem Face.deny (M : Face G d f B m) (N : Face G d f C n) (H : Face G d f A l)
    (P : Petal G A i x B) (Q : Petal G A j y C) (hg : Girth G)
    (hd : ∀ v, G.degree v = 3) (odd : ∀ a : ℕ, 1 ≤ a → ¬cycleGraph (2*a+1) ⊑ G)
    (no32 : ¬cycleGraph 32 ⊑ G) (gap : j=i+↑(x+g)) (sep : 0<g ∧ x+y+g<22)
    {zs : List ℕ} (ok : testContacts x y g (kill d l m n i x g zs) = true) :
    ∀ v w, B v ≠ C w := by
  intro v w e
  obtain ⟨p,q,t,u,hp,hc⟩ := P.contact Q hg hd odd no32 gap sep ⟨v,w,e⟩
  have yes := hp.checked sep.2 ok
  simp only [kill,(M.matching N hc).rejected,Bool.false_or] at yes
  exact no_bad H.U.inj H.U.adj H.U.inv hg no32 (A 0)
    (H.closed.products H.U.inv (M.contactWord N H P Q gap hc) _) yes

theorem Face.safe (M : Face G d f B m) (N : Face G d f C n) (H : Face G d f A l)
    (P : Petal G A i x B) (Q : Petal G A j y C) (hg : Girth G)
    (hd : ∀ v, G.degree v = 3) (odd : ∀ a : ℕ, 1 ≤ a → ¬cycleGraph (2*a+1) ⊑ G)
    (no32 : ¬cycleGraph 32 ⊑ G) (gap : j=i+↑(x+g)) (sep : 0<g ∧ x+y+g<22)
    {pl : Plan} (ok : safe d l m n i j x y g pl = true) : ∀ v w, B v ≠ C w := by
  unfold Labels.safe at ok
  split at ok
  · have rev : i=j+↑(y+(22-x-y-g)) := by
      rw [gap,add_assoc,← Nat.cast_add, show x+g+(y+(22-x-y-g))=22 by omega]
      simp
    exact fun v w e => N.deny M H Q P hg hd odd no32 rev (by omega) ok w v e.symm
  · exact M.deny N H P Q hg hd odd no32 gap sep ok
end TwentyTwo.Labels
