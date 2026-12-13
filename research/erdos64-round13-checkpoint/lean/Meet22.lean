import Corona22
import Chord22
/-!
# Where a contact of two ears may occur

Ears whose base intervals are separated by two edges are disjoint.
Translation therefore forbids equality at the same radial position
in two ears spaced six, eight, or ten steps apart.
-/
open SimpleGraph Function
open Fin.NatCast
namespace TwentyTwo
variable {V : Type} {G : SimpleGraph V} {a b : Ring V} {B : Fin 22 → Ring V}
variable {i j s r : Fin 22}

lemma Ear.hub (h : Ear G a i b) (ga : Good G a) :
    Hub G (atIndex a i) (atIndex b 20) 2 := by
  refine ⟨ga.atIndex _,h.good.atIndex _,?_,?_,?_,?_⟩
  · simpa [atIndex] using h.l.symm
  · simpa [atIndex,add_comm] using h.r.symm
  · simpa [atIndex,sub_eq_neg_add,show -(1:Fin 22)=21 by decide] using h.bot.symm
  · simpa [atIndex,add_comm] using h.top.symm

lemma Ear.on (h : Ear G a i b) (ga : Good G a) (hg : Girth G)
    (e : b r=a j) : (r=0 ∧ j=i+2) ∨ (r=20 ∧ j=i) ∨ (r=21 ∧ j=i+1) := by
  have z := (h.hub ga).symm.only hg (by decide) (by decide)
    (i:=r-20) (j:=j-i) (by simpa [atIndex] using e)
  rcases (by decide : ∀ r : Fin 22, (r-20).val ≤ 2 → r=0 ∨ r=20 ∨ r=21) r z
      with rfl|rfl|rfl
  · exact .inl ⟨rfl,ga.inj (e.symm.trans h.r)⟩
  · exact .inr (.inl ⟨rfl,ga.inj (e.symm.trans h.l)⟩)
  · exact .inr (.inr ⟨rfl,ga.inj (e.symm.trans h.m)⟩)

def Far (i : Fin 22) : Prop := i=6 ∨ i=8 ∨ i=10

variable [Fintype V] [DecidableRel G.Adj]

lemma Corona.near (h : Corona G a B) (H : Calm G) (r s : Fin 22) :
    B 0 r≠B 4 s := by
  let m := h.atPos 0
  let n := h.atPos 4
  let c := atIndex (B 4) 20
  have gc : Good G c := n.good.atIndex 20
  have p : Span G (B 0 0) (a 3) (a 3) (c 0) 2 := by
    change Span G (B 0 0) (a 3) (a 3) (B 4 20) 2
    rw [m.r,n.l]
    exact h.base.span 2 (by decide)
  have z := H.sparse.apart H.hd m.good gc p (by decide) m.top.symm (by rw [m.m]; exact h.base.inj.ne (by decide))
    (by change a 3≠B 4 21;rw [n.m]; exact h.base.inj.ne (by decide)) n.bot.symm
  intro e
  exact Set.disjoint_left.mp z ⟨r,rfl⟩ ⟨s-20,by simpa [c,atIndex] using e.symm⟩

lemma Corona.move (h : Corona G a B) (H : Calm G) (t : Fin 22) (ht : t.val%2=0)
    (e : B i r=B j s) : B (i+t) r=B (j+t) s := by
  obtain ⟨g,_,z⟩ := h.rotate H t ht
  rw [← z,← z,e]

lemma Corona.moveNe (h : Corona G a B) (H : Calm G) (t : Fin 22) (ht : t.val%2=0)
    (e : B i r≠B j s) : B (i+t) r≠B (j+t) s := by
  obtain ⟨g,_,z⟩ := h.rotate H t ht
  rw [← z,← z]
  exact g.injective.ne e

lemma Corona.samePos (h : Corona G a B) (H : Calm G) (hi : Far i) (r : Fin 22) :
    B 0 r≠B i r := by
  intro e
  have z (n : ℕ) : B 0 r=B (↑n*i) r := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ,add_mul,one_mul,add_comm]
      have ht : (↑n*i).val%2=0 := by
        rcases hi with rfl|rfl|rfl
        · exact (by decide : ∀ j : Fin 22, (j*6).val%2=0) _
        · exact (by decide : ∀ j : Fin 22, (j*8).val%2=0) _
        · exact (by decide : ∀ j : Fin 22, (j*10).val%2=0) _
      exact ih.trans (by simpa using h.move H (↑n*i) ht e)
  rcases hi with rfl|rfl|rfl
  · exact h.near H r r (z 8)
  · exact h.near H r r (z 6)
  · exact h.near H r r (z 7)

lemma Corona.bounds (h : Corona G a B) (H : Calm G) (hi : Far i)
    (e : B 0 r=B i s) : 1 ≤ r.val ∧ r.val ≤ 19 ∧ 1 ≤ s.val ∧ s.val ≤ 19 := by
  have z : r≠0 ∧ r≠20 ∧ r≠21 := by
    refine ⟨?_,?_,?_⟩
    · rintro rfl
      have u := (h.atPos i).on h.base H.hg (e.symm.trans (h.atPos 0).r)
      rcases hi with rfl|rfl|rfl <;> norm_num at u <;> omega
    · rintro rfl
      have u := (h.atPos i).on h.base H.hg (e.symm.trans (h.atPos 0).l)
      rcases hi with rfl|rfl|rfl <;> norm_num at u <;> omega
    · rintro rfl
      have u := (h.atPos i).on h.base H.hg (e.symm.trans (h.atPos 0).m)
      rcases hi with rfl|rfl|rfl <;> norm_num at u <;> omega
  have w : s≠0 ∧ s≠20 ∧ s≠21 := by
    refine ⟨?_,?_,?_⟩
    · rintro rfl
      have u := (h.atPos 0).on h.base H.hg (e.trans (h.atPos i).r)
      tauto
    · rintro rfl
      have u := (h.atPos 0).on h.base H.hg (e.trans (h.atPos i).l)
      tauto
    · rintro rfl
      have u := (h.atPos 0).on h.base H.hg (e.trans (h.atPos i).m)
      tauto
  omega

end TwentyTwo
#print axioms TwentyTwo.Corona.bounds
