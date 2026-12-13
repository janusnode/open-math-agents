import Channels22
/-!
# All possible far contacts after the chord tests

The two radial indices are independent. No reflection of the
central cycle is assumed. The final list has twenty-six entries.
-/
open SimpleGraph Function
open Fin.NatCast
namespace TwentyTwo
variable {V : Type} {G : SimpleGraph V} {a : Ring V} {B : Fin 22 → Ring V}
variable {i p q : Fin 22} {u : Bool} {t : ℕ}

def Candidate (i p q : Fin 22) (u : Bool) (t : ℕ) : Prop :=
  (i=6 ∧ p=8 ∧ q=10 ∧ u=false ∧ t=1) ∨
  (i=6 ∧ p=8 ∧ q=10 ∧ u=false ∧ t=2) ∨
  (i=6 ∧ p=9 ∧ q=11 ∧ u=false ∧ t=1) ∨
  (i=6 ∧ p=10 ∧ q=12 ∧ u=true ∧ t=1) ∨
  (i=6 ∧ p=11 ∧ q=7 ∧ u=false ∧ t=1) ∨
  (i=6 ∧ p=11 ∧ q=7 ∧ u=false ∧ t=2) ∨
  (i=6 ∧ p=11 ∧ q=11 ∧ u=true ∧ t=1) ∨
  (i=6 ∧ p=12 ∧ q=8 ∧ u=false ∧ t=1) ∨
  (i=6 ∧ p=12 ∧ q=10 ∧ u=true ∧ t=1) ∨
  (i=8 ∧ p=9 ∧ q=7 ∧ u=false ∧ t=1) ∨
  (i=8 ∧ p=9 ∧ q=7 ∧ u=false ∧ t=2) ∨
  (i=8 ∧ p=10 ∧ q=6 ∧ u=false ∧ t=1) ∨
  (i=8 ∧ p=10 ∧ q=6 ∧ u=false ∧ t=2) ∨
  (i=8 ∧ p=11 ∧ q=9 ∧ u=false ∧ t=2) ∨
  (i=8 ∧ p=11 ∧ q=11 ∧ u=true ∧ t=1) ∨
  (i=8 ∧ p=12 ∧ q=8 ∧ u=false ∧ t=2) ∨
  (i=8 ∧ p=12 ∧ q=10 ∧ u=false ∧ t=1) ∨
  (i=8 ∧ p=13 ∧ q=9 ∧ u=false ∧ t=1) ∨
  (i=10 ∧ p=6 ∧ q=10 ∧ u=false ∧ t=3) ∨
  (i=10 ∧ p=7 ∧ q=11 ∧ u=false ∧ t=2) ∨
  (i=10 ∧ p=7 ∧ q=11 ∧ u=false ∧ t=3) ∨
  (i=10 ∧ p=9 ∧ q=7 ∧ u=false ∧ t=3) ∨
  (i=10 ∧ p=9 ∧ q=13 ∧ u=true ∧ t=1) ∨
  (i=10 ∧ p=10 ∧ q=8 ∧ u=false ∧ t=2) ∨
  (i=10 ∧ p=10 ∧ q=8 ∧ u=false ∧ t=3) ∨
  (i=10 ∧ p=13 ∧ q=9 ∧ u=true ∧ t=1)

set_option synthInstance.maxSize 16384 in
set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
private theorem classify : ∀ i : Fin 22, Far i → ∀ r : Fin 4, 1 ≤ r.val →
    ∀ p q : Fin 22, 1 ≤ p.val → p.val+r.val≤19 → 1 ≤ q.val → q.val+r.val≤19 →
    ∀ u : Bool, Restrictions i.val p.val q.val r.val u →
    (∀ j : Fin 4, j.val ≤ r.val → p+↑j.val≠(if u then 20-(q+↑j.val) else q+↑j.val)) →
    Candidate i p q u r.val := by
  unfold Far Restrictions Possible Candidate
  decide +kernel

variable [Fintype V] [DecidableRel G.Adj]

theorem Contact.candidate (z : Contact G B i p q u t) (H : Calm G) (h : Corona G a B)
    (hb : G.IsBipartite) (hi : Far i) (hl : 1 ≤ t) (ht : t ≤ 3) :
    Candidate i p q u t := by
  obtain ⟨hp,sp,hq,sq⟩ := z.bounds H h hi ht
  have w := z.limits H h hb hi hl ht
  apply classify i hi ⟨t,by omega⟩ hl p q hp sp hq sq u w
  intro j hj e
  apply h.samePos H hi (p+↑j.val)
  have f := z.eq H ht j.val hj
  cases u
  · exact f.trans (congrArg (B i) e.symm)
  · exact f.trans (congrArg (B i) e.symm)

end TwentyTwo
#print axioms TwentyTwo.Contact.candidate
