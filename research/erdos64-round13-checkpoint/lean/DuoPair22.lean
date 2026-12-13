import DuoHub22
import Star22
import ContactBounds22
import Contact22
import TwentyTwoScope

open SimpleGraph
open Fin.NatCast
namespace TwentyTwo.Star
variable {V : Type} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
variable {A B C : Ring V} {i j : Fin 22} {x y d e : ℕ}

theorem pair32 (hg : Girth G) (hd : ∀ x, G.degree x=3)
    (odd : ∀ n : ℕ, 1 ≤ n → ¬cycleGraph (2*n+1) ⊑ G) (no : ¬cycleGraph 32 ⊑ G)
    (hB : Petal G A i x B) (hC : Petal G A j y C)
    (ij : j = i+↑(x+d)) (width : x+y=17) (gaps : d+e=5) (dp : 0<d) (ep : 0<e) : False := by
  have far : ∀ r s, B r ≠ C s := by
    intro r s eq
    obtain ⟨p,q,t,u,h,_⟩ := hB.contact hC hg hd odd no ij (by omega) ⟨r,s,eq⟩
    obtain ⟨a,b,sa,_⟩ := h.slacks (by omega)
    have := sa.2.1
    omega
  have ji : i=j+↑(y+e) := by
    rw [ij,add_assoc,← Nat.cast_add,show x+d+(y+e)=22 by omega]
    simp
  have p := hB.detour hg ij (by omega)
  have q := hC.detour hg ji (by omega)
  have pq := p.glue q (Zone.apart hB.a ij (by omega) (fun u v h => (far u v h).elim))
  rw [show 22-x+d+(22-y+e)=32 by omega] at pq
  exact no (pq.ring (by decide))
end TwentyTwo.Star

namespace TwentyTwo.Double
open TwentyTwo.Star
variable {V : Type} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
  {a b c : Ring V} {f : Ring V → Bool} {k : Bool} {i : I} {x y d e : ℕ}

lemma Scene.petal (S : Scene G f k) (ga : Good G a) (gb : Good G b)
    (h : Hit (rot (bits f a) i) (bits f b) x) :
    ∃ B, Petal G a i x B := by
  rw [← bits_rot] at h
  obtain ⟨B,P,_,fwd⟩ := S.hubPath (ga.atIndex i) gb h
  refine ⟨B,ga,P.gb,h.size.1,h.size.2,?_,?_,?_⟩
  · intro r hr
    simpa [atIndex,add_comm] using (fwd r hr).symm
  · simpa [atIndex,sub_eq_neg_add,show (-1:I)=21 by decide] using P.before.symm
  · simpa [atIndex,add_comm,add_left_comm,add_assoc] using P.after.symm

def sample (k : Bool) (w v : W) (i : ℕ) :=
  turn k (if i < 44 then w else v) (i%44)

def pairCheck (k : Bool) (w v : W) (z : ℕ) : Bool :=
  let p := sample k w v (z%88)
  let q := sample k w v (z/88%88)
  let r := sample k w v (z/7744%88)
  let x := z/681472%12
  let d := z/8177664%5
  decide (0 < d ∧ 5 > d ∧ x ≤ 17 ∧ Hit (rot p 0) q x ∧ Hit (rot p ↑(x+d)) r (17-x))

lemma Scene.sample (S : Scene G f k) (ga : Good G a) (gb : Good G b) (i : ℕ) :
    ∃ c, Good G c ∧ bits f c = sample k (bits f a) (bits f b) i := by
  unfold Double.sample
  split
  · exact S.realize ga _
  · exact S.realize gb _

lemma Scene.deny (S : Scene G f k) (ga : Good G a) (gb : Good G b)
    {z : ℕ} (ok : pairCheck k (bits f a) (bits f b) z) : False := by
  unfold pairCheck at ok
  obtain ⟨p,gp,ep⟩ := S.sample ga gb (z%88)
  obtain ⟨q,gq,eq⟩ := S.sample ga gb (z/88%88)
  obtain ⟨r,gr,er⟩ := S.sample ga gb (z/7744%88)
  dsimp only at ok
  rw [← ep,← eq,← er] at ok
  obtain ⟨lo,hi,hx,h1,h2⟩ := of_decide_eq_true ok
  obtain ⟨B,P⟩ := S.petal gp gq h1
  obtain ⟨C,Q⟩ := S.petal gp gr h2
  exact TwentyTwo.Star.pair32 S.tiny.hg S.degree (TwentyTwo.Scope.odd_free S.bip) S.no32 P Q
    (d:=z/8177664%5) (e:=5-z/8177664%5) (by rw [zero_add]) (by omega) (by omega) lo (by omega)

end TwentyTwo.Double
