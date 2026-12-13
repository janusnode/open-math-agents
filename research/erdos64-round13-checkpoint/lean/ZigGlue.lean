import ZigForm
open SimpleGraph Function Finset
open Fin.NatCast
namespace TwentyTwo.Zig
open ZigRoute
variable {V : Type} {G : SimpleGraph V} {M : V → V} {L : Layout} {f : ℕ → Ring V}

/-- A short circuit, a nonalternating circuit of length 22, or a
power-of-two circuit is enough. -/
def Target (n : ℕ) (d e : Bool) : Prop :=
  n<22 ∨ (n=22 ∧ d≠e) ∨ ∃ k : ℕ, 2 ≤ k ∧ n=2^k

def Power (G : SimpleGraph V) := ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ G

def Layout.form (L : Layout) (D : ℕ → Bool) (i : ℕ) : Form :=
  ⟨L.dist i,L.width i,L.width (L.next i),D i,D (L.next i),(L.sep i).1,(L.sep i).2⟩

def Layout.total (L : Layout) (D : ℕ → Bool) :=
  ∑ i ∈ range (L.m+2), (L.form D i).len

namespace Necklace

variable (H : Necklace G M L f) (D : ℕ → Bool)

def path (H : Necklace G M L f) (D : ℕ → Bool) (i : ℕ) :=
  (L.form D i).route (H.face i).good

lemma touch (i : ℕ) (hi : i ≤ L.m+1) :
    (H.path D i).last = (H.path D (L.next i)).v 0 :=
  Form.joined (A:=L.form D i) (B:=L.form D (L.next i)) (H.link i hi) rfl rfl _ _

lemma disjoint (i : ℕ) (hi : i ≤ L.m+1) (x : V) (hx : (H.path D i).sees x) :
    ¬ (H.path D (L.next i)).sees x :=
  Form.separate (A:=L.form D i) (B:=L.form D (L.next i)) (H.link i hi) rfl rfl _ _ x hx

lemma apart (i j : ℕ) (hij : i < j) (hj : j ≤ L.m+1) (x : V)
    (hx : (H.path D i).sees x) (hy : (H.path D j).sees x) : False := by
  by_cases e : j=i+1
  · have u : L.next i=j := by rw [Layout.next,if_neg (by omega),e]
    exact H.disjoint D i (by omega) x hx (u.symm ▸ hy)
  by_cases b : j ≤ i+L.m
  · exact H.far i j (by omega) hj b ⟨x,
      (L.form D i).inside (H.face i).good hx,(L.form D j).inside (H.face j).good hy⟩
  have u : L.next j=i := by rw [Layout.next,if_pos (by omega)];omega
  exact H.disjoint D j hj x hy (u.symm ▸ hx)

include H
lemma result [Fintype V] [DecidableRel G.Adj] (S : Rules G M)
    (t : Target (L.total D) (D 0) (D (L.m+1))) : Power G := by
  obtain ⟨P,hn,hs,hi,he,hj,_⟩ := join_routes (H.path D) (L.m+1)
    (fun i lt => by
      have u := H.touch D i lt.le
      rwa [show L.next i = i+1 from if_neg lt.ne] at u)
    (H.apart D)
  have join : (H.path D (L.m+1)).last = (H.path D 0).v 0 := by
    have u := H.touch D (L.m+1) le_rfl
    rwa [show L.next (L.m+1) = 0 from if_pos rfl] at u
  have close : P.last=P.v 0 := he.trans (join.trans hs.symm)
  change P.n=L.total D at hn
  have lo : 3 ≤ P.n := by
    have k := L.pos
    rw [hn,Layout.total]
    calc
      3 ≤ L.m+2 := by omega
      _ = ∑ _i ∈ range (L.m+2), 1 := by simp
      _ ≤ _ := sum_le_sum (fun i _ => (L.form D i).bounds.1)
  have cyc := P.cycle close lo
  rw [← hn] at t
  rcases t with lt|⟨eq,sw⟩|⟨k,hk,eq⟩
  · exact (S.hg _ lo lt cyc).elim
  · obtain ⟨c,hc,hr,h0,h1,h21,_⟩ := P.wrap close eq (by decide)
    have hg : Good G c := ⟨hc,hr⟩
    have leave : c 1 ≠ M (c 0) := by
      rw [h1,h0,hi,hs]
      exact (L.form D 0).leave S (H.face 0)
    have arrive : c 21 ≠ M (c 0) := by
      change c ⟨22-1,by decide⟩ ≠ M (c 0)
      rw [h21,hj,h0,← close,he]
      apply (L.form D (L.m+1)).arrive S (H.face (L.m+1))
      change D (L.m+1) ≠ D (L.next (L.m+1))
      rw [show L.next (L.m+1)=0 from if_pos rfl]
      exact sw.symm
    have h : c 0 = M (c 21) := (S.alt c hg 21).mpr leave
    exact (arrive (by rw [h,S.inv])).elim
  · exact ⟨k,hk,eq ▸ cyc⟩

end Necklace
end TwentyTwo.Zig
