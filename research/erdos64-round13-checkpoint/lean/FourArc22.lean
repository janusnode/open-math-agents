import Rim22
/-!
# Erdős 64 for four-arc-transitive cubic bipartite graphs of girth 22

If any two distinct shortest cycles share four consecutive edges, the
multiple-completion theorem gives length 32 or 64. Otherwise, in the
absence of a 32-cycle, the seven-ear construction gives length 128.
-/
open SimpleGraph Function
open Fin.NatCast
namespace TwentyTwo
variable {V : Type} {G : SimpleGraph V} {a : Ring V} {B : Fin 22 → Ring V}
variable {i j r s : Fin 22} [Fintype V] [DecidableRel G.Adj]

structure Joins (G : SimpleGraph V) (B : Fin 22 → Ring V) (t : ℕ) : Prop where
  pos : 1≤t
  small : t≤10
  edge : ∀ i : Fin 22, i.val%2=0 → Hub G (B i) (mirror (B (i+2))) t

lemma Corona.joins (h : Corona G a B) (H : Calm G) (T : Corners G a) : Joins G B 2 := by
  refine ⟨by decide,by decide,fun i hi => ?_⟩
  obtain ⟨_,q,z⟩ := h.touch H T i hi
  have e : B i 0=B (i+2) 20 := (h.atPos i).r.trans (h.atPos (i+2)).l.symm
  have l : B i 21≠B (i+2) 21 := by
    rw [(h.atPos i).m,(h.atPos (i+2)).m]
    exact h.base.inj.ne ((by decide : ∀ i : Fin 22, i+1≠i+2+1) i)
  exact ⟨(h.atPos i).good,(h.atPos (i+2)).good.mirror,e,q,l,z⟩

variable {t : ℕ}
lemma Joins.touched (T : Joins G B t) (H : Calm G)
    (i : Fin 22) (hi : i.val%2=0) (hr : t<r.val) (s : Fin 22) : B i r ≠ B (i+2) s := by
  intro w
  have v := (T.edge i hi).only H.hg T.pos T.small (i:=r) (j:=20-s) (by simpa [mirror] using w)
  omega

lemma Corona.away (h : Corona G a B) (H : Calm G) (hb : G.IsBipartite)
    (hi : i.val%2=0) (he : Rim.away (j-i)) (r s : Fin 22) : B i r≠B j s := by
  intro w
  have m := h.move H (-i) ((by decide : ∀ i : Fin 22, i.val%2=0 → (-i).val%2=0) i hi) w
  rw [add_neg_cancel,← sub_eq_add_neg] at m
  rcases he with k|k
  · rw [k] at m
    exact h.near H r s m
  exact h.far H hb k r s m

lemma Corona.off (h : Corona G a B) (H : Calm G) (he : Rim.off (i,r) s) :
    B i r ≠ a s := by
  intro w
  have z := (h.atPos i).on h.base H.hg w
  change (1≤r.val ∧ r.val≤19) ∨ (r=20 ∧ i≠s) at he
  rcases z with ⟨rfl,_⟩|⟨rfl,rfl⟩|⟨rfl,_⟩ <;> omega

namespace Rim
def visit (a : Ring V) (B : Fin 22 → Ring V) (x : Addr) : V :=
  if x.1=21 then a x.2 else B x.1 x.2

omit [Fintype V] [DecidableRel G.Adj] in
lemma next_ok (h : Corona G a B) (T : Joins G B t) {x y : Addr}
    (ex : x.1≠21 → x.1.val%2=0) (e : next t x y) : G.Adj (visit a B x) (visit a B y) := by
  obtain ⟨i,r⟩ := x
  obtain ⟨j,s⟩ := y
  simp only [next] at e
  simp only [visit]
  split_ifs at * with hi hj
  · rw [e]
    exact h.base.step r
  · obtain ⟨rfl,rfl⟩ := e
    rw [(h.atPos _).l]
    exact h.base.step r
  · obtain ⟨rfl,rfl⟩ := e
    exact (h.atPos _).rightAdj.symm
  · rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl,rfl⟩
    · exact ((h.atPos _).good.step s).symm
    have e : B i ↑t=B (i+2) (20-↑t) := (T.edge i (ex hi)).he
    rw [← e]
    exact ((h.atPos _).good.step ↑t).symm

lemma sep_ok (h : Corona G a B) (H : Calm G) (T : Joins G B t) (hb : G.IsBipartite)
    {x y : Addr} (ex : x.1≠21 → x.1.val%2=0) (ey : y.1≠21 → y.1.val%2=0)
    (e : separate t x y) : visit a B x≠visit a B y := by
  obtain ⟨i,r⟩ := x
  obtain ⟨j,s⟩ := y
  simp only [separate] at e
  simp only [visit]
  by_cases eq : i=j
  · subst j
    simp only [if_true] at e
    split
    · exact h.base.inj.ne e
    · exact (h.atPos _).good.inj.ne e
  rw [if_neg eq] at e
  by_cases hi : i=21
  · rw [if_pos hi] at e
    rw [if_pos hi,if_neg (show j≠21 from fun v => eq (hi.trans v.symm))]
    exact (h.off H e).symm
  rw [if_neg hi] at e
  rw [if_neg hi]
  by_cases hj : j=21
  · rw [if_pos hj] at e
    rw [if_pos hj]
    exact h.off H e
  rw [if_neg hj] at e
  rw [if_neg hj]
  rcases e with e|e|⟨rfl,w⟩|⟨rfl,w⟩
  · exact h.away H hb (ex hi) e r s
  · exact (h.away H hb (ey hj) e s r).symm
  · exact T.touched H _ (ex hi) w _
  · exact (T.touched H _ (ey hj) w _).symm

end Rim

theorem Corona.rim (h : Corona G a B) (H : Calm G) (T : Joins G B t) (hb : G.IsBipartite)
    {p : Fin 128 → Rim.Addr} (S : Rim.Schedule p t) : cycleGraph 128 ⊑ G := by
  apply makeCycle (fun i => Rim.visit a B (p i))
  · intro i j e
    by_contra ne
    exact Rim.sep_ok h H T hb (S.evenSite _) (S.evenSite _) (S.apart i j ne) e
  · exact fun i => Rim.next_ok h T (S.evenSite _) (S.consecutive i)

theorem Corona.cycle (h : Corona G a B) (H : Calm G) (T : Corners G a) (hb : G.IsBipartite) :
    cycleGraph 128 ⊑ G := h.rim H (h.joins H T) hb Rim.schedule

theorem FourArc.dyadic (T : FourArc G) (hd : ∀ v, G.degree v=3)
    (hg : Girth G) (hb : G.IsBipartite) (c : cycleGraph 22 ⊑ G) :
    cycleGraph 32 ⊑ G ∨ cycleGraph 64 ⊑ G ∨ cycleGraph 128 ⊑ G := by
  by_cases h32 : cycleGraph 32 ⊑ G
  · exact .inl h32
  have odd := Scope.odd_free hb 11 (by decide)
  right
  by_cases h4 : Unique4 G
  · have H : Calm G := ⟨hd,hg,odd,h32,(T.tetra.axes h4).spins,h4⟩
    obtain ⟨f⟩ := c
    obtain ⟨B,h⟩ := (show AllEars G from T.ears hd).corona (goodCopy f)
    exact .inr (h.cycle H (H.corners T h.base) hb)
  exact .inl ((T.tetra.multiple hd hg odd h4).resolve_left h32)

theorem FourArc.bipartite (T : FourArc G) (hd : ∀ v, G.degree v=3)
    (hg : G.girth=22) (hb : G.IsBipartite) :
    ∃ (k : ℕ) (v : V) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length=2^k := by
  obtain ⟨l,c⟩ := Scope.exact_girth.mp hg
  apply Scope.as_walk
  rcases T.dyadic hd l hb c with h|h|h
  · exact ⟨5,by decide,h⟩
  · exact ⟨6,by decide,h⟩
  · exact ⟨7,by decide,h⟩

end TwentyTwo
#print axioms TwentyTwo.FourArc.dyadic
#print axioms TwentyTwo.FourArc.bipartite
