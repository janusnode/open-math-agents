import Candidates22
/-!
# Ruling out the twenty-six contact patterns by translation

Each pattern and one or two translates give a nonbacktracking route
to the base. Closing around the base gives a forbidden short circuit or length 32.
-/
open SimpleGraph Function
open Fin.NatCast
namespace TwentyTwo
variable {V : Type} {G : SimpleGraph V} {a : Ring V} {B : Fin 22 → Ring V}
variable {i j k p q : Fin 22} {u : Bool} {t n m : ℕ} {v w x y b c : V}

lemma Approach.across (p : Approach G a i v x n) (q : Span G y w b c m)
    (e : x=y) (ne : v≠w) : Approach G a i b c (n+m) := by
  obtain ⟨s,h,s1⟩ := p
  subst y
  exact ⟨s,h,s1.append q ne⟩

variable [Fintype V] [DecidableRel G.Adj]

private lemma route0 (H : Calm G) (h : Corona G a B) (hb : G.IsBipartite)
    (z : Contact G B 6 8 10 false 1) : False := by
  have e0 : B 0 8=B 6 10 := z.eq H (by decide) 0 (by decide)
  have n0 : B 0 7≠B 6 9 := Hub.before z
  have m0 := ((h.atPos 0).ends.first 8 (by decide)).across ((h.atPos 6).good.span 8 (by decide : 0<2)).reverse
    e0 n0
  have e1 : B 0 8=B 6 10 := z.eq H (by decide) 0 (by decide)
  have n1 : B 0 9≠B 6 9 := by
    have u : B 0 9=B 6 11 := z.eq H (by decide) 1 (by decide)
    rw [u]
    exact (h.atPos 6).good.inj.ne (by decide)
  have x := m0.join ((h.atPos 12).ends.first 10 (by decide))
    (h.move H 6 (by decide) e1) (h.moveNe H 6 (by decide) n1)
  exact (x.close H h.base hb (by decide : 0<12) (by decide)).2.1 (by decide)

private lemma route1 (H : Calm G) (h : Corona G a B) (hb : G.IsBipartite)
    (z : Contact G B 6 8 10 false 2) : False := by
  have e0 : B 0 8=B 6 10 := z.eq H (by decide) 0 (by decide)
  have n0 : B 0 7≠B 6 9 := Hub.before z
  have m0 := ((h.atPos 0).ends.first 8 (by decide)).across ((h.atPos 6).good.span 8 (by decide : 0<2)).reverse
    e0 n0
  have e1 : B 0 8=B 6 10 := z.eq H (by decide) 0 (by decide)
  have n1 : B 0 9≠B 6 9 := by
    have u : B 0 9=B 6 11 := z.eq H (by decide) 1 (by decide)
    rw [u]
    exact (h.atPos 6).good.inj.ne (by decide)
  have x := m0.join ((h.atPos 12).ends.first 10 (by decide))
    (h.move H 6 (by decide) e1) (h.moveNe H 6 (by decide) n1)
  exact (x.close H h.base hb (by decide : 0<12) (by decide)).2.1 (by decide)

private lemma route2 (H : Calm G) (h : Corona G a B) (hb : G.IsBipartite)
    (z : Contact G B 6 9 11 false 1) : False := by
  have e0 : B 0 9=B 6 11 := z.eq H (by decide) 0 (by decide)
  have n0 : B 0 8≠B 6 10 := Hub.before z
  have m0 := ((h.atPos 0).ends.first 9 (by decide)).across ((h.atPos 6).good.span 9 (by decide : 0<2)).reverse
    e0 n0
  have e1 : B 0 9=B 6 11 := z.eq H (by decide) 0 (by decide)
  have n1 : B 0 10≠B 6 10 := by
    have u : B 0 10=B 6 12 := z.eq H (by decide) 1 (by decide)
    rw [u]
    exact (h.atPos 6).good.inj.ne (by decide)
  have x := m0.join ((h.atPos 12).ends.first 11 (by decide))
    (h.move H 6 (by decide) e1) (h.moveNe H 6 (by decide) n1)
  exact (x.reverse.close H h.base hb (by decide : 0<10) (by decide)).2.1 (by decide)

private lemma route3 (H : Calm G) (h : Corona G a B) (hb : G.IsBipartite)
    (z : Contact G B 6 10 12 true 1) : False := by
  have e0 : B 0 10=B 6 8 := z.eq H (by decide) 0 (by decide)
  have n0 : B 0 9≠B 6 9 := h.samePos H (by unfold Far;decide) 9
  have m0 := ((h.atPos 0).ends.first 10 (by decide)).across ((h.atPos 6).good.span 8 (by decide : 0<2))
    e0 n0
  have e1 : B 0 10=B 6 8 := z.eq H (by decide) 0 (by decide)
  have n1 : B 0 9≠B 6 7 := by
    have u : B 0 11=B 6 7 := z.eq H (by decide) 1 (by decide)
    rw [← u]
    exact (h.atPos 0).good.inj.ne (by decide)
  have x := m0.join ((h.atPos 12).ends.first 8 (by decide))
    (h.move H 6 (by decide) e1) (h.moveNe H 6 (by decide) n1)
  exact (x.close H h.base hb (by decide : 0<12) (by decide)).2.1 (by decide)

private lemma route4 (H : Calm G) (h : Corona G a B) (hb : G.IsBipartite)
    (z : Contact G B 6 11 7 false 1) : False := by
  have e0 : B 0 11=B 6 7 := z.eq H (by decide) 0 (by decide)
  have n0 : B 0 10≠B 6 8 := by
    have u : B 0 12=B 6 8 := z.eq H (by decide) 1 (by decide)
    rw [← u]
    exact (h.atPos 0).good.inj.ne (by decide)
  have m0 := ((h.atPos 0).ends.first 11 (by decide)).across ((h.atPos 6).good.span 7 (by decide : 0<4))
    e0 n0
  have e1 : B 0 11=B 6 7 := z.eq H (by decide) 0 (by decide)
  have n1 : B 0 10≠B 6 6 := Hub.before z
  have x := m0.join ((h.atPos 12).ends.first 7 (by decide))
    (h.move H 6 (by decide) e1) (h.moveNe H 6 (by decide) n1)
  exact (x.reverse.close H h.base hb (by decide : 0<10) (by decide)).2.1 (by decide)

private lemma route5 (H : Calm G) (h : Corona G a B) (hb : G.IsBipartite)
    (z : Contact G B 6 11 7 false 2) : False := by
  have e0 : B 0 11=B 6 7 := z.eq H (by decide) 0 (by decide)
  have n0 : B 0 10≠B 6 8 := by
    have u : B 0 12=B 6 8 := z.eq H (by decide) 1 (by decide)
    rw [← u]
    exact (h.atPos 0).good.inj.ne (by decide)
  have m0 := ((h.atPos 0).ends.first 11 (by decide)).across ((h.atPos 6).good.span 7 (by decide : 0<4))
    e0 n0
  have e1 : B 0 11=B 6 7 := z.eq H (by decide) 0 (by decide)
  have n1 : B 0 10≠B 6 6 := Hub.before z
  have x := m0.join ((h.atPos 12).ends.first 7 (by decide))
    (h.move H 6 (by decide) e1) (h.moveNe H 6 (by decide) n1)
  exact (x.reverse.close H h.base hb (by decide : 0<10) (by decide)).2.1 (by decide)

private lemma route6 (H : Calm G) (h : Corona G a B) (hb : G.IsBipartite)
    (z : Contact G B 6 11 11 true 1) : False := by
  have e0 : B 0 11=B 6 9 := z.eq H (by decide) 0 (by decide)
  have n0 : B 0 10≠B 6 10 := h.samePos H (by unfold Far;decide) 10
  have m0 := ((h.atPos 0).ends.first 11 (by decide)).across ((h.atPos 6).good.span 9 (by decide : 0<2))
    e0 n0
  have e1 : B 0 11=B 6 9 := z.eq H (by decide) 0 (by decide)
  have n1 : B 0 10≠B 6 8 := by
    have u : B 0 12=B 6 8 := z.eq H (by decide) 1 (by decide)
    rw [← u]
    exact (h.atPos 0).good.inj.ne (by decide)
  have x := m0.join ((h.atPos 12).ends.first 9 (by decide))
    (h.move H 6 (by decide) e1) (h.moveNe H 6 (by decide) n1)
  exact (x.reverse.close H h.base hb (by decide : 0<10) (by decide)).2.1 (by decide)

private lemma route7 (H : Calm G) (h : Corona G a B) (hb : G.IsBipartite)
    (z : Contact G B 6 12 8 false 1) : False := by
  have e0 : B 0 12=B 6 8 := z.eq H (by decide) 0 (by decide)
  have n0 : B 0 11≠B 6 7 := Hub.before z
  have m0 := ((h.atPos 0).ends.first 8 (by decide)).across ((h.atPos 16).good.span 9 (by decide : 0<3)).reverse
    (h.move H 16 (by decide) e0.symm) (h.moveNe H 16 (by decide) n0.symm)
  have e1 : B 0 13=B 6 9 := z.eq H (by decide) 1 (by decide)
  have n1 : B 0 14≠B 6 10 := Hub.after z
  have x := m0.join ((h.atPos 10).ends.last 13 (by decide))
    (h.move H 10 (by decide) e1.symm) (h.moveNe H 10 (by decide) n1.symm)
  exact (x.reverse.close H h.base hb (by decide : 0<14) (by decide)).2.1 (by decide)

private lemma route8 (H : Calm G) (h : Corona G a B) (hb : G.IsBipartite)
    (z : Contact G B 6 12 10 true 1) : False := by
  have e0 : B 0 12=B 6 10 := z.eq H (by decide) 0 (by decide)
  have n0 : B 0 13≠B 6 11 := by
    have u : B 0 13=B 6 9 := z.eq H (by decide) 1 (by decide)
    rw [u]
    exact (h.atPos 6).good.inj.ne (by decide)
  have m0 := ((h.atPos 0).ends.last 12 (by decide)).across ((h.atPos 6).good.span 10 (by decide : 0<2))
    e0 n0
  have e1 : B 0 12=B 6 10 := z.eq H (by decide) 0 (by decide)
  have n1 : B 0 11≠B 6 11 := h.samePos H (by unfold Far;decide) 11
  have x := m0.join ((h.atPos 12).ends.last 10 (by decide))
    (h.move H 6 (by decide) e1) (h.moveNe H 6 (by decide) n1)
  exact (x.close H h.base hb (by decide : 0<12) (by decide)).2.1 (by decide)

private lemma route9 (H : Calm G) (h : Corona G a B) (hb : G.IsBipartite)
    (z : Contact G B 8 9 7 false 1) : False := by
  have e0 : B 0 9=B 8 7 := z.eq H (by decide) 0 (by decide)
  have n0 : B 0 8≠B 8 8 := by
    have u : B 0 10=B 8 8 := z.eq H (by decide) 1 (by decide)
    rw [← u]
    exact (h.atPos 0).good.inj.ne (by decide)
  have m0 := ((h.atPos 0).ends.first 9 (by decide)).across ((h.atPos 8).good.span 7 (by decide : 0<2))
    e0 n0
  have e1 : B 0 9=B 8 7 := z.eq H (by decide) 0 (by decide)
  have n1 : B 0 8≠B 8 8 := by
    have u : B 0 10=B 8 8 := z.eq H (by decide) 1 (by decide)
    rw [← u]
    exact (h.atPos 0).good.inj.ne (by decide)
  have x := m0.join ((h.atPos 16).ends.last 7 (by decide))
    (h.move H 8 (by decide) e1) (h.moveNe H 8 (by decide) n1)
  exact (x.reverse.close H h.base hb (by decide : 0<8) (by decide)).2.1 (by decide)

private lemma route10 (H : Calm G) (h : Corona G a B) (hb : G.IsBipartite)
    (z : Contact G B 8 9 7 false 2) : False := by
  have e0 : B 0 9=B 8 7 := z.eq H (by decide) 0 (by decide)
  have n0 : B 0 8≠B 8 8 := by
    have u : B 0 10=B 8 8 := z.eq H (by decide) 1 (by decide)
    rw [← u]
    exact (h.atPos 0).good.inj.ne (by decide)
  have m0 := ((h.atPos 0).ends.first 9 (by decide)).across ((h.atPos 8).good.span 7 (by decide : 0<2))
    e0 n0
  have e1 : B 0 9=B 8 7 := z.eq H (by decide) 0 (by decide)
  have n1 : B 0 8≠B 8 8 := by
    have u : B 0 10=B 8 8 := z.eq H (by decide) 1 (by decide)
    rw [← u]
    exact (h.atPos 0).good.inj.ne (by decide)
  have x := m0.join ((h.atPos 16).ends.last 7 (by decide))
    (h.move H 8 (by decide) e1) (h.moveNe H 8 (by decide) n1)
  exact (x.reverse.close H h.base hb (by decide : 0<8) (by decide)).2.1 (by decide)

private lemma route11 (H : Calm G) (h : Corona G a B) (hb : G.IsBipartite)
    (z : Contact G B 8 10 6 false 1) : False := by
  have e0 : B 0 11=B 8 7 := z.eq H (by decide) 1 (by decide)
  have n0 : B 0 12≠B 8 8 := Hub.after z
  have m0 := ((h.atPos 0).ends.last 11 (by decide)).across ((h.atPos 8).good.span 7 (by decide : 0<3))
    e0 n0
  have e1 : B 0 10=B 8 6 := z.eq H (by decide) 0 (by decide)
  have n1 : B 0 9≠B 8 7 := by
    have u : B 0 11=B 8 7 := z.eq H (by decide) 1 (by decide)
    rw [← u]
    exact (h.atPos 0).good.inj.ne (by decide)
  have x := m0.join ((h.atPos 16).ends.last 6 (by decide))
    (h.move H 8 (by decide) e1) (h.moveNe H 8 (by decide) n1)
  exact (x.reverse.close H h.base hb (by decide : 0<6) (by decide)).2.1 (by decide)

private lemma route12 (H : Calm G) (h : Corona G a B) (hb : G.IsBipartite)
    (z : Contact G B 8 10 6 false 2) : False := by
  have e0 : B 0 10=B 8 6 := z.eq H (by decide) 0 (by decide)
  have n0 : B 0 9≠B 8 5 := Hub.before z
  have m0 := ((h.atPos 0).ends.first 6 (by decide)).across ((h.atPos 14).good.span 8 (by decide : 0<2)).reverse
    (h.move H 14 (by decide) e0.symm) (h.moveNe H 14 (by decide) n0.symm)
  have e1 : B 0 12=B 8 8 := z.eq H (by decide) 2 (by decide)
  have n1 : B 0 13≠B 8 9 := Hub.after z
  have x := m0.join ((h.atPos 6).ends.last 12 (by decide))
    (h.move H 6 (by decide) e1.symm) (h.moveNe H 6 (by decide) n1.symm)
  exact (by decide : ¬22 ≤ 16+4) (x.close H h.base hb (by decide : 0<4) (by decide)).1

private lemma route13 (H : Calm G) (h : Corona G a B) (hb : G.IsBipartite)
    (z : Contact G B 8 11 9 false 2) : False := by
  have e0 : B 0 11=B 8 9 := z.eq H (by decide) 0 (by decide)
  have n0 : B 0 10≠B 8 10 := by
    have u : B 0 12=B 8 10 := z.eq H (by decide) 1 (by decide)
    rw [← u]
    exact (h.atPos 0).good.inj.ne (by decide)
  have m0 := ((h.atPos 0).ends.first 11 (by decide)).across ((h.atPos 8).good.span 9 (by decide : 0<2))
    e0 n0
  have e1 : B 0 11=B 8 9 := z.eq H (by decide) 0 (by decide)
  have n1 : B 0 10≠B 8 10 := by
    have u : B 0 12=B 8 10 := z.eq H (by decide) 1 (by decide)
    rw [← u]
    exact (h.atPos 0).good.inj.ne (by decide)
  have x := m0.join ((h.atPos 16).ends.last 9 (by decide))
    (h.move H 8 (by decide) e1) (h.moveNe H 8 (by decide) n1)
  exact (x.reverse.close H h.base hb (by decide : 0<8) (by decide)).2.1 (by decide)

private lemma route14 (H : Calm G) (h : Corona G a B) (hb : G.IsBipartite)
    (z : Contact G B 8 11 11 true 1) : False := by
  have e0 : B 0 11=B 8 9 := z.eq H (by decide) 0 (by decide)
  have n0 : B 0 10≠B 8 10 := h.samePos H (by unfold Far;decide) 10
  have m0 := ((h.atPos 0).ends.first 11 (by decide)).across ((h.atPos 8).good.span 9 (by decide : 0<2))
    e0 n0
  have e1 : B 0 11=B 8 9 := z.eq H (by decide) 0 (by decide)
  have n1 : B 0 10≠B 8 10 := h.samePos H (by unfold Far;decide) 10
  have x := m0.join ((h.atPos 16).ends.last 9 (by decide))
    (h.move H 8 (by decide) e1) (h.moveNe H 8 (by decide) n1)
  exact (x.reverse.close H h.base hb (by decide : 0<8) (by decide)).2.1 (by decide)

private lemma route15 (H : Calm G) (h : Corona G a B) (hb : G.IsBipartite)
    (z : Contact G B 8 12 8 false 2) : False := by
  have e0 : B 0 12=B 8 8 := z.eq H (by decide) 0 (by decide)
  have n0 : B 0 11≠B 8 7 := Hub.before z
  have m0 := ((h.atPos 0).ends.first 8 (by decide)).across ((h.atPos 14).good.span 10 (by decide : 0<2)).reverse
    (h.move H 14 (by decide) e0.symm) (h.moveNe H 14 (by decide) n0.symm)
  have e1 : B 0 14=B 8 10 := z.eq H (by decide) 2 (by decide)
  have n1 : B 0 15≠B 8 11 := Hub.after z
  have x := m0.join ((h.atPos 6).ends.last 14 (by decide))
    (h.move H 6 (by decide) e1.symm) (h.moveNe H 6 (by decide) n1.symm)
  exact (by decide : ¬22 ≤ 16+4) (x.close H h.base hb (by decide : 0<4) (by decide)).1

private lemma route16 (H : Calm G) (h : Corona G a B) (hb : G.IsBipartite)
    (z : Contact G B 8 12 10 false 1) : False := by
  have e0 : B 0 12=B 8 10 := z.eq H (by decide) 0 (by decide)
  have n0 : B 0 11≠B 8 11 := by
    have u : B 0 13=B 8 11 := z.eq H (by decide) 1 (by decide)
    rw [← u]
    exact (h.atPos 0).good.inj.ne (by decide)
  have m0 := ((h.atPos 0).ends.first 12 (by decide)).across ((h.atPos 8).good.span 10 (by decide : 0<2))
    e0 n0
  have e1 : B 0 12=B 8 10 := z.eq H (by decide) 0 (by decide)
  have n1 : B 0 11≠B 8 11 := by
    have u : B 0 13=B 8 11 := z.eq H (by decide) 1 (by decide)
    rw [← u]
    exact (h.atPos 0).good.inj.ne (by decide)
  have x := m0.join ((h.atPos 16).ends.last 10 (by decide))
    (h.move H 8 (by decide) e1) (h.moveNe H 8 (by decide) n1)
  exact (x.reverse.close H h.base hb (by decide : 0<8) (by decide)).2.1 (by decide)

private lemma route17 (H : Calm G) (h : Corona G a B) (hb : G.IsBipartite)
    (z : Contact G B 8 13 9 false 1) : False := by
  have e0 : B 0 13=B 8 9 := z.eq H (by decide) 0 (by decide)
  have n0 : B 0 12≠B 8 10 := by
    have u : B 0 14=B 8 10 := z.eq H (by decide) 1 (by decide)
    rw [← u]
    exact (h.atPos 0).good.inj.ne (by decide)
  have m0 := ((h.atPos 0).ends.first 13 (by decide)).across ((h.atPos 8).good.span 9 (by decide : 0<4))
    e0 n0
  have e1 : B 0 13=B 8 9 := z.eq H (by decide) 0 (by decide)
  have n1 : B 0 12≠B 8 8 := Hub.before z
  have x := m0.join ((h.atPos 16).ends.first 9 (by decide))
    (h.move H 8 (by decide) e1) (h.moveNe H 8 (by decide) n1)
  exact (x.reverse.close H h.base hb (by decide : 0<6) (by decide)).2.1 (by decide)

private lemma route18 (H : Calm G) (h : Corona G a B) (hb : G.IsBipartite)
    (z : Contact G B 10 6 10 false 3) : False := by
  have e0 : B 0 6=B 10 10 := z.eq H (by decide) 0 (by decide)
  have n0 : B 0 5≠B 10 9 := Hub.before z
  have m0 := ((h.atPos 0).ends.first 6 (by decide)).across ((h.atPos 10).good.span 9 (by decide : 0<1)).reverse
    e0 n0
  have e1 : B 0 9=B 10 13 := z.eq H (by decide) 3 (by decide)
  have n1 : B 0 10≠B 10 14 := Hub.after z
  have x := m0.join ((h.atPos 20).ends.last 13 (by decide))
    (h.move H 10 (by decide) e1) (h.moveNe H 10 (by decide) n1)
  exact (x.close H h.base hb (by decide : 0<18) (by decide)).2.1 (by decide)

private lemma route19 (H : Calm G) (h : Corona G a B) (hb : G.IsBipartite)
    (z : Contact G B 10 7 11 false 2) : False := by
  have e0 : B 0 7=B 10 11 := z.eq H (by decide) 0 (by decide)
  have n0 : B 0 6≠B 10 10 := Hub.before z
  have m0 := ((h.atPos 0).ends.first 7 (by decide)).across ((h.atPos 10).good.span 9 (by decide : 0<2)).reverse
    e0 n0
  have e1 : B 0 9=B 10 13 := z.eq H (by decide) 2 (by decide)
  have n1 : B 0 10≠B 10 14 := Hub.after z
  have x := m0.join ((h.atPos 20).ends.last 13 (by decide))
    (h.move H 10 (by decide) e1) (h.moveNe H 10 (by decide) n1)
  exact (by decide : ¬22 ≤ 16+4) (x.reverse.close H h.base hb (by decide : 0<4) (by decide)).1

private lemma route20 (H : Calm G) (h : Corona G a B) (hb : G.IsBipartite)
    (z : Contact G B 10 7 11 false 3) : False := by
  have e0 : B 0 7=B 10 11 := z.eq H (by decide) 0 (by decide)
  have n0 : B 0 6≠B 10 10 := Hub.before z
  have m0 := ((h.atPos 0).ends.first 7 (by decide)).across ((h.atPos 10).good.span 10 (by decide : 0<1)).reverse
    e0 n0
  have e1 : B 0 10=B 10 14 := z.eq H (by decide) 3 (by decide)
  have n1 : B 0 11≠B 10 15 := Hub.after z
  have x := m0.join ((h.atPos 20).ends.last 14 (by decide))
    (h.move H 10 (by decide) e1) (h.moveNe H 10 (by decide) n1)
  exact (x.close H h.base hb (by decide : 0<18) (by decide)).2.1 (by decide)

private lemma route21 (H : Calm G) (h : Corona G a B) (hb : G.IsBipartite)
    (z : Contact G B 10 9 7 false 3) : False := by
  have e0 : B 0 9=B 10 7 := z.eq H (by decide) 0 (by decide)
  have n0 : B 0 8≠B 10 8 := by
    have u : B 0 10=B 10 8 := z.eq H (by decide) 1 (by decide)
    rw [← u]
    exact (h.atPos 0).good.inj.ne (by decide)
  have m0 := ((h.atPos 0).ends.first 9 (by decide)).across ((h.atPos 10).good.span 7 (by decide : 0<2))
    e0 n0
  have e1 : B 0 9=B 10 7 := z.eq H (by decide) 0 (by decide)
  have n1 : B 0 8≠B 10 6 := Hub.before z
  have x := m0.join ((h.atPos 20).ends.first 7 (by decide))
    (h.move H 10 (by decide) e1) (h.moveNe H 10 (by decide) n1)
  exact (by decide : ¬22 ≤ 18+2) (x.reverse.close H h.base hb (by decide : 0<2) (by decide)).1

private lemma route22 (H : Calm G) (h : Corona G a B) (hb : G.IsBipartite)
    (z : Contact G B 10 9 13 true 1) : False := by
  have e0 : B 0 9=B 10 7 := z.eq H (by decide) 0 (by decide)
  have n0 : B 0 8≠B 10 8 := h.samePos H (by unfold Far;decide) 8
  have m0 := ((h.atPos 0).ends.first 9 (by decide)).across ((h.atPos 10).good.span 7 (by decide : 0<2))
    e0 n0
  have e1 : B 0 9=B 10 7 := z.eq H (by decide) 0 (by decide)
  have n1 : B 0 8≠B 10 6 := by
    have u : B 0 10=B 10 6 := z.eq H (by decide) 1 (by decide)
    rw [← u]
    exact (h.atPos 0).good.inj.ne (by decide)
  have x := m0.join ((h.atPos 20).ends.first 7 (by decide))
    (h.move H 10 (by decide) e1) (h.moveNe H 10 (by decide) n1)
  exact (by decide : ¬22 ≤ 18+2) (x.reverse.close H h.base hb (by decide : 0<2) (by decide)).1

private lemma route23 (H : Calm G) (h : Corona G a B) (hb : G.IsBipartite)
    (z : Contact G B 10 10 8 false 2) : False := by
  have e0 : B 0 10=B 10 8 := z.eq H (by decide) 0 (by decide)
  have n0 : B 0 9≠B 10 9 := by
    have u : B 0 11=B 10 9 := z.eq H (by decide) 1 (by decide)
    rw [← u]
    exact (h.atPos 0).good.inj.ne (by decide)
  have m0 := ((h.atPos 0).ends.first 10 (by decide)).across ((h.atPos 10).good.span 8 (by decide : 0<2))
    e0 n0
  have e1 : B 0 10=B 10 8 := z.eq H (by decide) 0 (by decide)
  have n1 : B 0 9≠B 10 9 := by
    have u : B 0 11=B 10 9 := z.eq H (by decide) 1 (by decide)
    rw [← u]
    exact (h.atPos 0).good.inj.ne (by decide)
  have m1 := m0.across ((h.atPos 20).good.span 8 (by decide : 0<2))
    (h.move H 10 (by decide) e1) (h.moveNe H 10 (by decide) n1)
  have e2 : B 0 10=B 10 8 := z.eq H (by decide) 0 (by decide)
  have n2 : B 0 9≠B 10 9 := by
    have u : B 0 11=B 10 9 := z.eq H (by decide) 1 (by decide)
    rw [← u]
    exact (h.atPos 0).good.inj.ne (by decide)
  have x := m1.join ((h.atPos 8).ends.last 8 (by decide))
    (h.move H 20 (by decide) e2) (h.moveNe H 20 (by decide) n2)
  exact (x.close H h.base hb (by decide : 0<6) (by decide)).2.1 (by decide)

private lemma route24 (H : Calm G) (h : Corona G a B) (hb : G.IsBipartite)
    (z : Contact G B 10 10 8 false 3) : False := by
  have e0 : B 0 13=B 10 11 := z.eq H (by decide) 3 (by decide)
  have n0 : B 0 14≠B 10 12 := Hub.after z
  have m0 := ((h.atPos 0).ends.last 13 (by decide)).across ((h.atPos 10).good.span 11 (by decide : 0<1))
    e0 n0
  have e1 : B 0 12=B 10 10 := z.eq H (by decide) 2 (by decide)
  have n1 : B 0 11≠B 10 11 := by
    have u : B 0 11=B 10 9 := z.eq H (by decide) 1 (by decide)
    rw [u]
    exact (h.atPos 10).good.inj.ne (by decide)
  have x := m0.join ((h.atPos 20).ends.last 10 (by decide))
    (h.move H 10 (by decide) e1) (h.moveNe H 10 (by decide) n1)
  exact (by decide : ¬22 ≤ 18+2) (x.reverse.close H h.base hb (by decide : 0<2) (by decide)).1

private lemma route25 (H : Calm G) (h : Corona G a B) (hb : G.IsBipartite)
    (z : Contact G B 10 13 9 true 1) : False := by
  have e0 : B 0 13=B 10 11 := z.eq H (by decide) 0 (by decide)
  have n0 : B 0 14≠B 10 12 := by
    have u : B 0 14=B 10 10 := z.eq H (by decide) 1 (by decide)
    rw [u]
    exact (h.atPos 10).good.inj.ne (by decide)
  have m0 := ((h.atPos 0).ends.last 13 (by decide)).across ((h.atPos 10).good.span 11 (by decide : 0<2))
    e0 n0
  have e1 : B 0 13=B 10 11 := z.eq H (by decide) 0 (by decide)
  have n1 : B 0 12≠B 10 12 := h.samePos H (by unfold Far;decide) 12
  have x := m0.join ((h.atPos 20).ends.last 11 (by decide))
    (h.move H 10 (by decide) e1) (h.moveNe H 10 (by decide) n1)
  exact (by decide : ¬22 ≤ 18+2) (x.reverse.close H h.base hb (by decide : 0<2) (by decide)).1

theorem Corona.far (h : Corona G a B) (H : Calm G) (hb : G.IsBipartite)
    (hi : Far i) (r s : Fin 22) : B 0 r≠B i s := by
  intro e
  obtain ⟨p,q,u,t,hl,ht,z⟩ := h.contact H hi ⟨r,s,e⟩
  have c := z.candidate H h hb hi hl ht
  rcases c with c|c|c|c|c|c|c|c|c|c|c|c|c|c|c|c|c|c|c|c|c|c|c|c|c|c <;> obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := c
  · exact route0 H h hb z
  · exact route1 H h hb z
  · exact route2 H h hb z
  · exact route3 H h hb z
  · exact route4 H h hb z
  · exact route5 H h hb z
  · exact route6 H h hb z
  · exact route7 H h hb z
  · exact route8 H h hb z
  · exact route9 H h hb z
  · exact route10 H h hb z
  · exact route11 H h hb z
  · exact route12 H h hb z
  · exact route13 H h hb z
  · exact route14 H h hb z
  · exact route15 H h hb z
  · exact route16 H h hb z
  · exact route17 H h hb z
  · exact route18 H h hb z
  · exact route19 H h hb z
  · exact route20 H h hb z
  · exact route21 H h hb z
  · exact route22 H h hb z
  · exact route23 H h hb z
  · exact route24 H h hb z
  · exact route25 H h hb z

end TwentyTwo
#print axioms TwentyTwo.Corona.far
