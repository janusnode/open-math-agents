import DuoPair22
import DuoReflect22
open SimpleGraph
open Fin.NatCast
namespace TwentyTwo.Double
open TwentyTwo.Word (Fits)

variable {V : Type} {G : SimpleGraph V} {a b c d : Ring V}
  {f : Ring V → Bool} {k : Bool} {w v : W} {x y z : ℕ}

def obstacle (k : Bool) (w : W) : Test := fun s z =>
  if z%4=0 then vs k w s (z/4) else if z%4=1 then oppose k s (z/4)
  else decide (s.length=22) && pairCheck k (raw s) w (z/4)

def lead (w : W) : List Bool := [!(w 21),w 0,w 1,w 2,w 3,w 4,w 5,w 6]
def Secured (k : Bool) (w v : W) : Prop :=
  Checked (obstacle k w) (lead v) ∧ Checked (obstacle k w) (lead (rev k v))

variable [Fintype V] [DecidableRel G.Adj]
lemma Scene.guard (S : Scene G f k) (ga : Good G a) (gb : Good G b)
    (ok : Checked (obstacle k (bits f a)) (lead (bits f b))) : Guarded G b := by
  intro c gc e0 e1 e2 e3 e4 e5 e6 e7 e8 e9
  by_contra ne
  let Y := atIndex c 21
  have gy : Good G Y := gc.atIndex _
  have hn : bits f c 21 ≠ bits f b 21 := fun eq =>
    ne ((S.color.prior gc gb e0 e1 e2).mp eq)
  have pre : Fits (lead (bits f b)) (bits f Y) := by
    intro r hr
    simp only [lead,List.length_cons,List.length_nil] at hr
    rw [show bits f Y = rot (bits f c) 21 from bits_rot _ _ _]
    have h := S.color.extendsAt gc gb (SimpleGraph.Iso.refl)
    interval_cases r
    · exact (by decide : ∀ i j : Bool, i≠j → (!j)=i) _ _ hn
    · exact ((h 0 e0 e1 e2).mpr e3).symm
    · exact ((h 1 e1 e2 e3).mpr e4).symm
    · exact ((h 2 e2 e3 e4).mpr e5).symm
    · exact ((h 3 e3 e4 e5).mpr e6).symm
    · exact ((h 4 e4 e5 e6).mpr e7).symm
    · exact ((h 5 e5 e6 e7).mpr e8).symm
    · exact ((h 6 e6 e7 e8).mpr e9).symm
  have hc {z : Ring V} (gz : Good G z) := S.color.pair S.duo S.tiny.hg S.no32 gy gz
  have rev' := hc ga.flip
  rw [S.color.flipped ga] at rev'
  apply (hc gy).no_checked _ pre ok
  intro s z hs e
  unfold obstacle at e
  split at e
  · exact no_meet (hc ga) rev' hs e
  split at e
  · have oy : Occurs k (bits f Y) := ⟨V,G,_,_,f,Y,S,gy,rfl⟩
    exact oy.denyReverse hs e
  obtain ⟨hh,pair⟩ := Bool.and_eq_true_iff.mp e
  rw [raw_full hs (of_decide_eq_true hh)] at pair
  exact S.deny gy ga pair

lemma Scene.secure (S : Scene G f k) (ga : Good G a) (gb : Good G b)
    (ok : Secured k (bits f a) (bits f b)) : Secure G b := by
  refine ⟨S.guard ga gb ok.1,S.guard ga gb.flip ?_⟩
  rw [S.color.flipped gb]
  exact ok.2

lemma Occurs.chain (O : Occurs k w) (i j p q x y z : ℕ)
    (sum : x+y+z=12) (small : x≤10 ∧ y≤10 ∧ z≤10)
    (u : Hit (turn k w i) (turn k w j) x)
    (l : Hit (wind k (turn k w i)) (turn k w p) y)
    (r : Hit (wind k (turn k w j)) (turn k w q) z)
    (lp : Secured k w (turn k w p)) (rq : Secured k w (turn k w q)) : False := by
  obtain ⟨V,G,n,a',f,a,S,g,rfl⟩ := O
  obtain ⟨b,gb,eb⟩ := S.realize g i
  obtain ⟨c,gc,ec⟩ := S.realize g j
  obtain ⟨h,gh,eh⟩ := S.realize g p
  obtain ⟨t,gt,et⟩ := S.realize g q
  rw [← eb,← ec] at u
  obtain ⟨d,mid,ed⟩ := S.hub gb gc u
  rw [← eb,← eh,← S.color.winged gb] at l
  rw [← ec,← et,← ed,← S.color.winged mid.gb] at r
  obtain ⟨A,L,ea⟩ := S.hub gb.wing gh l
  obtain ⟨D,R,ee⟩ := S.hub mid.gb.wing gt r
  have sa := S.secure g L.gb (by rw [ea,eh];exact lp)
  have sd := S.secure g R.gb (by rw [ee,et];exact rq)
  exact S.no64 (S.tiny.chain sa sd S.degree mid L R u.size.1 l.size.1 r.size.1 sum
    small.1 small.2.1 small.2.2)
end TwentyTwo.Double
