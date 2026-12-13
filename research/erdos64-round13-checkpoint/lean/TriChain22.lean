import TriTest22
open SimpleGraph
open Fin.NatCast
namespace TwentyTwo.Triple
open TwentyTwo.Word (Fits)

variable {V : Type} {G : SimpleGraph V} {a b c d : Ring V}
  {f : Ring V → Bool} {k : Bool} {w v : W} {x y z : ℕ}

/-- Either three, four, or five shared edges with divergence on both sides. -/
def Hit (w v : W) (x : ℕ) : Prop :=
  w 21 ≠ v 21 ∧ (x=3 ∧ w 0≠v 0 ∨
    w 0=v 0 ∧ (x=4 ∧ w 1≠v 1 ∨ x=5 ∧ w 1=v 1 ∧ w 2≠v 2))
instance (w v : W) (x : ℕ) : Decidable (Hit w v x) := by unfold Hit; infer_instance

lemma Hit.size (h : Hit w v x) : 0<x ∧ x ≤ 10 := by
  rcases h.2 with ⟨rfl,_⟩|⟨_,⟨rfl,_⟩|⟨rfl,_⟩⟩ <;> decide

def lead (w : W) : List Bool := [!(w 21),w 0,w 1,w 2,w 3,w 4,w 5]
def Secured (k : Bool) (w v : W) : Prop :=
  Checked (vs k w) (lead v) ∧ Checked (vs k w) (lead (rev k v))

variable [Fintype V] [DecidableRel G.Adj]
lemma Scene.guard (S : Scene G f k) (ga : Good G a) (gb : Good G b)
    (ok : Checked (vs k (bits f a)) (lead (bits f b))) : Guarded G b := by
  intro c gc e0 e1 e2 e3 e4 e5 e6 e7 e8 e9
  by_contra ne
  let Y := atIndex c 21
  have gy : Good G Y := gc.atIndex _
  have hn : bits f c 21 ≠ bits f b 21 := fun eq =>
    ne ((S.color.prior gc gb e0 e1 e2 e3).mp eq)
  have pre : Fits (lead (bits f b)) (bits f Y) := by
    intro r hr
    simp only [lead,List.length_cons,List.length_nil] at hr
    rw [show bits f Y = rot (bits f c) 21 from bits_rot _ _ _]
    have h := S.color.extendsAt gc gb (SimpleGraph.Iso.refl)
    interval_cases r
    · exact (by decide : ∀ i j : Bool, i≠j → (!j)=i) _ _ hn
    · exact ((h 0 e0 e1 e2 e3).mpr e4).symm
    · exact ((h 1 e1 e2 e3 e4).mpr e5).symm
    · exact ((h 2 e2 e3 e4 e5).mpr e6).symm
    · exact ((h 3 e3 e4 e5 e6).mpr e7).symm
    · exact ((h 4 e4 e5 e6 e7).mpr e8).symm
    · exact ((h 5 e5 e6 e7 e8).mpr e9).symm
  have hc {z : Ring V} (gz : Good G z) := S.color.pair S.tri S.tiny.hg S.no32 gy gz
  have rev' := hc ga.flip
  rw [S.color.flipped ga] at rev'
  exact (hc gy).no_checked (fun _ _ => no_meet (hc ga) rev') pre ok

lemma Scene.secure (S : Scene G f k) (ga : Good G a) (gb : Good G b)
    (ok : Secured k (bits f a) (bits f b)) : Secure G b := by
  refine ⟨S.guard ga gb ok.1,S.guard ga gb.flip ?_⟩
  rw [S.color.flipped gb]
  exact ok.2

lemma Scene.realize (S : Scene G f k) (ga : Good G a) (i : ℕ) :
    ∃ b, Good G b ∧ bits f b = turn k (bits f a) i := by
  unfold turn
  split
  · exact ⟨_,ga.atIndex _,bits_rot _ _ _⟩
  · exact ⟨_,ga.flip.atIndex _,by rw [bits_rot,S.color.flipped ga]⟩

lemma Scene.hub (S : Scene G f k) (ga : Good G a) (gb : Good G b)
    (h : Hit (bits f a) (bits f b) x) :
    ∃ c, Hub G a c x ∧ bits f c = bits f b := by
  obtain ⟨g,e0,e1,e2,e3⟩ := S.tri b a gb ga
  let c := g ∘ b
  have gc : Good G c := gb.map g
  have eq : bits f c = bits f b := S.color.mapped b g
  refine ⟨c,?_,eq⟩
  rw [← eq] at h
  have pre : a 21 ≠ c 21 := fun e =>
    h.1 ((S.color.prior ga gc e0.symm e1.symm e2.symm e3.symm).mpr e)
  have ext := S.color.extendsAt ga gc (SimpleGraph.Iso.refl)
  have p : bits f a 0=bits f c 0 ↔ a 4=c 4 := ext 0 e0.symm e1.symm e2.symm e3.symm
  rcases h.2 with ⟨rfl,t⟩|⟨t,u⟩
  · exact ⟨ga,gc,e0.symm,e3.symm,pre,fun e => t (p.mpr e)⟩
  have e4 := p.mp t
  have q : bits f a 1=bits f c 1 ↔ a 5=c 5 := ext 1 e1.symm e2.symm e3.symm e4
  rcases u with ⟨rfl,u⟩|⟨rfl,u,v⟩
  · exact ⟨ga,gc,e0.symm,e4,pre,fun e => u (q.mpr e)⟩
  have e5 := q.mp u
  exact ⟨ga,gc,e0.symm,e5,pre,fun e => v ((ext 2 e2.symm e3.symm e4 e5).mpr e)⟩

lemma Occurs.chain (O : Occurs k w) (i j p q x y z : ℕ)
    (sum : x+y+z=12)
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
    u.size.2 l.size.2 r.size.2)
end TwentyTwo.Triple
