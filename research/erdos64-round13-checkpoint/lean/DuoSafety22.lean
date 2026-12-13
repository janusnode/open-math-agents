import DuoHub22
/-!
# Guarding both cycles on one side of a four-cycle chain

Each wing of the chain must avoid its opposite middle cycle. It
suffices to guard either one at the end of the intervening edge.
The two guarded cycles may therefore be neighbours in the chain.
-/
open SimpleGraph
open Fin.NatCast
namespace TwentyTwo
variable {V : Type} {G : SimpleGraph V} {a b c d : Ring V} {x y z : ℕ}
  [Fintype V] [DecidableRel G.Adj]

theorem Thin.sideChain (S : Thin G) (sa : Secure G a) (sb : Secure G b)
    (hd : ∀ t, G.degree t=3) (mid : Hub G b c x) (l : Hub G (wing b) a y)
    (r : Hub G (wing c) d z) (hx : 0<x) (hy : 0<y) (hz : 0<z) (sum : x+y+z=12)
    (ux : x ≤ 10) (uy : y ≤ 10) (uz : z ≤ 10) : cycleGraph 64 ⊑ G := by
  obtain ⟨ha,ha1,ha19⟩ := l.external S.hg hy uy
  obtain ⟨hd',hd1,hd19⟩ := r.external S.hg hz uz
  have e : G.Adj (a 0) (b 0) := by rw [ha];exact mid.ga.step 21
  have f : G.Adj (b 0) (d 0) := by rw [mid.h0,hd'];exact (mid.gb.step 21).symm
  have hn : a 0≠d 0 := by rw [ha,hd'];exact mid.before
  apply chain64 S.hg mid l r hx hy hz sum ux uy uz
    (S.cross sa hd mid l hx ux hy uy)
  · have same : b 1=c 1 := mid.common S.hg ux 1 hx
    apply S.apart sb hd mid.ga r.gb (Span.one f) (by decide)
    · rw [hd',same];exact mid.gb.inj.ne (by decide)
    · rw [hd'];exact mid.before.symm
    · rw [mid.h0];exact hd1
    · rw [mid.h0];exact hd19
  exact S.apart sa hd l.gb r.gb ((Span.one e).append (Span.one f) hn)
    (by decide) ha1 ha19 (by rw [mid.h0];exact hd1) (by rw [mid.h0];exact hd19)

namespace Double
variable {f : Ring V → Bool} {k : Bool} {w v t : W}

def Spectrum : Prop := ∀ {k : Bool} {w : W}, Occurs k w →
  (∀ i, w (i+2)=w i) ∨ (k=false ∧ Exceptional w)

def Seven (v t : W) : Prop :=
  t 0=v 0 ∧ t 1=v 1 ∧ t 2=v 2 ∧ t 3=v 3 ∧ t 4=v 4 ∧ t 5=v 5 ∧ t 6=v 6

def Spot (w t : W) (j : I) : Prop :=
  w 1=t (j+1) → w 2=t (j+2) → w 3=t (j+3) → w 4=t (j+4) →
    w 0=t j ∨ w 5=t (j+5)

def Block (w v t : W) : Prop :=
  Seven v t → Spot w t 4 → Spot w t 6 →
  ((∀ i : Fin 10, w ↑i.val=t ↑i.val) → w 10=t 10) → t 21=v 21

def TestGuard (w v : W) : Prop :=
  (v 2=v 0 → v 3=v 1 → v 4=v 2 → v 5=v 3 → v 6=v 4 → v 1=v 21) ∧
  ∀ n ∈ hard, ∀ i : I, ∀ r b : Bool,
    Block w v (alter (rot (if r then rev false (bitsOf n) else bitsOf n) i) b)

set_option synthInstance.maxSize 2048 in
instance (w v : W) : Decidable (TestGuard w v) := by
  unfold TestGuard Block Seven Spot
  infer_instance

lemma TestGuard.safe (guard : TestGuard w v) (C : Spectrum)
    (occ : Occurs k t) (comp : Compatible w t) (p : Seven v t) : t 21=v 21 := by
  rcases C occ with d|⟨_,n,hn,i,r,b,e⟩
  · obtain ⟨p0,p1,p2,p3,p4,p5,p6⟩ := p
    have l : t 1=t 21 := d 21
    exact l.symm.trans (p1.trans (guard.1
      (p2.symm.trans ((d 0).trans p0)) (p3.symm.trans ((d 1).trans p1))
      (p4.symm.trans ((d 2).trans p2)) (p5.symm.trans ((d 3).trans p3))
      (p6.symm.trans ((d 4).trans p4))))
  have m : Block w v t := e.symm ▸ guard.2 _ hn i r b
  apply m p (comp.mid 0 4) (comp.mid 0 6)
  intro z
  exact comp.long 0 0 (fun j hj => by simpa using z ⟨j,hj⟩)

lemma Scene.guardedBy (S : Scene G f k) (C : Spectrum) (ga : Good G a)
    (gb : Good G b) (test : TestGuard (bits f a) (bits f b)) : Guarded G b := by
  intro c gc e0 e1 e2 e3 e4 e5 e6 e7 e8 e9
  have q := S.color.extendsAt gc gb (SimpleGraph.Iso.refl)
  have p : Seven (bits f b) (bits f c) :=
    ⟨(q 0 e0 e1 e2).mpr e3,(q 1 e1 e2 e3).mpr e4,(q 2 e2 e3 e4).mpr e5,
      (q 3 e3 e4 e5).mpr e6,(q 4 e4 e5 e6).mpr e7,(q 5 e5 e6 e7).mpr e8,
      (q 6 e6 e7 e8).mpr e9⟩
  have occ : Occurs k (bits f c) := ⟨V,G,_,_,f,c,S,gc,rfl⟩
  exact (S.color.prior gc gb e0 e1 e2).mp
    (test.safe C occ (S.color.pair S.duo S.tiny.hg S.no32 ga gc) p)

def TestBoth (k : Bool) (w v : W) := TestGuard w v ∧ TestGuard w (rev k v)
instance (k : Bool) (w v : W) : Decidable (TestBoth k w v) := by unfold TestBoth;infer_instance

lemma Scene.secureBy (S : Scene G f k) (C : Spectrum) (ga : Good G a) (gb : Good G b)
    (p : TestBoth k (bits f a) (bits f b)) : Secure G b := by
  refine ⟨S.guardedBy C ga gb p.1,S.guardedBy C ga gb.flip ?_⟩
  rw [S.color.flipped gb]
  exact p.2

end Double
end TwentyTwo
#print axioms TwentyTwo.Thin.sideChain
#print axioms TwentyTwo.Double.Scene.secureBy
