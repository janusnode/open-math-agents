import Screen
import Remote
import WideArm
/-!
# Two choices at a partially shared nonmatching arc

Use the remaining freedom on both ends of the whole nonmatching run.
The two alternatives agree on that run and on its bounding matching
edges. The separation lemma ensures that one misses a nearby face.
-/
open SimpleGraph Function
open Fin.NatCast
namespace Twenty.Ports.Run
variable {V : Type} {G : SimpleGraph V} {M : V → V}
variable {a b c d : Ring V} {r x y z : ℕ}

def Choice (G : SimpleGraph V) (t : Ring V) (n : ℕ) :=
  ∃ (a b : Ring V) (i : Fin 20) (r : ℕ), Hub G a b r ∧ 5≤r ∧ r≤6 ∧ i.val≤r ∧
    Hub G t (atIndex a i) n ∧ Hub G t (atIndex b i) n

variable [Fintype V] [DecidableRel G.Adj]
variable (S : Setting G M) (H : Hits G M)
include S H

theorem choose (P : Choice G b y) (gc : Good G c)
    (near : ∀ a, Hub G b a y → Near G a c) :
    ∃ a, Hub G b a y ∧ Disjoint (Set.range a) (Set.range c) := by
  obtain ⟨a,a',i,r,h,hr,hr',hi,l,l'⟩ := P
  rcases avoid S H h hr hr' gc hi (near _ l) (near _ l') with h|h
  · exact ⟨_,l,by rw [Any.rot_range];exact h⟩
  · exact ⟨_,l',by rw [Any.rot_range];exact h⟩

theorem opposite (mid : Hub G b c x) (l : Hub G (wing b) a y)
    (hx : 0<x) (hx' : x ≤ 9) (hy : 0<y) (hy' : y ≤ 9) :
    Disjoint (Set.range a) (Set.range c) := by
  obtain ⟨ha,ha1,ha19⟩ := l.external S.hg hy hy'
  have e : G.Adj (a 0) (c 0) := by rw [ha,← mid.h0];exact mid.ga.step 19
  have e1 : b 1=c 1 := mid.common S.hg hx' 1 hx
  apply remote S H l.gb mid.gb e
  · rw [← mid.h0];exact ha1
  · rw [← mid.h0];exact ha19
  · rw [ha,← e1];exact mid.ga.inj.ne (by decide)
  · rw [ha];exact mid.before

theorem narrow (mid : Hub G b c x) (ll : Choice G (wing b) y)
    (rr : Hub G (wing c) d z) (hx : 0<x) (hy : 0<y) (hz : 0<z) (sum : x+y+z=8) :
    cycleGraph 64 ⊑ G := by
  obtain ⟨hd,hd1,hd19⟩ := rr.external S.hg hz (by omega)
  have near (a) (l : Hub G (wing b) a y) : Near G a d := by
    obtain ⟨ha,ha1,ha19⟩ := l.external S.hg hy (by omega)
    have e : G.Adj (a 0) (b 0) := by rw [ha];exact mid.ga.step 19
    have f : G.Adj (b 0) (d 0) := by rw [mid.h0,hd];exact (mid.gb.step 19).symm
    have hn : a 0≠d 0 := by rw [ha,hd];exact mid.before
    exact ⟨_,_,_,by decide,(Span.one e).append (Span.one f) hn,
      ha1,ha19,by rw [mid.h0];exact hd1,by rw [mid.h0];exact hd19⟩
  obtain ⟨a,l,ad⟩ := choose S H ll rr.gb near
  exact chain64 S.hg mid l rr hx hy hz sum
    (opposite S H mid l hx (by omega) hy (by omega))
    (opposite S H mid.symm rr hx (by omega) hz (by omega)).symm ad

theorem wide (mid : Hub G b c x) (ll : Choice G (wing b) y)
    (rr : Choice G (wing2 c) z) (hx : 0<x) (hy : 0<y) (hz : 0<z) (sum : x+y+z=8) :
    cycleGraph 64 ⊑ G := by
  have cross (d) (q : Hub G (wing2 c) d z) :
      Span G (d 0) (c 19) (c 19) (b 0) 2 ∧ c 19≠d 1 ∧ c 19≠d 19 := by
    have hd : c 18=d 0 := q.h0
    have h1 : c 17=d 1 := q.common S.hg (by omega) 1 hz
    have p := (Span.one (mid.gb.step 18)).append (Span.one (mid.gb.step 19))
      (mid.gb.inj.ne (by decide))
    change Span G (c 18) (c 19) (c 19) (c 0) 2 at p
    rw [hd,← mid.h0] at p
    exact ⟨p,h1 ▸ mid.gb.inj.ne (by decide : (19:Fin 20)≠17),q.before⟩
  have close (d) (q : Hub G (wing2 c) d z) : Near G d b := by
    obtain ⟨p,h1,h9⟩ := cross d q
    have e : b 1=c 1 := mid.common S.hg (by omega) 1 hx
    exact ⟨_,_,2,by decide,p,h1,h9,by rw [e];exact mid.gb.inj.ne (by decide),mid.before.symm⟩
  obtain ⟨d,q,db⟩ := choose S H rr mid.ga close
  obtain ⟨p,h1,h9⟩ := cross d q
  have near (a) (l : Hub G (wing b) a y) : Near G a d := by
    obtain ⟨ha,ha1,ha19⟩ := l.external S.hg hy (by omega)
    have e : G.Adj (a 0) (b 0) := by rw [ha];exact mid.ga.step 19
    have hn : a 0≠c 19 := by rw [ha];exact mid.before
    exact ⟨_,_,3,by decide,(Span.one e).append (reverse p) hn,ha1,ha19,h1,h9⟩
  obtain ⟨a,l,ad⟩ := choose S H ll q.gb near
  exact chain64two S.hg mid l q hx hy hz sum
    (opposite S H mid l hx (by omega) hy (by omega)) db.symm ad

omit H in
theorem chooseFrom {i : Fin 20} (h : Hub G b (atIndex a i) y) (g : Gap M a r)
    (hr : 5≤r) (hr' : r≤6) (lo : 1 ≤ i.val) (hi : i.val+y<r) :
    Choice G b y := by
  have ga : Good G a := by
    have q := h.gb.atIndex (-i)
    rwa [show atIndex (atIndex a i) (-i)=a by funext j; simp [atIndex]] at q
  obtain ⟨f,p⟩ := full S ga g
  have E (k : Fin 20) (hk : k.val≤r) : a k=(f ∘ a) k := by
    simpa using p.common S.hg (by omega) k.val hk
  have pos : (19+i).val≤r := by
    have := (by decide : ∀ i : Fin 20, 1 ≤ i.val → (19+i).val=i.val-1) i lo
    omega
  have bound (t : ℕ) (ht : t+i.val≤r) : ((↑t:Fin 20)+i).val≤r := by
    rw [Fin.val_add, Fin.val_natCast,Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]
    omega
  refine ⟨a,_,i,r,p,hr,hr',by omega,h,h.ga,p.gb.atIndex i,?_,?_,?_,?_⟩
  · exact h.h0.trans (E _ (by simp;omega))
  · exact h.he.trans (E _ (bound _ (by omega)))
  · exact fun e => h.before (e.trans (E _ pos).symm)
  · have eq : ((↑y:Fin 20)+1+i).val ≤ r := by
      rw [← Nat.cast_succ];exact bound _ (by omega)
    exact fun e => h.after (e.trans (E _ eq).symm)

end Twenty.Ports.Run
#print axioms Twenty.Ports.Run.wide
