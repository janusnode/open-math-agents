import EarContact22
/-!
# Length restrictions from the four paths through a contact
-/
open SimpleGraph Function
open Fin.NatCast
namespace TwentyTwo
variable {V : Type} {G : SimpleGraph V} {a b c : Ring V} {B : Fin 22 → Ring V}
variable {i j k p q : Fin 22} {u : Bool} {t n m : ℕ} {v w x y : V}

structure Ends (G : SimpleGraph V) (a : Ring V) (i j : Fin 22) (b : Ring V) : Prop where
  good : Good G b
  top : b 0=a i
  bot : b 20=a j
  fst : Outside a i (b 1)
  snd : Outside a j (b 19)

lemma Ear.ends {i : Fin 22} (e : Ear G a i b) : Ends G a (i+2) i b :=
  ⟨e.good,e.r,e.l,e.outR,e.outL⟩

lemma Ends.mirror (e : Ends G a i j b) : Ends G a j i (mirror b) :=
  ⟨e.good.mirror,e.bot,e.top,e.snd,e.fst⟩

def Approach (G : SimpleGraph V) (a : Ring V) (i : Fin 22) (v x : V) (n : ℕ) :=
  ∃ u, Outside a i u ∧ Span G (a i) u v x n

lemma Approach.join (p : Approach G a i v x n) (q : Approach G a j w y m)
    (e : x=y) (ne : v≠w) : Chord G a i j (n+m) := by
  obtain ⟨s,h,s1⟩ := p
  obtain ⟨t,k,s2⟩ := q
  subst y
  exact ⟨s,t,h,k,s1.append s2.reverse ne⟩

lemma Ends.first (h : Ends G a i j b) (p : Fin 22) (hp : 1≤p.val) :
    Approach G a i (b (p-1)) (b p) p.val := by
  have z := h.good.span 0 hp
  simp only [zero_add,Fin.cast_val_eq_self] at z
  rw [h.top] at z
  exact ⟨_,h.fst,z⟩

lemma Ends.last (h : Ends G a i j b) (p : Fin 22) (hp : p.val≤19) :
    Approach G a j (b (p+1)) (b p) (20-p.val) := by
  have z := h.good.span p (by omega : 0<20-p.val)
  have e : p+↑(20-p.val:ℕ) = (20:Fin 22) := by
    conv => lhs; lhs; rw [← Fin.cast_val_eq_self p]
    rw [← Nat.cast_add,Nat.add_sub_of_le (by omega)]
    rfl
  rw [e,h.bot] at z
  exact ⟨_,h.snd,z.reverse⟩

lemma Ends.both (h : Ends G a i j b) (p : Fin 22) (hp : 1≤p.val) (ht : p.val+t≤19) :
    Approach G a i (atIndex b p 21) (atIndex b p 0) p.val ∧
    Approach G a j (atIndex b p (↑t+1)) (atIndex b p ↑t) (20-p.val-t) ∧
    Approach G a i (atIndex b p (↑t-1)) (atIndex b p ↑t) (p.val+t) ∧
    Approach G a j (atIndex b p 1) (atIndex b p 0) (20-p.val) := by
  have e : (p+↑t).val=p.val+t := by
    rw [Fin.val_add,Fin.val_natCast,Nat.mod_eq_of_lt (by omega : t<22),
      Nat.mod_eq_of_lt (by omega)]
  simp only [atIndex,zero_add,add_comm (1:Fin 22) p,add_comm (21:Fin 22) p,
    add_comm (↑t:Fin 22) p,show (↑t:Fin 22)+1+p=p+↑t+1 by abel,
    show (↑t:Fin 22)-1+p=p+↑t-1 by abel]
  have s := h.last (p+↑t) (by omega)
  have z := h.first (p+↑t) (by omega)
  rw [e] at s z
  rw [← Nat.sub_sub] at s
  rw [show p+21=p-1 by rw [sub_eq_add_neg];rfl]
  exact ⟨h.first p hp,s,z,h.last p (by omega)⟩

lemma Contact.paths {j k : Fin 22} (z : Contact G B i p q u t) (H : Girth G)
    (a0 : Ends G a 2 0 (B 0)) (a1 : Ends G a j k (sense u (B i)))
    (hp : 1 ≤ p.val) (sp : p.val+t≤19) (hq : 1 ≤ q.val) (sq : q.val+t≤19)
    (hl : 1 ≤ t) (ht : t ≤ 3) :
    Chord G a 2 j (p.val+q.val) ∧ Chord G a 0 k (20-p.val-t+(20-q.val-t)) ∧
    Chord G a 2 k (p.val+t+(20-q.val-t)) ∧ Chord G a 0 j (20-p.val+q.val) := by
  obtain ⟨x,y,w,r⟩ := a0.both p hp sp
  obtain ⟨s,v,_,_⟩ := a1.both q hq sq
  have m : Hub G (atIndex (B 0) p) (atIndex (sense u (B i)) q) t := z
  have last := m.common H (by omega) (t-1) (by omega)
  have hm : (↑(t-1:ℕ) : Fin 22)=↑t-1 := by
    apply eq_sub_iff_add_eq.mpr
    rw [← Nat.cast_succ,show (t-1).succ=t by omega]
  rw [hm] at last
  have first := m.common H (by omega) 1 hl
  rw [Nat.cast_one] at first
  refine ⟨x.join s m.h0 m.before,y.join v m.he m.after,w.join v m.he ?_,r.join s m.h0 ?_⟩
  · rw [last]
    exact m.gb.inj.ne ((by decide : ∀ i : Fin 22, i-1≠i+1) _)
  · rw [first]
    exact m.gb.inj.ne (by decide)

variable [Fintype V] [DecidableRel G.Adj]

def Restrictions (i p q t : ℕ) (u : Bool) : Prop :=
  Possible (p+q) (if u then i-2 else i) ∧
  Possible (20-p-t+(20-q-t)) (if u then i+2 else i) ∧
  Possible (p+t+(20-q-t)) (if u then i else i-2) ∧
  Possible (20-p+q) (if u then i else i+2)

theorem Contact.limits (z : Contact G B i p q u t) (H : Calm G) (h : Corona G a B)
    (hb : G.IsBipartite) (hi : Far i) (hl : 1 ≤ t) (ht : t ≤ 3) :
    Restrictions i.val p.val q.val t u := by
  obtain ⟨hp,sp,hq,sq⟩ := z.bounds H h hi ht
  have l : 6 ≤ i.val ∧ i.val ≤ 10 := by rcases hi with rfl|rfl|rfl <;> decide
  have inner (n) (x : Chord G a 2 i n) : Possible n (i.val-2) := by
    refine x.possible H h.base hb (by omega) (by omega) ?_ (by rcases hi with rfl|rfl|rfl <;> decide)
    rcases hi with rfl|rfl|rfl <;> decide
  have outer (n) (x : Chord G a 0 (i+2) n) : Possible n (i.val+2) := by
    refine x.possible H h.base hb (by omega) (by omega) ?_ (by rcases hi with rfl|rfl|rfl <;> decide)
    simp
  have m (n) (x : Chord G a 2 (i+2) n) : Possible n i.val := by
    refine x.possible H h.base hb (by omega) (by omega) ?_ (by rcases hi with rfl|rfl|rfl <;> decide)
    simp [add_comm]
  have m' (n) (x : Chord G a 0 i n) : Possible n i.val := by
    refine x.possible H h.base hb (by omega) (by omega) ?_ (by rcases hi with rfl|rfl|rfl <;> decide)
    simp
  cases u
  · obtain ⟨x,y,v,w⟩ := z.paths H.hg (h.atPos 0).ends (h.atPos i).ends hp sp hq sq hl ht
    exact ⟨m _ x,m' _ y,inner _ v,outer _ w⟩
  · obtain ⟨x,y,v,w⟩ := z.paths H.hg (h.atPos 0).ends (h.atPos i).ends.mirror hp sp hq sq hl ht
    exact ⟨inner _ x,outer _ y,m _ v,m' _ w⟩

end TwentyTwo
#print axioms TwentyTwo.Contact.limits
