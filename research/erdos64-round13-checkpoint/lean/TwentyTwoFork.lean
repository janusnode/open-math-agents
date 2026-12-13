import Penta22
import TwentyTwoDetour
/-!
# Near contacts force a repeated initial segment

Two distinct faces joined by an external path of length one or two
cannot also touch if no six-edge path lies on two faces. Adapted from
the octadecagon fork argument by @janusnode.
-/
open SimpleGraph Function
open Fin.NatCast
namespace TwentyTwo
variable {V : Type} {G : SimpleGraph V} {a b : Ring V}

structure Sparse (G : SimpleGraph V) : Prop where
  hg : Girth G
  odd : ¬cycleGraph 23 ⊑ G
  unique : Unique6 G

namespace Sparse
private theorem closed (S : Sparse G) (ha : Good G a) {n : ℕ} {f : ℕ → V}
    (hp : Path G f n) (he : f n=f 0) (hl : 22 ≤ n) (hu : n ≤ 23)
    (h0 : f 0=a 0) (h1 : f 1=a 1) (h2 : f 2=a 2)
    (h3 : f 3=a 3) (h4 : f 4=a 4) (h5 : f 5=a 5) (h6 : f 6=a 6) (hd : f (n-1)≠a 21)
    (hn : f (n-1)≠f 1) : False := by
  have : NeZero n := ⟨by omega⟩
  let c := fun i : Fin n => f i.val
  have red (k : ℕ) (hk : k ≤ n) : f (k%n) = f k := by
    rcases hk.eq_or_lt with rfl|h
    · rw [Nat.mod_self,he]
    · rw [Nat.mod_eq_of_lt h]
  have hs (i : Fin n) : G.Adj (c i) (c (i+1)) := by
    dsimp only [c]
    rw [Fin.val_add,Fin.val_one',Nat.mod_eq_of_lt (show 1<n by omega),red _ (by omega)]
    exact hp.step _ i.isLt
  have ht (i : Fin n) : c i ≠ c (i+2) := by
    dsimp only [c]
    rw [Fin.val_add,show (2:Fin n).val=2 from Nat.mod_eq_of_lt (by omega : 2<n)]
    by_cases hi : i.val+2 ≤ n
    · rw [red _ hi]
      exact hp.nb _ (by omega)
    rw [show i.val+2 = 1+n by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega : 1<n),
      show i.val=n-1 by omega]
    exact hn
  have hi := shortRing S.hg c hs ht (by interval_cases n <;> decide)
  rcases (show n=22 ∨ n=23 by omega) with rfl|rfl
  · have hc : Good G c := ⟨hi,hs⟩
    have heq := S.unique c a hc ha h0 h1 h2 h3 h4 h5 h6
    exact hd (congrFun heq 21)
  · exact S.odd (makeCycle _ hi hs)

theorem distinct (S : Sparse G) (ha : Good G a) {q : ℕ → V} {n m : ℕ}
    (hq : Path G q n) (h0 : q 0=a 0) (h1 : q 1≠a 1) (h13 : q 1≠a 21)
    (hm : 6 ≤ m) (hn : 1 ≤ n) (hl : m+n ≤ 23)
    (hd : a ((m-1 : ℕ) : Fin 22) ≠ q (n-1)) : a (m : Fin 22) ≠ q n := by
  intro he
  have hp := ha.path m
  have hor : a (↑(0 : ℕ) : Fin 22) = q 0 := by simpa using h0.symm
  have hdir : a (↑(1 : ℕ) : Fin 22) ≠ q 1 := by simpa using h1.symm
  have hbig : 22 ≤ m+n := by
    by_contra! h
    exact Path.fork S.hg hp hq hor hdir (by omega) hn h he
  let f := fun k => if k ≤ m then a (k : Fin 22) else q (m+n-k)
  have left (k : ℕ) (hk : k ≤ m) : f k=a (k : Fin 22) := if_pos hk
  have right (k : ℕ) (hk : m≤k) : f k=q (m+n-k) := by
    rcases hk.eq_or_lt with rfl|hlt
    · rw [left _ le_rfl,Nat.add_sub_cancel_left]
      exact he
    · exact if_neg (not_le.mpr hlt)
  have hf : Path G f (m+n) := by
    constructor
    · intro k hk
      by_cases h : k < m
      · rw [left k h.le,left _ h]
        exact hp.step _ h
      · rw [right k (by omega),right (k+1) (by omega),
          show m+n-k=m+n-(k+1)+1 by omega]
        exact (hq.step _ (by omega)).symm
    · intro k hk
      by_cases h : k+2 ≤ m
      · rw [left k (by omega),left _ h]
        exact hp.nb _ (by omega)
      by_cases h' : m≤k
      · rw [right k h',right (k+2) (by omega),
          show m+n-k=m+n-(k+2)+2 by omega]
        exact (hq.nb _ (by omega)).symm
      rw [left k (by omega),right (k+2) (by omega),show k=m-1 by omega,
        show m+n-(m-1+2)=n-1 by omega]
      exact hd
  have eh : f (m+n)=f 0 := by
    rw [right _ (by omega),left _ (by omega),Nat.sub_self]; exact hor.symm
  have elast : f (m+n-1) = q 1 := by
    rw [right _ (by omega),show m+n-(m+n-1)=1 by omega]
  apply closed S ha hf eh hbig hl
  · exact left 0 (by omega)
  · exact left 1 (by omega)
  · exact left 2 (by omega)
  · exact left 3 (by omega)
  · exact left 4 (by omega)
  · exact left 5 (by omega)
  · exact left 6 (by omega)
  · rw [elast]; exact h13
  · rw [elast,left 1 (by omega)]; exact h1


theorem fork23 (S : Sparse G) (ha : Good G a) {q : ℕ → V} {n m : ℕ}
    (hq : Path G q n) (h0 : q 0=a 0) (h1 : q 1≠a 1) (h19 : q 1≠a 21)
    (hm : m ≤ 11) (hn : 1 ≤ n) (hn' : n ≤ 13) (hl : m+n ≤ 23) :
    a (m : Fin 22) ≠ q n := by
  by_cases h : m=0
  · rw [h,Nat.cast_zero,← h0]
    exact hq.ne S.hg hn (by omega)
  by_cases hs : m+n < 22
  · exact Path.fork S.hg (ha.path m) hq (by simpa using h0.symm)
      (by simpa using h1.symm) (by omega) hn hs
  apply distinct S ha hq h0 h1 h19 (by omega) hn hl
  have cut : Path G q (n-1) :=
    ⟨fun i hi => hq.step _ (by omega),fun i hi => hq.nb _ (by omega)⟩
  exact Path.fork S.hg (ha.path (m-1)) cut (by simpa using h0.symm)
    (by simpa using h1.symm) (by omega) (by omega) (by omega)

private lemma orient (ha : Good G a) (i : Fin 22) :
    ∃ c : Ring V, Good G c ∧ c 0=a 0 ∧
      (c 1=a 1 ∧ c 21=a 21 ∨ c 1=a 21 ∧ c 21=a 1) ∧
      ∃ n : ℕ, n ≤ 11 ∧ (i ≠ 11 → n < 11) ∧ c ↑n=a i := by
  by_cases h : i.val ≤ 11
  · exact ⟨_,ha,rfl,Or.inl ⟨rfl,rfl⟩,i.val,h,by omega,by simp⟩
  · refine ⟨_,ha.flip,rfl,Or.inr ⟨rfl,rfl⟩,(-i).val,?_,?_,by simp [flip]⟩
    · exact (by decide : ∀ i : Fin 22, ¬ i.val ≤ 11 → (-i).val ≤ 11) i h
    · exact (by decide : ∀ i : Fin 22, ¬ i.val ≤ 11 → i≠11 → (-i).val < 11) i h

theorem avoid (S : Sparse G) (ha : Good G a) {q : ℕ → V} {n : ℕ}
    (hq : Path G q n) (h0 : q 0=a 0) (h1 : q 1≠a 1) (h19 : q 1≠a 21)
    (hn : 1 ≤ n) (hn' : n ≤ 13) (i : Fin 22) (hi : i≠11 ∨ n ≤ 12) : a i ≠ q n := by
  obtain ⟨c,hc,hc0,ht,m,hm,hm',e⟩ := orient ha i
  rw [← e]
  apply S.fork23 hc hq (h0.trans hc0.symm) _ _ hm hn hn' (by omega)
  · rcases ht with ⟨h,_⟩ | ⟨h,_⟩ <;> rw [h] <;> assumption
  · rcases ht with ⟨_,h⟩ | ⟨_,h⟩ <;> rw [h] <;> assumption

variable {u v : V} {d : ℕ}
private lemma near (S : Sparse G) (ha : Good G a) (hb : Good G b)
    (p : Span G (a 0) u v (b 0) d) (hd : d ≤ 2)
    (ha1 : u≠a 1) (ha19 : u≠a 21) (hb1 : v≠b 1) (hb19 : v≠b 21)
    (i j : Fin 22) (hi : i≠11 ∨ j≠11) : a i≠b j := by
  obtain ⟨c,hc,hc0,ht,n,hn,hn',e⟩ := orient hb j
  rw [← e]
  by_cases h : n=0
  · obtain ⟨hl,f,hf,h0,h1,_,he⟩ := p
    rw [h,Nat.cast_zero,hc0,← he]
    exact S.avoid ha hf h0 (h1 ▸ ha1) (h1 ▸ ha19) hl (by omega) i (by omega)
  have q := hc.span 0 (show 0<n by omega)
  rw [zero_add,zero_add,hc0] at q
  have hne : v≠c 1 := by
    rcases ht with ⟨h,_⟩|⟨h,_⟩ <;> rw [h] <;> assumption
  obtain ⟨hl,f,hf,h0,h1,_,he⟩ := p.append q hne
  rw [← he]
  exact S.avoid ha hf h0 (h1 ▸ ha1) (h1 ▸ ha19) hl (by omega) i (by omega)

theorem apart [Fintype V] [DecidableRel G.Adj] (S : Sparse G)
    (hd : ∀ x, G.degree x=3) (ha : Good G a) (hb : Good G b)
    (p : Span G (a 0) u v (b 0) d) (hl : d ≤ 2)
    (ha1 : u≠a 1) (ha19 : u≠a 21) (hb1 : v≠b 1) (hb19 : v≠b 21) :
    Disjoint (Set.range a) (Set.range b) := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨i,rfl⟩ ⟨j,e⟩
  have H := S.near ha hb p hl ha1 ha19 hb1 hb19
  by_cases h : i≠11 ∨ j≠11
  · exact H i j h e.symm
  push Not at h
  obtain ⟨rfl,rfl⟩ := h
  have b9 : G.Adj (a 11) (b 10) := e ▸ (hb.step 10).symm
  have b11 : G.Adj (a 11) (b 12) := e ▸ hb.step 11
  have a9 : G.Adj (a 11) (a 10) := (ha.step 10).symm
  have a11 : G.Adj (a 11) (a 12) := ha.step 11
  rcases three hd a9 a11 b9 b11 (ha.inj.ne (by decide)) (H 10 10 (by decide))
      (H 12 10 (by decide)) with h|h|h
  · exact H 10 12 (by decide) h.symm
  · exact H 12 12 (by decide) h.symm
  · exact hb.inj.ne (by decide : (12:Fin 22) ≠ 10) h

end Sparse
end TwentyTwo
#print axioms TwentyTwo.Sparse.apart
