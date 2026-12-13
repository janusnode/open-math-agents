import Splay
import NoTheta
/-!
# A choice of two detours

A path of at most three edges joins an attachment point on two
alternative faces to the origin of a third face. A contact on the
third face must lie in its five central positions. If both alternatives
touched, these positions would give a forbidden short connection.
-/
open SimpleGraph Function
open Fin.NatCast
namespace Twenty.Ports.Run
variable {V : Type} {G : SimpleGraph V} {M : V → V}
variable {a b c : Ring V} {r n : ℕ}
variable {x y u v : V}

def Near (G : SimpleGraph V) (a c : Ring V) :=
  ∃ (u v : V) (d : ℕ), d ≤ 3 ∧ Span G (a 0) u v (c 0) d ∧
    u≠a 1 ∧ u≠a 19 ∧ v≠c 1 ∧ v≠c 19

lemma reverse (P : Span G x u v y n) : Span G y v u x n := by
  obtain ⟨hn,p,hp,h0,h1,he,hy⟩ := P
  refine ⟨hn,fun i => p (n-i),⟨?_,?_⟩,?_,he,?_,?_⟩
  · intro i hi
    rw [show n-i=n-(i+1)+1 by omega]
    exact (hp.step _ (by omega)).symm
  · intro i hi
    rw [show n-i=n-(i+2)+2 by omega]
    exact (hp.nb _ (by omega)).symm
  · simpa using hy
  · dsimp only; rwa [show n-(n-1)=1 by omega]
  · dsimp only; rwa [Nat.sub_self]

lemma Near.symm (h : Near G a c) : Near G c a := by
  obtain ⟨_,_,_,d,P,hu,hv,hx,hy⟩ := h
  exact ⟨_,_,_,d,reverse P,hx,hy,hu,hv⟩

lemma zeroArc (ga : Good G a) (j : Fin 20) :
    ∃ q : Ring V, Good G q ∧ q 0=a 0 ∧
      (q 1=a 1 ∨ q 1=a 19) ∧ ∃ k : ℕ, k ≤ 10 ∧ q ↑k=a j := by
  by_cases h : j.val ≤ 10
  · exact ⟨_,ga,rfl,Or.inl rfl,j.val,h,by simp⟩
  · exact ⟨_,ga.flip,rfl,Or.inr rfl,(-j).val,
      (by decide : ∀ j : Fin 20, ¬ j.val≤10 → (-j).val≤10) j h, by simp [flip]⟩

variable [Fintype V] [DecidableRel G.Adj]
variable (S : Setting G M) (H : Hits G M)
include S H

lemma exterior (ga : Good G a) (P : Span G (a 0) u v x n)
    (d : n ≤ 10) (h1 : u≠a 1) (h9 : u≠a 19) : x ∉ Set.range a := by
  rintro ⟨j,rfl⟩
  obtain ⟨q,gq,s,t,k,l,e⟩ := zeroArc ga j
  obtain ⟨hn,p,hp,h0,hp1,he,hy⟩ := P
  have nn : p 1≠q 1 := by rw [hp1];rcases t with h|h <;> rw [h] <;> assumption
  have hh : 20 ≤ n+k := by
    by_contra! sm
    by_cases z : k=0
    · rw [z,Nat.cast_zero,s] at e
      exact hp.ne S.hg hn (by omega) (h0.trans (e.trans hy.symm))
    exact Path.fork S.hg hp (gq.path k) (h0.trans s.symm) nn hn (by omega) sm (hy.trans e.symm)
  have hh' : j=10 := by
    by_contra nj
    obtain ⟨q,gq,eq,hq,k,hk,eq'⟩ :
        ∃ q, Good G q ∧ q 0=a 0 ∧ (q 1=a 1 ∨ q 1=a 19) ∧
        ∃ k : ℕ, k<10 ∧ q ↑k=a j := by
      by_cases h : j.val < 10
      · exact ⟨a,ga,rfl,Or.inl rfl,j.val,h,by simp⟩
      · exact ⟨_,ga.flip,rfl,Or.inr rfl,(-j).val,
          (by decide : ∀ j : Fin 20, ¬ j.val<10 → j≠10 → (-j).val<10) j h nj,by simp [flip]⟩
    have ne : p 1≠q 1 := by rw [hp1];rcases hq with h|h <;> rw [h] <;> assumption
    by_cases z : k=0
    · rw [z,Nat.cast_zero,eq] at eq'
      exact hp.ne S.hg hn (by omega) (h0.trans (eq'.trans hy.symm))
    exact Path.fork S.hg hp (gq.path k) (h0.trans eq.symm) ne hn (by omega) (by omega) (hy.trans eq'.symm)
  subst j
  have N : n=10 := by omega
  subst n
  exact noTheta S H hp (ga.path 10) (ga.flip.path 10) h0 h0 hy hy
    (hp1 ▸ h1) (hp1 ▸ h9) (ga.inj.ne (by decide : (1:Fin 20)≠19))

lemma leftBand (ga : Good G a) (gc : Good G c) (N : Near G a c)
    {j : Fin 20} (hj : j.val ≤ 7) : c j ∉ Set.range a := by
  obtain ⟨u,v,d,hd,P,h1,h9,g1,_⟩ := N
  by_cases z : j=0
  · rw [z];exact exterior S H ga P (by omega) h1 h9
  have Q := gc.span 0 (show 0 < j.val by omega)
  rw [zero_add,Fin.cast_val_eq_self,zero_add] at Q
  exact exterior S H ga (P.append Q g1) (by omega) h1 h9

lemma band (ga : Good G a) (gc : Good G c) (N : Near G a c)
    (j : Fin 20) (e : c j ∈ Set.range a) : 8 ≤ j.val ∧ j.val ≤ 12 := by
  have lo : 8 ≤ j.val := by by_contra! h;exact leftBand S H ga gc N (by omega) e
  refine ⟨lo,?_⟩
  by_contra! h
  have N' : Near G a (flip c) := by
    obtain ⟨u,v,d,hd,P,h1,h9,g1,g9⟩ := N
    exact ⟨_,_,_,hd,P,h1,h9,g9,g1⟩
  apply leftBand S H ga gc.flip N' (j := -j)
    ((by decide : ∀ j : Fin 20, 12 < j.val → (-j).val≤7) j h)
  simpa [flip] using e

lemma avoid (h : Hub G a b r) (hr : 5≤r) (hr' : r≤6) (gc : Good G c)
    {i : Fin 20} (hi : i.val≤r)
    (N : Near G (atIndex a i) c) (N' : Near G (atIndex b i) c) :
    Disjoint (Set.range a) (Set.range c) ∨ Disjoint (Set.range b) (Set.range c) := by
  have sep (k : Fin 20) (hk : k.val≤r) : a k ∉ Set.range c := by
    intro he
    have J := (band S H gc (h.ga.atIndex i) N.symm (k-i) (by simpa [atIndex] using he)).1
    have K := (band S H gc (h.ga.atIndex i) N.symm (k-i) (by simpa [atIndex] using he)).2
    exact (by decide : ∀ i k : Fin 20, i.val≤6 → k.val≤6 →
      8≤(k-i).val → (k-i).val≤12 → False) i k (by omega) (by omega) J K
  by_contra! trouble
  obtain ⟨x,hx,j,rfl⟩ := Set.not_disjoint_iff.mp trouble.1
  obtain ⟨y,hy,k,rfl⟩ := Set.not_disjoint_iff.mp trouble.2
  have L := band S H (h.ga.atIndex i) gc N j (by rw [Any.rot_range];exact hx)
  have R := band S H (h.gb.atIndex i) gc N' k (by rw [Any.rot_range];exact hy)
  rcases le_total j.val k.val with hj|hk
  · exact bridge S.hg h hr hr' gc sep j.val k.val (by omega) hj (by omega)
      (by simpa using hx) (by simpa using hy)
  · have sep' (p : Fin 20) (hp : p.val≤r) : b p ∉ Set.range c := by
      have eq := h.common S.hg (by omega) p.val hp
      rw [Fin.cast_val_eq_self] at eq
      rw [← eq];exact sep p hp
    exact bridge S.hg h.symm hr hr' gc sep' k.val j.val (by omega) hk (by omega)
      (by simpa using hy) (by simpa using hx)

end Twenty.Ports.Run
#print axioms Twenty.Ports.Run.avoid
