import Petal22

/-!
Three 22-cycles attached to a central 22-cycle along disjoint arcs of total
length twelve produce a 64-cycle, provided that the three exterior cycles
are pairwise vertex-disjoint. The arcs may have different lengths.
-/
open SimpleGraph Function
open Fin.NatCast
namespace TwentyTwo.Star
variable {V : Type} {G : SimpleGraph V}

/-- Path with prescribed endpoints. Its support excludes its final vertex. -/
def Strip (G : SimpleGraph V) (n : ℕ) (a b : V) (P : V → Prop) : Prop :=
  ∃ p : ℕ → V, p 0 = a ∧ p n = b ∧
    (∀ k, k < n → G.Adj (p k) (p (k+1))) ∧
    (∀ k, k < n → P (p k)) ∧
    (∀ k l, k < n → l < n → p k = p l → k = l)

variable {P Q : V → Prop} {a b c : V} {n m : ℕ}
lemma Strip.mono (h : Strip G n a b P) (e : ∀ v, P v → Q v) : Strip G n a b Q := by
  obtain ⟨p, s, t, adj, mem, inj⟩ := h
  exact ⟨p,s,t,adj,fun k hk => e _ (mem k hk),inj⟩

lemma Strip.glue (h : Strip G n a b P) (k : Strip G m b c Q)
    (apart : ∀ v, P v → Q v → False) : Strip G (n+m) a c (fun v => P v ∨ Q v) := by
  obtain ⟨p, ps, pt, padj, pmem, pinj⟩ := h
  obtain ⟨q, qs, qt, qadj, qmem, qinj⟩ := k
  let r (i : ℕ) := if i < n then p i else q (i-n)
  have left (i) (hi : i ≤ n) : r i = p i := by
    rcases hi.eq_or_lt with rfl|lt
    · simp [r,qs,pt]
    · exact if_pos lt
  have right (i) (hi : n ≤ i) : r i = q (i-n) := if_neg (by omega)
  refine ⟨r,(left 0 (Nat.zero_le _)).trans ps,by rw [right _ (by omega),Nat.add_sub_cancel_left,qt],
    ?_,?_,?_⟩
  · intro i hi
    by_cases he : i < n
    · rw [left _ (by omega),left _ (by omega)]
      exact padj i he
    · rw [right _ (by omega),right _ (by omega),show i+1-n=i-n+1 by omega]
      exact qadj _ (by omega)
  · intro i hi
    by_cases he : i < n
    · rw [left _ (by omega)]
      exact .inl (pmem i he)
    · rw [right _ (by omega)]
      exact .inr (qmem _ (by omega))
  · intro i j hi hj he
    by_cases il : i < n <;> by_cases jl : j < n
    · rw [left _ il.le,left _ jl.le] at he
      exact pinj i j il jl he
    · rw [left _ il.le,right _ (Nat.le_of_not_gt jl)] at he
      exact (apart _ (pmem i il) (he.symm ▸ qmem (j-n) (by omega))).elim
    · rw [right _ (Nat.le_of_not_gt il),left _ jl.le] at he
      exact (apart _ (pmem j jl) (he ▸ qmem (i-n) (by omega))).elim
    · rw [right _ (Nat.le_of_not_gt il),right _ (Nat.le_of_not_gt jl)] at he
      have := qinj _ _ (by omega) (by omega) he
      omega

lemma Strip.ring [NeZero n] (h : Strip G n a a P) (hn : 1 < n) : cycleGraph n ⊑ G := by
  obtain ⟨p, ps, pt, padj, _, pinj⟩ := h
  apply makeCycle (fun i => p i.val)
  · exact fun i j e => Fin.ext (pinj _ _ i.isLt j.isLt e)
  · intro i
    have ht := padj i.val i.isLt
    rw [Fin.val_add, show (1 : Fin n).val = 1 from Nat.mod_eq_of_lt hn]
    by_cases hc : i.val + 1 < n
    · rwa [Nat.mod_eq_of_lt hc]
    · have hh : i.val+1=n := by omega
      rw [hh, Nat.mod_self, ps]
      rwa [hh,pt] at ht

variable {A B C D : Ring V} {i j k : Fin 22} {x y z d e f : ℕ}

/-- A segment of the central cycle together with the exterior of B. -/
def Zone (A B : Ring V) (i : Fin 22) (m : ℕ) (v : V) : Prop :=
  (∃ q : ℕ, q < m ∧ v = A (i+↑q)) ∨ ((∀ r, v ≠ A r) ∧ ∃ r, v = B r)

lemma cast_inj {r s : ℕ} (hr : r < 22) (hs : s < 22) (e : (r : Fin 22) = ↑s) : r = s := by
  simpa [Fin.val_natCast, Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt hs] using congrArg Fin.val e

lemma Zone.apart (ha : Good G A) (gap : j = i+↑d) (hlen : x ≤ d ∧ d+y ≤ 22)
    (far : ∀ r s, B r = C s → ∃ t, C s = A t) :
    ∀ v, Zone A B i x v → Zone A C j y v → False := by
  rintro v (⟨u,hu,rfl⟩|⟨ov,t,hv⟩) (⟨w,hw,he⟩|⟨ow,s,hs⟩)
  · rw [gap,add_assoc,← Nat.cast_add] at he
    have := cast_inj (r:=u) (s:=d+w) (by omega) (by omega) (add_left_cancel (ha.inj he))
    omega
  · exact ow _ rfl
  · exact ov _ he
  · obtain ⟨r,hr⟩ := far t s (hv.symm.trans hs)
    exact ov r (hs.trans hr)

lemma Petal.exterior (h : Petal G A i x B) (hg : Girth G) :
    Strip G (22-x) (A i) (A (i+↑x)) (Zone A B i 1) := by
  have hx := h.le
  have e : -((↑(22-x)) : Fin 22) = ↑x := by
    have sum : (↑(22-x) : Fin 22) + ↑x = 0 := by
      rw [← Nat.cast_add,Nat.sub_add_cancel (by omega : x ≤ 22)]
      decide
    rw [eq_neg_of_add_eq_zero_left sum,neg_neg]
  refine ⟨fun p => B (-↑p),?_,?_,?_,?_,?_⟩
  · simpa using h.common 0 (by omega)
  · simpa only [e] using h.common x le_rfl
  · intro u _
    simpa [TwentyTwo.flip] using h.b.flip.step (↑u)
  · intro u hu
    by_cases uz : u = 0
    · exact .inl ⟨0, by decide, by simpa [uz] using h.common 0 (by omega)⟩
    right
    refine ⟨fun v he => ?_,_,rfl⟩
    have ht := (h.only hg he).1
    have hv : (u : Fin 22).val = u := Nat.mod_eq_of_lt (by omega)
    rw [Fin.val_neg, hv, if_neg (show (u : Fin 22) ≠ 0 by omega)] at ht
    omega
  · intro u v hu hv he
    exact cast_inj (by omega) (by omega) (neg_injective (h.b.inj he))

lemma gapPath (ha : Good G A) (i : Fin 22) (hd : d ≤ 22) :
    Strip G d (A i) (A (i+↑d)) (Zone A A i d) := by
  refine ⟨fun p => A (i+↑p),by simp,rfl,?_,fun u hu => .inl ⟨u,hu,rfl⟩,?_⟩
  · intro u _
    simpa [add_assoc] using ha.step (i+↑u)
  · intro u v hu hv he
    exact cast_inj (by omega) (by omega) (add_left_cancel (ha.inj he))

lemma Petal.detour (h : Petal G A i x B) (hg : Girth G) (gap : j = i+↑(x+d))
    (hd : x+d ≤ 22) : Strip G (22-x+d) (A i) (A j) (Zone A B i (x+d)) := by
  have hx := h.pos
  rw [gap,Nat.cast_add,← add_assoc]
  apply ((h.exterior hg).glue (gapPath h.a (i+↑x) (show d ≤ 22 by omega))
    (Zone.apart h.a (d:=x) rfl ⟨hx,hd⟩ (fun _ s _ => ⟨s,rfl⟩))).mono
  rintro v ((⟨q,hq,he⟩|h1)|(⟨q,hq,he⟩|⟨ov,t,ht⟩))
  · exact .inl ⟨q,by omega,he⟩
  · exact .inr h1
  · exact .inl ⟨x+q,by omega,by simpa [Nat.cast_add,add_assoc] using he⟩
  · exact (ov t ht).elim

theorem star64 (hg : Girth G)
    (hB : Petal G A i x B) (hC : Petal G A j y C) (hD : Petal G A k z D)
    (ij : j = i+↑(x+d)) (jk : k = j+↑(y+e))
    (width : x+y+z = 12) (gaps : d+e+f = 10)
    (bc : ∀ r s, B r ≠ C s) (bd : ∀ r s, B r ≠ D s) (cd : ∀ r s, C r ≠ D s) :
    cycleGraph 64 ⊑ G := by
  have ik : k = i+↑(x+d+(y+e)) := by rw [jk,ij,add_assoc,← Nat.cast_add]
  have ki : i = k+↑(z+f) := by
    rw [ik,add_assoc,← Nat.cast_add,show x+d+(y+e)+(z+f)=22 by omega]
    simp
  have p := hB.detour hg ij (by omega)
  have q := hC.detour hg jk (by omega)
  have r := hD.detour hg ki (by omega)
  have pq := p.glue q (Zone.apart hB.a ij (by omega) (fun u v h => (bc u v h).elim))
  have pqr := pq.glue r (fun v e1 e2 => e1.elim
    (fun e3 => Zone.apart hB.a ik (by omega) (fun u w h => (bd u w h).elim) v e3 e2)
    (fun e3 => Zone.apart hB.a jk (by omega) (fun u w h => (cd u w h).elim) v e3 e2))
  rw [show 22-x+d+(22-y+e)+(22-z+f)=64 by omega] at pqr
  exact pqr.ring (by decide)
end TwentyTwo.Star
