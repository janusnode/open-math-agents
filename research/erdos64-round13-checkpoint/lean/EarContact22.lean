import Meet22
/-!
# Maximal common path of two separated ears

Choose the least radial index shared with the second ear. Cubicity gives
a common edge there and four-edge uniqueness bounds the common length
by three. The two radial positions are kept independent.
-/
open SimpleGraph Function
open Fin.NatCast
open scoped Classical
namespace TwentyTwo
variable {V : Type} {G : SimpleGraph V} {a b c : Ring V} {B : Fin 22 → Ring V}
variable {i p q : Fin 22} {u : Bool} {t : ℕ}

def sense (u : Bool) (b : Ring V) := if u then mirror b else b

lemma Good.sense (gb : Good G b) (u : Bool) : Good G (TwentyTwo.sense u b) := by
  cases u
  · exact gb
  · exact gb.mirror

def Contact (G : SimpleGraph V) (B : Fin 22 → Ring V) (i : Fin 22)
    (p q : Fin 22) (u : Bool) (t : ℕ) : Prop :=
  Hub G (atIndex (B 0) p) (atIndex (sense u (B i)) q) t

variable [Fintype V] [DecidableRel G.Adj]

lemma Calm.extend (H : Calm G) (gb : Good G b) (gc : Good G c)
    (e : b 0=c 0) (h : b 1=c 1) (z : b 21≠c 21) :
    ∃ t : ℕ, 1 ≤ t ∧ t ≤ 3 ∧ Hub G b c t := by
  by_cases j : b 2=c 2
  · by_cases k : b 3=c 3
    · exact ⟨3,by decide,by decide,gb,gc,e,k,z,fun l => z (congrFun (H.u b c gb gc e h j k l) 21)⟩
    · exact ⟨2,by decide,by decide,gb,gc,e,j,z,k⟩
  · exact ⟨1,by decide,by decide,gb,gc,e,h,z,j⟩

lemma Corona.contact (h : Corona G a B) (H : Calm G) (hi : Far i)
    (m : ∃ r s, B 0 r=B i s) :
    ∃ p q u t, 1 ≤ t ∧ t ≤ 3 ∧ Contact G B i p q u t := by
  let P : ℕ → Prop := fun n => ∃ r s, r.val=n ∧ B 0 r=B i s
  have ex : ∃ n, P n := by
    obtain ⟨r,s,e⟩ := m
    exact ⟨_,_,_,rfl,e⟩
  obtain ⟨r,s,hr,e⟩ := Nat.find_spec ex
  obtain ⟨hr1,_,_,_⟩ := h.bounds H hi e
  have ne (j : Fin 22) : B 0 (21+r)≠B i j := by
    intro w
    have z : P (21+r).val := ⟨_,_,rfl,w⟩
    have l := Nat.find_min' ex z
    rw [Fin.val_add,show (21:Fin 22).val=21 by decide] at l
    omega
  have b := (h.atPos 0).good.atIndex r
  have c := (h.atPos i).good.atIndex s
  have e0 : atIndex (B 0) r 0=atIndex (B i) s 0 := by simpa [atIndex] using e
  have e1 : G.Adj (atIndex (B 0) r 0) (atIndex (B i) s 1) := e0.symm ▸ c.step 0
  have e2 : G.Adj (atIndex (B 0) r 0) (atIndex (B i) s 21) := e0.symm ▸ (c.step 21).symm
  rcases three H.hd (b.step 21).symm e1 e2 (b.step 0) (ne _) (ne _)
      (c.inj.ne (by decide)) with w|w|w
  · exact (b.inj.ne (by decide : (1:Fin 22)≠21) w).elim
  · obtain ⟨t,l,m,z⟩ := H.extend b c e0 w (ne _)
    exact ⟨r,s,false,t,l,m,z⟩
  · have d : atIndex (mirror (B i)) (20-s)=flip (atIndex (B i) s) := by
      funext j
      simp only [mirror,atIndex,flip]
      congr 1
      abel
    obtain ⟨t,l,m,z⟩ := H.extend b c.flip e0 w (ne _)
    refine ⟨r,20-s,true,t,l,m,?_⟩
    change Hub G _ (atIndex (mirror (B i)) (20-s)) t
    rw [d]
    exact z

lemma Contact.eq (w : Contact G B i p q u t) (H : Calm G) (ht : t ≤ 3)
    (r : ℕ) (hr : r≤t) : B 0 (p+↑r)=sense u (B i) (q+↑r) := by
  have m : Hub G (atIndex (B 0) p) (atIndex (sense u (B i)) q) t := w
  simpa only [atIndex,add_comm p (↑r : Fin 22),add_comm q (↑r : Fin 22)] using
    m.common H.hg (by omega) _ hr

lemma Contact.bounds (w : Contact G B i p q u t) (H : Calm G) (h : Corona G a B)
    (hi : Far i) (ht : t ≤ 3) :
    1 ≤ p.val ∧ p.val+t ≤ 19 ∧ 1 ≤ q.val ∧ q.val+t ≤ 19 := by
  have aux (r : ℕ) (hr : r ≤ t) :
      1 ≤ (p+↑r).val ∧ (p+↑r).val ≤ 19 ∧ 1 ≤ (q+↑r).val ∧ (q+↑r).val ≤ 19 := by
    have e := w.eq H ht r hr
    cases u
    · exact h.bounds H hi e
    · change B 0 (p+↑r)=B i (20-(q+↑r)) at e
      obtain ⟨l,m,n,s⟩ := h.bounds H hi e
      exact ⟨l,m,(by decide : ∀ z : Fin 22, 1≤(20-z).val → (20-z).val≤19 → 1≤z.val ∧ z.val≤19) _ n s⟩
  have z := aux 0 (by omega)
  simp only [Nat.cast_zero,add_zero] at z
  have v (j : Fin 22) (hj : j.val≤19) (hm : ∀ r : ℕ, r ≤ t → (j+↑r).val ≤ 19) :
      j.val+t≤19 := by
    by_contra! low
    have l := hm (20-j.val) (by omega)
    rw [Fin.val_add,Fin.val_natCast,Nat.mod_eq_of_lt (show 20-j.val<22 by omega),
      Nat.add_sub_of_le (by omega : j.val≤20)] at l
    omega
  exact ⟨z.1,v _ z.2.1 (fun r hr => (aux r hr).2.1),z.2.2.1,
    v _ z.2.2.2 (fun r hr => (aux r hr).2.2.2)⟩

end TwentyTwo
#print axioms TwentyTwo.Contact.bounds
