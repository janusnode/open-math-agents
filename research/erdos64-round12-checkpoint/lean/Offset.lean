import Select
/-!
# Offsetting two nonmatching runs to make a choice of exits
-/
open SimpleGraph Function
open Fin.NatCast
namespace Twenty.Ports.Run
variable {V : Type} {G : SimpleGraph V} {M : V → V}
variable {a b : Ring V} {r n : ℕ}
variable [Fintype V] [DecidableRel G.Adj]
variable (S : Setting G M)
include S

lemma gapMap (g : G ≃g G) (h : Gap M a r) : Gap M (g ∘ a) r :=
  ⟨h.lo,(match_map S g _).mpr h.first,
    fun i hi hi' => (match_map S g _).not.mpr (h.inside i hi hi'),
    (match_map S g _).mpr h.last⟩

theorem offset (ga : Good G a) (gb : Good G b) (n0 : 0<n)
    (fa : Free M a n) (fb : Free M b n)
    (left : ¬ (Mark M a 19 ↔ Mark M b 19))
    (right : ¬ (Mark M a ↑n ↔ Mark M b ↑n)) :
    ∃ g : G ≃g G, Hub G a (g ∘ b) n := by
  obtain ⟨g,eq⟩ := along S ga gb fa fb n0
  have e0 : a 0=g (b 0) := eq 0 (by omega)
  refine ⟨g,ga,gb.map g,e0,eq n le_rfl,?_,?_⟩
  · intro e
    apply left
    rw [← match_map S g (a:=b) 19]
    change (a 0=M (a 19)) ↔ (g (b 0)=M ((g ∘ b) 19))
    rw [e0,e]
  · intro e
    apply right
    rw [← match_map S g (a:=b) (↑n)]
    unfold Mark
    rw [e]
    exact by simp only [comp_apply,eq n le_rfl]

lemma offChoice (ga : Good G a) (gb : Good G b) (g : Gap M b r)
    (hr : 5≤r) (hr' : r≤6) (hn : 0<n) (fa : Free M a n)
    (i : ℕ) (hi : 1 ≤ i) (hi' : i+n < r)
    (left : ¬ (Mark M a 19 ↔ Mark M b (↑(i-1:ℕ))))
    (right : ¬ (Mark M a ↑n ↔ Mark M b (↑(i+n:ℕ)))) :
    Choice G a n := by
  have fb : Free M (atIndex b ↑i) n := by
    intro j hj
    rw [rotMark,← Nat.cast_add]
    exact g.inside _ (by omega) (by omega)
  have l : ¬ (Mark M a 19 ↔ Mark M (atIndex b ↑i) 19) := by
    have e : (19:Fin 20)+ ↑i = ↑(i-1:ℕ) := by
      rw [show i=(i-1)+1 by omega,Nat.cast_add,Nat.cast_one]
      rw [Nat.add_sub_cancel,show (19:Fin 20)= -1 by decide]
      abel
    rw [rotMark,e];exact left
  have rr : ¬ (Mark M a ↑n ↔ Mark M (atIndex b ↑i) ↑n) := by
    rw [rotMark,add_comm,← Nat.cast_add];exact right
  obtain ⟨f,hub⟩ := offset S ga (gb.atIndex _) hn fa fb l rr
  have v : (↑i:Fin 20).val=i := by rw [Fin.val_natCast,Nat.mod_eq_of_lt (by omega)]
  exact chooseFrom S (a:=f ∘ b) (i:=↑i) hub (gapMap S f g) hr hr' (by omega) (by omega)

theorem prefixChoice (h : Has G M r) (hr : 5≤r) (hr' : r≤6)
    (ga : Good G a) (hn : 0<n) (hn' : n+2 < r)
    (fa : Free M a n) (l : Mark M a 19) (q : ¬Mark M a ↑n) :
    Choice G a n := by
  obtain ⟨b,gb,g⟩ := h
  apply offChoice S ga gb g hr hr' hn fa (r-1-n) (by omega) (by omega)
  · exact fun e => g.inside _ (by omega) (by omega) (e.mp l)
  · intro e
    apply q
    apply e.mpr
    rw [Nat.sub_add_cancel (by omega : n≤r-1)]
    have eq : ((↑(r-1:ℕ)):Fin 20) = ↑r-1 := by
      apply eq_sub_iff_add_eq.mpr
      rw [← Nat.cast_succ,show (r-1).succ=r by omega]
    rw [eq]
    exact g.last

theorem suffixChoice (h : Has G M r) (hr : 5≤r) (hr' : r≤6)
    (ga : Good G a) (hn : 0<n) (hn' : n+2 < r)
    (fa : Free M a n) (l : ¬ Mark M a 19) (q : Mark M a ↑n) :
    Choice G a n := by
  obtain ⟨b,gb,g⟩ := h
  apply offChoice S ga gb g hr hr' hn fa 1 le_rfl (by omega)
  · exact fun e => l (e.mpr g.first)
  · exact fun e => g.inside _ (by omega) (by omega) (e.mp q)

end Twenty.Ports.Run
#print axioms Twenty.Ports.Run.prefixChoice
#print axioms Twenty.Ports.Run.suffixChoice
