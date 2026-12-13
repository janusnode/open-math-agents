import Any20Chain

open SimpleGraph Function
open Fin.NatCast
open scoped Classical
namespace Twenty.Any
variable {V : Type} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]


omit [Fintype V] [DecidableRel G.Adj] in
lemma first_entrance (A B : Face G) (hne : ¬ A.car ⊆ B.car)
    (hm : ∃ x, x ∈ A.car ∧ x ∈ B.car) :
    ∃ i : Fin 20, A.c i ∈ B.car ∧ A.c (i-1) ∉ B.car := by
  by_contra! h
  obtain ⟨_,⟨i,rfl⟩,hi⟩ := hm
  have go (n : ℕ) : A.c (i-↑n) ∈ B.car := by
    induction n with
    | zero => simpa using hi
    | succ n ih =>
      rw [Nat.cast_succ,← sub_sub]
      exact h _ ih
  apply hne
  rintro _ ⟨j,rfl⟩
  simpa using go (i-j).val

lemma start_common (hd : ∀ x, G.degree x=3) (A B : Face G) (hne : ¬ A.car ⊆ B.car)
    (hm : ∃ x, x ∈ A.car ∧ x ∈ B.car) :
    ∃ C D : Face G, C.car=A.car ∧ D.car=B.car ∧ C.c 0=D.c 0 ∧ C.c 1=D.c 1 ∧
      C.c 19≠D.c 19 := by
  obtain ⟨i,⟨j,hj⟩,hout⟩ := first_entrance A B hne hm
  let C : Face G := ⟨_, A.ok.atIndex i⟩
  let D : Face G := ⟨_, B.ok.atIndex j⟩
  have hC : C.car=A.car := rot_range _ _
  have hD : D.car=B.car := rot_range _ _
  have h0 : C.c 0 = D.c 0 := by simpa [C,D,atIndex] using hj.symm
  have ne (k : Fin 20) : C.c 19 ≠ D.c k := by
    intro he
    apply hout
    rw [← hD]
    exact ⟨k, by simpa [C,atIndex,show (19:Fin 20)= -1 by decide,sub_eq_neg_add] using he.symm⟩
  have adj : G.Adj (C.c 0) (D.c 1) := by rw [h0];exact D.ok.step 0
  have adj' : G.Adj (C.c 0) (D.c 19) := by rw [h0];exact (D.ok.step 19).symm
  rcases three hd adj adj' (C.ok.step 19).symm (C.ok.step 0)
      (D.ok.inj.ne (by decide)) (ne 1).symm (ne 19).symm with h1|h1|h1
  · exact ⟨C,D,hC,hD,h0,h1,ne 19⟩
  · exact ⟨C,⟨_,D.ok.flip⟩,hC,(flip_range _).trans hD,h0,h1,ne 1⟩
  · exact (C.ok.inj.ne (by decide : (1:Fin 20) ≠ 19) h1).elim

lemma overlap (hd : ∀ x, G.degree x=3) (hg : Girth G) (A B : Face G) (hne : ¬ A.car ⊆ B.car)
    (hm : ∃ x, x ∈ A.car ∧ x ∈ B.car) :
    ∃ (C D : Face G) (w : Fin 10), C.car=A.car ∧ D.car=B.car ∧
      (∀ i : Fin 20, i.val ≤ 1+w.val → C.c i = D.c i) ∧
      ∀ i : Fin 20, C.c i ∈ D.car → i.val ≤ 1+w.val := by
  obtain ⟨C,D,hC,hD,h0,h1,h19⟩ := start_common hd A B hne hm
  have h : ∃ i : ℕ, C.c ↑i ≠ D.c ↑i := by
    refine ⟨11,?_⟩
    exact C.ok.flip.apart D.ok.flip hg h0 h19 9 9 (by decide) (by decide) (by decide)
  let k := Nat.find h
  have he : C.c ↑k ≠ D.c ↑k := Nat.find_spec h
  have hk : 2 ≤ k := by
    by_contra! hn
    rcases (show k=0 ∨ k=1 by omega) with e|e
    · rw [e] at he;exact he h0
    · rw [e] at he;exact he h1
  have hl : k ≤ 11 := Nat.find_min' h
    (C.ok.flip.apart D.ok.flip hg h0 h19 9 9 (by decide) (by decide) (by decide))
  let j : Fin 20 := ⟨k-1,by omega⟩
  have hit (i : Fin 20) (hi : i.val ≤ j.val) : C.c i=D.c i := by
    by_contra hn
    exact Nat.find_min h (m:=i.val) (by change _ < k; unfold j at hi; simp at hi; omega) (by simpa)
  have hj : j+1=(k : Fin 20) := by
    change (⟨k-1,_⟩ : Fin 20)+1=_
    apply Fin.ext
    rw [Fin.val_add,Fin.val_natCast,show (1:Fin 20).val=1 by rfl]
    simp [Nat.sub_add_cancel (by omega : 1 ≤ k)]
  have ho : 0 < j.val := by unfold j; simp; omega
  have hj' : j.val ≤ 10 := by unfold j;simp;omega
  let w : Fin 10 := ⟨j.val-1,by omega⟩
  have hw : 1+w.val=j.val := by unfold w;simp;omega
  refine ⟨C,D,w,hC,hD,by rw [hw];exact hit,?_⟩
  rintro i ⟨l,e⟩
  rw [hw]
  by_contra! hi
  have hll : j.val < l.val := by
    by_contra! h
    exact hi.not_ge ((C.ok.inj ((hit l h).trans e)) ▸ h)
  by_cases hh : i.val+l.val > 20
  · obtain ⟨h1,h2,h3⟩ := (by decide : ∀ i l : Fin 20, i.val+l.val > 20 →
        -i ≠ 0 ∧ -l ≠ 0 ∧ (-i).val+(-l).val < 20) i l hh
    exact C.ok.flip.apart D.ok.flip hg h0 h19 _ _ h1 h2 h3 (by simpa [flip] using e.symm)
  · have h1 : atIndex C.c j 1 ≠ atIndex D.c j 1 := by simpa [atIndex,add_comm 1 j,hj]
    obtain ⟨h2,h3,h4⟩ := (by decide +kernel : ∀ i l j : Fin 20, j.val < i.val →
      j.val < l.val → ¬i.val+l.val>20 → 0 < j.val →
      i-j≠0 ∧ l-j≠0 ∧ (i-j).val+(l-j).val<20) i l j hi hll hh ho
    apply (C.ok.atIndex j).apart (D.ok.atIndex j) hg
      (by simpa [atIndex] using hit j le_rfl) h1 _ _ h2 h3 h4
    simpa [atIndex] using e.symm

end Twenty.Any
