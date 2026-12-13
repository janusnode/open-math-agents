import G22Line
open Fin.NatCast
open SimpleGraph

namespace TwentyTwo.Labels
variable {V : Type} {G : SimpleGraph V}
variable {base : Line} {d : Bool} {f : Letter → V → V} {a : Ring V} {l : Line}

/-- A candidate whose first n labels are lexicographically minimal. -/
def Minimal (G : SimpleGraph V) (d : Bool) (base l : Line) (n : ℕ) :=
  ∀ m, Candidate G d base m → ∀ k : Index, k.val < n →
    (∀ j : Index, j.val < k.val → m j=l j) → l k ≤ m k

lemma choose_minimum (c : Candidate G d base l) (n : ℕ) (hn : n ≤ 22) :
    ∃ m, Candidate G d base m ∧ Minimal G d base m n := by
  classical
  induction n with
  | zero => exact ⟨l,c,fun _ _ _ hk => (Nat.not_lt_zero _ hk).elim⟩
  | succ n ih =>
    obtain ⟨m,cm,lm⟩ := ih (by omega)
    let j : Index := ⟨n,by omega⟩
    let S := Finset.univ.filter fun p : Line =>
      Candidate G d base p ∧ ∀ i : Index, i.val<n → p i=m i
    have mem (p : Line) : p ∈ S ↔ Candidate G d base p ∧ ∀ i : Index, i.val<n → p i=m i :=
      by simp [S]
    obtain ⟨p,hp,lp⟩ := S.exists_min_image (fun p => p j)
      ⟨m,(mem m).mpr ⟨cm,fun _ _ => rfl⟩⟩
    obtain ⟨cp,ep⟩ := (mem p).mp hp
    refine ⟨p,cp,?_⟩
    intro q cq k hk e
    by_cases h : k.val<n
    · rw [ep k h]
      exact lm q cq k h (fun i hi => (e i hi).trans (ep i (by omega)))
    · have eq : k=j := Fin.ext (by change k.val=n; omega)
      subst k
      exact lp q ((mem q).mpr ⟨cq,fun i hi => (e i hi).trans (ep i hi)⟩)

def till (l : Line) (n : ℕ) := (letters l).take n

lemma read_till (i : Index) (n : ℕ) (h : i.val < (till l n).length) :
    read (till l n) i = l i := by
  unfold till at h ⊢
  rw [read,List.getElem?_eq_getElem h,List.getElem_take]
  change (letters l)[i.val]'(show i.val < 22 from i.isLt) = l i
  fin_cases i <;> rfl

lemma orient_till (z : ℕ) (i : Index) (n : ℕ)
    (h : (slot z i).val < (till l n).length) :
    orient d (read (till l n)) z i = orient d l z i := by
  unfold orient
  rw [read_till _ _ h]

lemma no_earlier (A : Candidate G d base l) (M : Minimal G d base l 22) (n z : ℕ)
    (r : Fin 6) (k : Index) : earlier d (till l n) z r k ≠ true := by
  intro h
  simp only [earlier,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range] at h
  obtain ⟨⟨hk,hh,lt⟩,eq⟩ := h
  rw [orient_till _ _ _ hh,read_till _ _ hk] at lt
  apply (not_lt_of_ge (M _ (A.move z r) k k.isLt ?_)) lt
  intro i hi
  obtain ⟨a,b⟩ := eq i.val hi
  have e : (i.val : Index) = i := by simp
  rw [e] at a b
  rw [orient_till _ _ _ a,read_till _ _ (hi.trans hk)] at b
  exact b

lemma no_clash (A : Face G d f a l) (hg : Girth G) (h32 : ¬SimpleGraph.cycleGraph 32 ⊑ G)
    (n z y : ℕ) : clash d (till l n) z y ≠ true := by
  intro h
  simp only [clash,eight,Bool.and_eq_true,decide_eq_true_eq] at h
  unfold conflict at h
  obtain ⟨⟨⟨e0,e1,e2,e3,e4,e5,e6,e7⟩,f0,f1,f2,f3,f4,f5,f6,f7⟩,c⟩ := h
  rw [orient_till _ _ _ e0,orient_till _ _ _ e1,orient_till _ _ _ e2,orient_till _ _ _ e3,
    orient_till _ _ _ e4,orient_till _ _ _ e5,orient_till _ _ _ e6,orient_till _ _ _ e7,
    orient_till _ _ _ f0,orient_till _ _ _ f1,orient_till _ _ _ f2,orient_till _ _ _ f3,
    orient_till _ _ _ f4,orient_till _ _ _ f5,orient_till _ _ _ f6,orient_till _ _ _ f7] at c
  obtain ⟨b,B⟩ := A.rebase z
  obtain ⟨u,U⟩ := A.rebase y
  exact B.no_conflict U hg h32 c

lemma no_complete (A : Face G d f a l) {test : Test}
    (np : ∀ z, test (letters l) z ≠ true)
    (n z : ℕ) : complete test d (till l n) z ≠ true := by
  intro h
  rw [complete,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨len,t⟩ := h
  have ll : (letters l).length=22 := rfl
  unfold till at len t
  rw [List.length_take,ll] at len
  rw [List.take_of_length_le (show (letters l).length ≤ n by omega),
      admissible A.forward] at t
  exact np z (by simpa using t)

lemma next_prefix (A : Face G d f a l) (i : Index) (hi : i.val < 21) :
    ∃ b, extend d (till l (i.val+1)) b = till l (i.val+2) := by
  have h : (till l (i.val+1)).getLastD 0=l i := by
    clear hi
    fin_cases i <;> rfl
  have ht : till l (i.val+2) = till l (i.val+1) ++ [l (i+1)] := by
    fin_cases i <;> first | rfl | exact (lt_irrefl 21 hi).elim
  rw [ht]
  rcases next_choices _ _ _ (A.forward i) with x|x
  · exact ⟨false,by rw [extend,h,x]⟩
  · exact ⟨true,by rw [extend,h,x]⟩

end TwentyTwo.Labels
