import OddActualExtension

/-! Equality of finite label supports implies equality of actual ranges.
No graph-theoretic exclusion or ambient cardinality premise is needed. -/
namespace OddContact
open SimpleGraph Function

def cycleCodeSupport (n : ℕ) (c : List ℕ) : Finset ℕ :=
  Finset.univ.image (codeAt c : Fin (n+3) → ℕ)

theorem range_eq_of_code_support_eq {V : Type*} {r s : ℕ}
    (F : ℕ → V) (a : Fin r → ℕ) (b : Fin s → ℕ)
    (A : Fin r → V) (B : Fin s → V)
    (hA : ∀ i, A i = F (a i)) (hB : ∀ j, B j = F (b j))
    (hs : Finset.univ.image a = Finset.univ.image b) :
    Set.range A = Set.range B := by
  ext v
  constructor
  · rintro ⟨i,hi⟩
    have hc : a i ∈ Finset.univ.image a := Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
    rw [hs] at hc
    obtain ⟨j,_,hj⟩ := Finset.mem_image.mp hc
    exact ⟨j,(hB j).trans ((congrArg F hj).trans ((hA i).symm.trans hi))⟩
  · rintro ⟨j,hj⟩
    have hc : b j ∈ Finset.univ.image b := Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩
    rw [←hs] at hc
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hc
    exact ⟨i,(hA i).trans ((congrArg F hi).trans ((hB j).symm.trans hj))⟩

theorem code_support_ne_of_range_ne {V : Type*} {r s : ℕ}
    (F : ℕ → V) (a : Fin r → ℕ) (b : Fin s → ℕ)
    (A : Fin r → V) (B : Fin s → V)
    (hA : ∀ i, A i = F (a i)) (hB : ∀ j, B j = F (b j))
    (hne : Set.range A ≠ Set.range B) :
    Finset.univ.image a ≠ Finset.univ.image b := by
  intro he
  exact hne (range_eq_of_code_support_eq F a b A B hA hB he)

theorem mem_cycleCodeSupport_iff {n : ℕ} {c : List ℕ}
    (hlen : c.length = n+3) (z : ℕ) : z ∈ cycleCodeSupport n c ↔ z ∈ c := by
  constructor
  · intro hz
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hz
    have hb : i.val < c.length := by rw [hlen]; exact i.isLt
    apply List.mem_iff_get.mpr
    refine ⟨⟨i.val,hb⟩,?_⟩
    rw [←List.getD_eq_get c 0 ⟨i.val,hb⟩]
    exact hi
  · intro hz
    obtain ⟨i,hi⟩ := List.mem_iff_get.mp hz
    let j : Fin (n+3) := ⟨i.val,by rw [←hlen]; exact i.isLt⟩
    apply Finset.mem_image.mpr
    refine ⟨j,Finset.mem_univ _,?_⟩
    change c.getD i.val 0 = z
    rw [List.getD_eq_get c 0 i]
    exact hi

theorem cycleCodeSupport_eq_toFinset {n : ℕ} {c : List ℕ}
    (hlen : c.length = n+3) : cycleCodeSupport n c = c.toFinset := by
  ext z
  simpa only [List.mem_toFinset] using mem_cycleCodeSupport_iff hlen z

def EdgeRealization.cycleCopy {V : Type*} {G : SimpleGraph V}
    {es : List (ℕ × ℕ)} (R : EdgeRealization es G) {n : ℕ} {c : List ℕ}
    (h : CycleValid es n c) : (cycleGraph (n+3)).Copy G :=
  OddContact.cycleCopy R.labels R.injective R.adjacent h

theorem EdgeRealization.cycleCopy_range_eq_of_support_eq {V : Type*} {G : SimpleGraph V}
    {es : List (ℕ × ℕ)} (R : EdgeRealization es G) {n m : ℕ} {a b : List ℕ}
    (ha : CycleValid es n a) (hb : CycleValid es m b)
    (hs : a.toFinset = b.toFinset) :
    Set.range (R.cycleCopy ha) = Set.range (R.cycleCopy hb) := by
  apply range_eq_of_code_support_eq R.labels (codeAt a) (codeAt b)
    (R.cycleCopy ha) (R.cycleCopy hb) (fun _ => rfl) (fun _ => rfl)
  change cycleCodeSupport n a = cycleCodeSupport m b
  rw [cycleCodeSupport_eq_toFinset ha.1,cycleCodeSupport_eq_toFinset hb.1]
  exact hs

#print axioms range_eq_of_code_support_eq
#print axioms code_support_ne_of_range_ne
#print axioms cycleCodeSupport_eq_toFinset
#print axioms EdgeRealization.cycleCopy_range_eq_of_support_eq
end OddContact
