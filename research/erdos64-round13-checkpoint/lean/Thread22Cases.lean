import Thread22Arith
namespace TwentyTwo.Thread

def candidates : ℕ → List Corner
  | 1 => [⟨10,11,1,false⟩,
    ⟨10,12,1,true⟩,
    ⟨11,11,1,true⟩,
    ⟨11,12,1,false⟩]
  | 2 => [⟨9,11,1,true⟩,
    ⟨9,11,2,true⟩,
    ⟨10,10,1,true⟩,
    ⟨10,10,2,true⟩,
    ⟨10,10,2,false⟩,
    ⟨10,11,1,false⟩,
    ⟨10,12,1,true⟩,
    ⟨11,9,1,true⟩,
    ⟨11,9,2,true⟩,
    ⟨11,10,1,false⟩,
    ⟨11,11,1,true⟩,
    ⟨11,11,2,false⟩,
    ⟨11,12,1,false⟩,
    ⟨12,10,1,true⟩,
    ⟨12,11,1,false⟩]
  | 3 => [⟨8,12,2,true⟩,
    ⟨8,12,3,true⟩,
    ⟨9,13,1,true⟩,
    ⟨9,13,2,true⟩]
  | 4 => [⟨7,7,4,false⟩,
    ⟨7,11,1,true⟩,
    ⟨7,11,4,true⟩,
    ⟨8,8,4,false⟩,
    ⟨8,12,3,true⟩,
    ⟨11,7,1,true⟩,
    ⟨11,7,4,true⟩,
    ⟨11,11,4,false⟩,
    ⟨12,8,3,true⟩]
  | 6 => [⟨9,15,2,true⟩,
    ⟨11,15,2,false⟩,
    ⟨15,9,2,true⟩,
    ⟨15,11,2,false⟩]
  | 7 => [⟨8,8,3,true⟩,
    ⟨8,8,7,true⟩,
    ⟨12,12,3,true⟩]
  | 8 => [⟨3,3,8,false⟩,
    ⟨3,7,4,false⟩,
    ⟨7,3,4,false⟩,
    ⟨7,7,5,true⟩,
    ⟨7,7,8,true⟩,
    ⟨11,11,1,true⟩,
    ⟨11,11,4,true⟩]
  | 9 => [⟨2,3,9,false⟩,
    ⟨2,11,1,false⟩,
    ⟨2,12,9,true⟩,
    ⟨6,3,5,false⟩,
    ⟨11,3,9,true⟩,
    ⟨11,12,9,false⟩,
    ⟨11,20,1,false⟩,
    ⟨15,12,5,false⟩]
  | 10 => [⟨10,20,1,true⟩,
    ⟨11,11,10,false⟩,
    ⟨11,20,1,false⟩,
    ⟨20,10,1,true⟩,
    ⟨20,11,1,false⟩]
  | _ => []

def checkAt (m : ℕ) (c : Corner) := !survives m c || (candidates m).contains c

def checked (m : ℕ) :=
  (List.range 11).all fun j =>
    j == 5 || (List.range (19-j)).all fun i =>
      (List.range (19-j)).all fun k =>
        checkAt m ⟨i+2,k+2,j+1,true⟩ && checkAt m ⟨i+2,k+2,j+1,false⟩

lemma checked_cases {m : ℕ} {C : Corner} (hm : 0 < m) (o : C.okay)
    (h : Clear m C) (s : checked m) : C ∈ candidates m := by
  have ⟨l,r,ne,f,b,g,c⟩ := o
  simp only [checked,List.all_eq_true,List.mem_range,Bool.or_eq_true,beq_iff_eq,Bool.and_eq_true] at s
  have k := (s (C.t-1) (by omega)).resolve_left (by omega)
  have a := k (C.x-2) (by omega) (C.y-2) (by omega)
  rw [Nat.sub_add_cancel f,Nat.sub_add_cancel g,Nat.sub_add_cancel l] at a
  have u : checkAt m C := by
    cases C with
    | mk x y t u =>
      cases u
      · exact a.2
      · exact a.1
  simpa [checkAt,passes hm h] using u

set_option maxHeartbeats 8000000
lemma case1 : checked 1 := by decide +kernel
lemma case2 : checked 2 := by decide +kernel
lemma case3 : checked 3 := by decide +kernel
lemma case4 : checked 4 := by decide +kernel
lemma case5 : checked 5 := by decide +kernel
lemma case6 : checked 6 := by decide +kernel
lemma case7 : checked 7 := by decide +kernel
lemma case8 : checked 8 := by decide +kernel
lemma case9 : checked 9 := by decide +kernel
lemma case10 : checked 10 := by decide +kernel
lemma case11 : checked 11 := by decide +kernel
lemma case12 : checked 12 := by decide +kernel
lemma case13 : checked 13 := by decide +kernel
lemma case14 : checked 14 := by decide +kernel
lemma case15 : checked 15 := by decide +kernel
lemma case16 : checked 16 := by decide +kernel
lemma case17 : checked 17 := by decide +kernel
lemma case18 : checked 18 := by decide +kernel
lemma case19 : checked 19 := by decide +kernel
lemma case20 : checked 20 := by decide +kernel
lemma all_cases {m : ℕ} {C : Corner} (hm : 0 < m) (o : C.okay) (h : Clear m C) :
    C ∈ candidates m := by
  have f : ∀ j : ℕ, 1 ≤ j → j ≤ 20 → checked j := by
    intro j l r
    interval_cases j
    · exact case1
    · exact case2
    · exact case3
    · exact case4
    · exact case5
    · exact case6
    · exact case7
    · exact case8
    · exact case9
    · exact case10
    · exact case11
    · exact case12
    · exact case13
    · exact case14
    · exact case15
    · exact case16
    · exact case17
    · exact case18
    · exact case19
    · exact case20
  exact checked_cases hm o h (f m hm (bounded hm o h))

end TwentyTwo.Thread
