import DialStar
/-!
# Criteria on prefixes of a minimal 20-letter word

A word admitted by the graph remains admissible after rotation, reversal
or a change of phase. In particular a reversed and adjusted prefix also
occurs as the prefix of a closed word, even before the remaining letters
are known. This permits pruning a binary search tree by examining only
known letters.
-/
namespace Twenty.Dial

variable {d : Mode} {u w : Word} {x y : Text} {h k : Phase}

lemma ok_zero (d : Mode) : ok d zero := by cases d <;> decide

lemma ok_swap (e : ok d h) : ok d (swap d h) := by
  cases d <;> exact e

lemma ok_twist (d : Mode) : ok d (twist d) := by cases d <;> decide

lemma ok_plus (e : ok d h) (f : ok d k) : ok d (h ⊕ₚ k) := by
  cases d <;> rcases h with ⟨a,b⟩ <;> rcases k with ⟨c,t⟩ <;>
    simp_all [ok,combine,zero]

lemma ok_mask (e : ok d h) (x : Text) : ok d (mask d h x).h := by
  induction x generalizing h with
  | nil => exact e
  | cons a x ih => exact ih (ok_swap e)

lemma ok_turnback (e : ok d h) (x : Text) : ok d (turnback d h x).h := by
  have f {k : Phase} (q : ok d k) : ok d (alt d k) := ok_plus (ok_swap q) (ok_twist d)
  induction x generalizing h with
  | nil => exact f e
  | cons a x ih => exact ih (f e)

lemma tb_len (d : Mode) (h : Phase) (x : Text) : (turnback d h x).w.length=x.length := by
  induction x generalizing h with
  | nil => rfl
  | cons a x ih => simp only [turnback,List.length_cons,ih]

lemma mask_append (d : Mode) (h : Phase) (x y : Text) :
    mask d h (x++y)=
    ⟨(mask d h x).w ++ (mask d (mask d h x).h y).w,(mask d (mask d h x).h y).h⟩ := by
  induction x generalizing h with
  | nil => rfl
  | cons a x ih => simp only [List.cons_append,mask,ih]

lemma tb_append (d : Mode) (h : Phase) (x y : Text) :
    (turnback d h (x++y)).w=(turnback d h x).w ++
      (turnback d (alt d (turnback d h x).h) y).w := by
  induction x generalizing h with
  | nil =>
    have e : alt d (alt d h)=h := by
      cases d <;> rcases h with ⟨a,b⟩ <;> cases a <;> cases b <;> decide
    simp [turnback,e]
  | cons a x ih => simp only [List.cons_append,turnback,ih]

private lemma alt_move (d : Mode) (h k : Phase) :
    alt d (h ⊕ₚ swap d k)=alt d h ⊕ₚ k := by
  cases d <;> decide +revert

private lemma xor_move (d : Mode) (a : Bool) (h k : Phase) :
    (!(a ^^ bit d k) ^^ bit d (h ⊕ₚ k))=(!a ^^ bit d h) := by
  cases d <;> decide +revert

lemma tb_mask (d : Mode) (h k : Phase) (x : Text) :
    (turnback d (h ⊕ₚ (mask d k x).h) (mask d k x).w.reverse).w=
    (turnback d h x.reverse).w := by
  induction x using List.reverseRecOn generalizing h with
  | nil => rfl
  | append_singleton x a ih =>
    simp only [mask_append,mask,List.reverse_append,List.reverse_singleton,List.singleton_append,
      turnback,alt_move,xor_move,ih]

def Admitted (A : Arena d u) (w : Word) :=
  w.w.length=20 ∧ ok d w.h ∧ Closed A.R A.T A.H w

def Begins (A : Arena d u) (x : Text) :=
  ∃ y h, Admitted A ⟨x++y,h⟩

namespace Admitted
variable {A : Arena d u}

lemma rotated (a : Admitted A w) (j : ℕ) : Admitted A (rot d w j) :=
  ⟨(rot_len d w j).trans a.1,ok_mask a.2.1 _,A.S.rot_ok a.2.2 _⟩

lemma mirrored (a : Admitted A w) (e : ok d h) : Admitted A (mirror d w h) :=
  ⟨(mask_len d h _).trans a.1,ok_plus (ok_plus (ok_mask e _) a.2.1) e,A.S.mirror_ok a.2.2 _⟩

lemma reflected (a : Admitted A w) : Admitted A (reflect d w) :=
  ⟨by simp only [reflect,tb_len,List.length_reverse,a.1],
    ok_plus (ok_twist d) (ok_turnback a.2.1 _),A.S.reflect_ok a.2.2⟩

lemma begins (a : Admitted A w) : Begins A w.w :=
  ⟨[],w.h,by simpa only [List.append_nil]⟩

end Admitted

namespace Begins
variable {A : Arena d u}

lemma shifted (a : Begins A x) (j : ℕ) : Begins A (x.drop j) := by
  obtain ⟨y,h,b⟩ := a
  have t := b.rotated (min j x.length)
  simp only [rot,List.drop_append,List.take_append_of_le_length (min_le_right _ _),
     Nat.sub_eq_zero_of_le (min_le_right j x.length),List.drop_zero,List.append_assoc] at t
  have e : x.drop (min j x.length)=x.drop j := by
    rcases le_total j x.length with hj|hj
    · rw [min_eq_left hj]
    · rw [min_eq_right hj,List.drop_length,List.drop_eq_nil_of_le hj]
  rw [e] at t
  exact ⟨_,_,t⟩

lemma masked (a : Begins A x) (e : ok d h) : Begins A (mask d h x).w := by
  obtain ⟨y,g,b⟩ := a
  have t := b.mirrored e
  simp only [mirror,mask_append] at t
  exact ⟨_,_,t⟩

lemma reversed (a : Begins A x) : Begins A (turnback d zero x.reverse).w := by
  obtain ⟨y,h,b⟩ := a
  have t := (b.rotated x.length).reflected
  simp only [reflect,rot,List.drop_left,List.take_left,List.reverse_append,tb_append] at t
  have e := tb_mask d zero h x
  rw [comb_comm,comb_zero] at e
  rw [e] at t
  exact ⟨_,_,t⟩

end Begins
end Twenty.Dial
#print axioms Twenty.Dial.Begins.reversed
