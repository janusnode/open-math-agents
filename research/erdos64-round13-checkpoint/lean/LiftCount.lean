import LiftFace
/-! Restrict the finite check to shortest cycles using fewer than
eleven matching edges. Every reorientation preserves this count. -/
namespace TwentyTwo.Framed
open SimpleGraph
open TwentyTwo.Labels (Word Letter)
variable {V F : Type} {G : SimpleGraph V} {t : Bool} {f : Letter → F → F}
  {R : F → F} {π : F → V} {w : Tagged}

lemma change_zero (e : Bool) (i : Letter) : change e i=0 ↔ i=0 :=
  (by decide : ∀ e i, change e i=0 ↔ i=0) e i

lemma twist_count (e : Bool) (v : Word) : (twist e v).count 0=v.count 0 := by
  induction v with
  | nil => rfl
  | cons a v ih =>
    rw [twist,List.map_cons,← twist]
    simp [List.count_cons,change_zero,ih]

lemma inverse_count (t : Bool) (v : Word) (e : Bool) :
    (inverseAux t v e).1.count 0=v.count 0 := by
  induction v with
  | nil => rfl
  | cons a v ih =>
    have z (j : Letter) : bar j=0 ↔ j=0 := (by decide : ∀ j, bar j=0 ↔ j=0) j
    simp [inverseAux,List.count_append,List.count_cons,change_zero,z,ih]

namespace Trim
structure Live (G : SimpleGraph V) (f : Letter → F → F) (R : F → F)
    (π : F → V) (w : Tagged) : Prop extends Face G f R π w where
  few : w.1.count 0 < 11

lemma Live.turn (A : Live G f R π w) (U : Uniform G t f R π) (i : ℕ) (hi : i<22) :
    Live G f R π (rotate w i) := by
  refine ⟨A.toFace.rotate U i hi,?_⟩
  rw [rotate,List.count_append,twist_count,add_comm,← List.count_append,List.take_append_drop]
  exact A.few

lemma Live.flipped (A : Live G f R π w) (U : Uniform G t f R π) :
    Live G f R π (mirror w) :=
  ⟨A.toFace.mirror U,by rw [mirror,twist_count];exact A.few⟩

lemma Live.back (A : Live G f R π w) (U : Uniform G t f R π) :
    Live G f R π (inverse t w) :=
  ⟨A.toFace.inverse U,by rw [inverse,inverse_count];exact A.few⟩

lemma Live.rotated (A : Live G f R π w) (U : Uniform G t f R π) (i : ℕ) :
    Live G f R π (rotate w i) := by
  by_cases h : i<22
  · exact A.turn U i h
  have k : w.1.length ≤ i := by rw [A.len];omega
  rw [rotate,List.drop_eq_nil_of_le k,List.take_of_length_le k,List.nil_append]
  cases h : w.2
  · rw [show twist false w.1=w.1 from List.map_id _]
    rw [← h];exact A
  · simpa [mirror,h] using A.flipped U

end Trim
end TwentyTwo.Framed
