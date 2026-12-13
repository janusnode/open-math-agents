import LiftCount
import LiftTest
namespace TwentyTwo.Framed.Trim
open SimpleGraph Function
open Fin.NatCast
open TwentyTwo.Labels (Word Letter follow follow_append seq seq_succ)
variable {V F : Type} {G : SimpleGraph V} {t : Bool} {f : Letter → F → F}
  {R : F → F} {π : F → V} {u v : Word}

lemma inverse_twist (t : Bool) (w : Word) (e : Bool) :
    inverseAux t (twist e w) e = ((inverseAux t w false).1,(inverseAux t w false).2 ^^ e) := by
  induction w with
  | nil => simp [twist,inverseAux]
  | cons i w ih =>
    have a : ∀ p q : Bool, ∀ j : Letter, change (p ^^ q) (bar (change q j)) = change p (bar j) :=
      by decide
    have b : ∀ p q s : Bool, ∀ j : Letter, ((p ^^ q) ^^ tag s (change q j)) = ((p ^^ tag s j) ^^ q) :=
      by decide
    rw [twist,List.map_cons,← twist]
    simp only [inverseAux,ih,a,b]

def Window (G : SimpleGraph V) (f : Letter → F → F) (R : F → F) (π : F → V) (u : Word) :=
  ∃ w, Live G f R π w ∧ u <+: w.1

lemma Window.cut (A : Window G f R π u) (m : ℕ) : Window G f R π (u.take m) := by
  obtain ⟨w,B,h⟩ := A
  exact ⟨w,B,(List.take_prefix _ _).trans h⟩

lemma Window.drop (A : Window G f R π u) (U : Uniform G t f R π) (m : ℕ)
    (hm : m < u.length) : Window G f R π (u.drop m) := by
  obtain ⟨w,B,h⟩ := A
  refine ⟨_,B.turn U m ((hm.trans_le h.length_le).trans_eq B.len),?_⟩
  dsimp only [rotate]
  apply List.prefix_append_of_prefix
  obtain ⟨v,e⟩ := h
  rw [← e,List.drop_append_of_le_length hm.le]
  exact List.prefix_append _ _

lemma Window.twisted (A : Window G f R π u) (U : Uniform G t f R π) (e : Bool) :
    Window G f R π (twist e u) := by
  cases e
  · simpa [twist,show change false = id from rfl] using A
  obtain ⟨w,B,h⟩ := A
  exact ⟨_,B.flipped U,h.map (change true)⟩

lemma Window.reverse (A : Window G f R π u) (U : Uniform G t f R π) (hu : u.length<22) :
    Window G f R π (inverseAux t u false).1 := by
  obtain ⟨w,B,⟨v,e⟩⟩ := A
  refine ⟨_,(B.turn U u.length hu).back U,?_⟩
  simp only [inverse,rotate,← e,List.drop_append_length,List.take_append_length,inv_append,inverse_twist]
  exact List.prefix_append _ _

lemma Window.orient (A : Window G f R π u) (U : Uniform G t f R π) (z : ℕ)
    (hz : z/4 + 8 ≤ u.length) : Window G f R π (eight t u z) ∧ (eight t u z).length = 8 := by
  have B := (A.drop U (z/4) (by omega)).cut 8
  have len : ((u.drop (z/4)).take 8).length=8 := by rw [List.length_take,List.length_drop];omega
  unfold eight
  dsimp only
  split
  · exact ⟨(B.reverse U (by omega)).twisted U _,by rw [twist,List.length_map,inverse_length,len]⟩
  exact ⟨B.twisted U _,by rw [twist,List.length_map,len]⟩

lemma Window.play (A : Window G f R π u) (U : Uniform G t f R π) (x : F) (hu : u.length=8) :
    ∃ c : Ring V, Good G c ∧
      c 0 = π (f (bar (slot u 0)) x) ∧ c 1 = π x ∧
      c 2 = π (f (slot u 1) x) ∧
      c 3 = π (f (slot u 2) (f (slot u 1) x)) ∧
      c 4 = π (f (slot u 3) (f (slot u 2) (f (slot u 1) x))) ∧
      c 5 = π (f (slot u 4) (f (slot u 3) (f (slot u 2) (f (slot u 1) x)))) ∧
      c 6 = π (f (slot u 5) (f (slot u 4) (f (slot u 3) (f (slot u 2) (f (slot u 1) x))))) ∧
      c 7 = π (f (slot u 6) (f (slot u 5) (f (slot u 4) (f (slot u 3) (f (slot u 2) (f (slot u 1) x)))))) ∧
      c 8 = π (f (slot u 7) (f (slot u 6) (f (slot u 5) (f (slot u 4) (f (slot u 3) (f (slot u 2) (f (slot u 1) x))))))) := by
  obtain ⟨w,B,h⟩ := A
  obtain ⟨y,rfl⟩ := U.surjective_step (slot u 0) x
  have e (i : ℕ) (hi : i<8) :
      seq f w.1 y (i+1) = f (slot u i) (seq f w.1 y i) := by
    have a : i<u.length := by omega
    rw [seq_succ f y i (a.trans_le h.length_le),slot,List.getElem?_eq_getElem a]
    simp only [Option.getD_some,h.getElem a]
  refine ⟨_,B.good y,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [U.inv,U.forget];rfl
  all_goals
    simp only [trace,Fin.val_one]
    norm_num
    repeat first
      | rw [e 7 (by decide)]
      | rw [e 6 (by decide)]
      | rw [e 5 (by decide)]
      | rw [e 4 (by decide)]
      | rw [e 3 (by decide)]
      | rw [e 2 (by decide)]
      | rw [e 1 (by decide)]
      | rw [e 0 (by decide)]
    rfl

lemma Window.no_clash (A : Window G f R π u) (U : Uniform G t f R π) (x : F)
    (hg : Girth G) (h32 : ¬cycleGraph 32 ⊑ G) (i j : ℕ) : clash t u i j ≠ true := by
  intro e
  rw [clash,decide_eq_true_eq] at e
  obtain ⟨p,q,n0,e1,e2,e3,e4,e5,e6,n7⟩ := e
  obtain ⟨B,b⟩ := A.orient U i p
  obtain ⟨C,c⟩ := A.orient U j q
  obtain ⟨v,hv,v0,v1,v2,v3,v4,v5,v6,v7,v8⟩ := B.play U x b
  obtain ⟨w,hw,w0,w1,w2,w3,w4,w5,w6,w7,w8⟩ := C.play U x c
  rw [e1] at v2 v3 v4 v5 v6 v7 v8
  rw [e2] at v3 v4 v5 v6 v7 v8
  rw [e3] at v4 v5 v6 v7 v8
  rw [e4] at v5 v6 v7 v8
  rw [e5] at v6 v7 v8
  rw [e6] at v7 v8
  rcases hv.shift.hover hw.shift hg h32 (v1.trans w1.symm) (v2.trans w2.symm)
      (v3.trans w3.symm) (v4.trans w4.symm) (v5.trans w5.symm)
      (v6.trans w6.symm) (v7.trans w7.symm) with h|h
  · exact n7 (U.inj _ (v8.symm.trans (h.trans w8)))
  · have d := U.inj x (v0.symm.trans (h.trans w0))
    exact n0 (by simpa only [bar_bar] using congrArg bar d)

end TwentyTwo.Framed.Trim
