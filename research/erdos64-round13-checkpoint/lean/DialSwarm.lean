import DialCollision
/-!
# Compatible substitutions

An edge of a closed walk can be replaced by the other nineteen edges
of a 22-cycle. In a frame this operation changes two successive turns
to twenty turns and an optional change of phase. Both instructions
give exactly the same terminal frame.

For disjoint substitutions it suffices to check simplicity for at most
two simultaneous substitutions. Any coincidence of projected vertices
persists after undoing every substitution except those containing the
two vertices in question.
-/
open SimpleGraph Function
namespace TwentyTwo.Dial

def empty : Word := ⟨[],zero⟩

def join (d : Mode) (u v : Word) : Word :=
  let q := mask d u.h v.w
  ⟨u.w ++ q.w,q.h ⊕ₚ v.h⟩

def detour (d : Mode) (a b : Bool) (x : Text) : Word :=
  let q := turnback d zero x.reverse
  ⟨(!a)::(q.w ++ [(!b) ^^ bit d q.h]),swap d q.h⟩

def value {A : Type*} [Group A] (R T : A) (H : Phase → A) (u : Word) :=
  draw R T u.w * H u.h

abbrev Blocks := List (Word × Word)
def weave (d : Mode) : Blocks → (ℕ → Bool) → Word
  | [], _ => empty
  | z::zs, f => join d (if f 0 then z.2 else z.1) (weave d zs (fun i => f (i+1)))

def allOn (_ : ℕ) := true
def allOff (_ : ℕ) := false
def duo (i j t : ℕ) := decide (t=i ∨ t=j)

variable {d : Mode} {zs : Blocks}

namespace Laws
variable {A : Type*} [Group A] {R T : A} {H : Phase → A}
variable (S : Laws d R T H)
include S

lemma join_value (u v : Word) :
    value R T H (join d u v)=value R T H u * value R T H v := by
  simp only [value,join,draw_append,← S.mult,mul_assoc]
  rw [← mul_assoc (H _),S.masked,mul_assoc]

lemma detour_value {a b : Bool} {x : Text}
    (hc : Closed R T H ⟨(!a)::(!b)::x,zero⟩) :
    value R T H (detour d a b x)=value R T H ⟨[a,b],zero⟩ := by
  let q := turnback d zero x.reverse
  have c : turn R (!a)*T*turn R (!b)*T=(draw R T x)⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    simpa only [Closed,draw,S.unit,mul_one,mul_assoc] using hc
  have e : T * draw R T q.w * H q.h=turn R (!a)*T*turn R (!b) := by
    have z := S.turned zero x
    rw [S.unit,one_mul,← c,mul_inv_cancel_right] at z
    exact z.symm
  have p (s : Bool) : turn R (!s)*turn R (!s)=turn R s := by
    simpa only [Bool.not_not,turn_inv] using S.turns (!s)
  change turn R (!a)*T*draw R T (q.w ++ [(!b) ^^ bit d q.h])*H (swap d q.h) = _
  simp only [draw_append,draw,mul_one,mul_assoc]
  rw [← S.move,← mul_assoc (turn R _) (H q.h),← S.roll]
  simp only [value,draw,S.unit,mul_one,mul_assoc]
  simp only [mul_assoc] at e
  rw [← mul_assoc (draw R T q.w),← mul_assoc T,e]
  simp only [mul_assoc]
  rw [← mul_assoc (turn R (!a)),p,← mul_assoc (turn R (!b)),p]

lemma weave_value (eq : ∀ z ∈ zs, value R T H z.1=value R T H z.2)
    (f g : ℕ → Bool) : value R T H (weave d zs f)=value R T H (weave d zs g) := by
  induction zs generalizing f g with
  | nil => rfl
  | cons z zs ih =>
    rw [weave,weave,S.join_value,S.join_value,ih (fun b hb => eq _ (List.mem_cons_of_mem _ hb))]
    congr 1
    split_ifs <;> first | rfl | exact eq _ (by simp) | exact (eq _ (by simp)).symm

end Laws

variable {V F : Type} {G : SimpleGraph V} {π : F → V}
  {R T : Op F} {H : Phase → Op F}

def see (π : F → V) (R T : Op F) : F → Text → List V
  | _, [] => []
  | x, a::w => π x :: see π R T (x ⬝ᵣ turn R a ⬝ᵣ T) w

lemma see_append (π : F → V) (R T : Op F) (x : F) (u v : Text) :
    see π R T x (u++v)=see π R T x u ++ see π R T (x ⬝ᵣ draw R T u) v := by
  induction u generalizing x with
  | nil => simp [see,draw]
  | cons a u ih => simp only [List.cons_append,see,draw,act_mul,ih]

lemma see_eq (π : F → V) (R T : Op F) (x : F) (u : Text) :
    see π R T x u=List.ofFn (fun i : Fin u.length => trace π R T x u i.val) := by
  induction u generalizing x with
  | nil => simp [see]
  | cons a u ih =>
    rw [see,ih,List.ofFn_succ]
    simp [trace,draw,act_mul]

namespace Frame
variable (S : Frame G d π R T H)
include S

lemma see_mask (x : F) (h : Phase) (w : Text) :
    see π R T (x ⬝ᵣ H h) w=see π R T x (mask d h w).w := by
  induction w generalizing x h with
  | nil => rfl
  | cons a w ih =>
    simp only [mask,see,S.const]
    rw [← act_mul x,S.roll,act_mul,← act_mul _ (H h),S.move,act_mul,ih]

lemma see_join (x : F) (u v : Word) :
    see π R T x (join d u v).w=see π R T x u.w ++ see π R T (x ⬝ᵣ value R T H u) v.w := by
  simp only [join,see_append,value,act_mul,S.see_mask]

lemma localize (x : F) (eq : ∀ z ∈ zs, value R T H z.1=value R T H z.2)
    (a : V) (ha : a ∈ see π R T x (weave d zs allOn).w) :
    ∃ j, j<zs.length ∧ ∀ f, f j=true → a ∈ see π R T x (weave d zs f).w := by
  induction zs generalizing x with
  | nil => simp [weave,empty,see] at ha
  | cons z zs ih =>
    simp only [weave,allOn,if_true,S.see_join,List.mem_append] at ha
    rcases ha with h|h
    · exact ⟨0,by simp,fun f hf => by rw [weave,S.see_join,if_pos hf]; exact List.mem_append_left _ h⟩
    obtain ⟨j,hj,hh⟩ := ih _ (fun _ hb => eq _ (List.mem_cons_of_mem _ hb)) h
    refine ⟨j+1,by simpa,fun f hf => ?_⟩
    rw [weave,S.see_join]
    apply List.mem_append_right
    have he : value R T H (if f 0 then z.2 else z.1)=value R T H z.2 := by
      split <;> first | rfl | exact eq _ (by simp)
    rw [he]
    exact hh (fun t => f (t+1)) hf

theorem swarm (x : F) (eq : ∀ z ∈ zs, value R T H z.1=value R T H z.2)
    (test : ∀ i j, i ≤ j → j<zs.length → (see π R T x (weave d zs (duo i j)).w).Nodup) :
    (see π R T x (weave d zs allOn).w).Nodup := by
  induction zs generalizing x with
  | nil => simp [weave,empty,see]
  | cons z zs ih =>
    simp only [weave,allOn,if_true,S.see_join,List.nodup_append]
    have eq' (b) (hb : b ∈ zs) := eq b (List.mem_cons_of_mem _ hb)
    have first (j : ℕ) (hj : j<zs.length+1) := test 0 j (Nat.zero_le _) hj
    simp only [weave,duo,decide_eq_true_eq,true_or,if_true,S.see_join,List.nodup_append] at first
    refine ⟨(first 0 (by omega)).1,ih _ eq' ?_,?_⟩
    · intro i j hij hj
      have a := test (i+1) (j+1) (by omega) (by simpa)
      simp only [weave,duo,decide_eq_true_eq,Nat.zero_ne_add_one,false_or,if_false,S.see_join,
        List.nodup_append,Nat.add_right_cancel_iff,eq z (by simp)] at a
      exact a.2.1
    · intro a ha b hb
      obtain ⟨j,hj,h⟩ := S.localize _ eq' b hb
      exact (first (j+1) (by omega)).2.2 a ha b (h _ (by simp))

end Frame
end TwentyTwo.Dial
#print axioms TwentyTwo.Dial.Frame.swarm
