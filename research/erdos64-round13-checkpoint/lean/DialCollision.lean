import DialFrame
/-!
# Recovering a closed word from a projected collision

Take a shortest repeated interval on the cyclic walk. It has length
at most half the perimeter. The incoming frame at its first vertex
may differ from the frame at its last vertex. Transitivity promotes
this frame change to an identity. A change to the first turn and a
terminal phase record the entire difference.
-/
open SimpleGraph Function
open Fin.NatCast
namespace TwentyTwo.Dial
variable {V F : Type} {G : SimpleGraph V} {d : Mode} {π : F → V}
  {R T : Op F} {H : Phase → Op F} {w : Word}
  {n : ℕ} [NeZero n]

def Bad (w : Word) : Prop := (0<w.w.length ∧ w.w.length<22) ∨ w.w.length=32
instance (w : Word) : Decidable (Bad w) := by unfold Bad;infer_instance

variable {p : Fin n → V}

lemma loop_succ {m : ℕ} [NeZero m] (i : Fin m) : (i+1).val=(i.val+1)%m := by
  rw [Fin.val_add,show (1 : Fin m).val = 1%m by rfl,Nat.add_mod_mod]

def Meets (p : Fin n → V) (k : ℕ) := 0 < k ∧ ∃ i : Fin n, p (i+↑k) = p i

lemma meets_half (hn : ¬Injective p) : ∃ k, Meets p k ∧ 2*k ≤ n := by
  unfold Injective at hn
  push Not at hn
  obtain ⟨i,j,e,ne⟩ := hn
  have pos : (i-j).val ≠ 0 := fun a => ne (sub_eq_zero.mp (Fin.ext a))
  by_cases h : 2*(i-j).val ≤ n
  · refine ⟨(i-j).val,⟨by omega,j,?_⟩,h⟩
    simpa using e
  · have eq : n-(i-j).val=(j-i).val := by
      rw [show j-i= -(i-j) by abel,Fin.val_neg,if_neg (sub_ne_zero.mpr ne)]
    refine ⟨(j-i).val,⟨by omega,i,?_⟩,by omega⟩
    simpa using e.symm

lemma simple_cycle (step : ∀ i, G.Adj (p i) (p (i+1)))
    {k : ℕ} [NeZero k] (i : Fin n) (e : p (i+↑k) = p i)
    (small : ∀ j, j < k → ¬ Meets p j) : cycleGraph k ⊑ G := by
  let c : Fin k → V := fun j => p (i+↑j.val)
  have neq (a b : Fin k) (h : a.val < b.val) (he : c a = c b) : False := by
    apply small (b.val-a.val) (by omega)
    refine ⟨by omega,i+↑a.val,?_⟩
    rw [add_assoc,← Nat.cast_add,Nat.add_sub_of_le h.le]
    exact he.symm
  apply makeCycle c
  · intro a b he
    rcases lt_trichotomy a.val b.val with h|h|h
    · exact (neq a b h he).elim
    · exact Fin.ext h
    · exact (neq b a h he.symm).elim
  · intro j
    have next : c (j+1) = p (i+↑j.val+1) := by
      unfold c
      rw [loop_succ,add_assoc,← Nat.cast_succ]
      by_cases h : j.val+1<k
      · rw [Nat.mod_eq_of_lt h]
      rw [show j.val+1=k by omega, Nat.mod_self,Nat.cast_zero,add_zero,show j.val.succ=k by omega,e]
    rw [next]
    exact step (i+↑j.val)



namespace Frame
variable (S : Frame G d π R T H)
include S

omit S in
lemma same_turn (g : F → F) (r : ∀ x, g (x ⬝ᵣ R)=g x ⬝ᵣ R)
    (x : F) (a : Bool) : g (x ⬝ᵣ turn R a)=g x ⬝ᵣ turn R a := by
  cases a
  · exact r x
  · have h := r (x ⬝ᵣ R⁻¹)
    rw [← act_mul,inv_mul_cancel,act_one] at h
    change g (x ⬝ᵣ R⁻¹)=g x ⬝ᵣ R⁻¹
    rw [h,← act_mul,mul_inv_cancel,act_one]

lemma globalize (x : F) (u : Text) (h : Phase)
    (e : x ⬝ᵣ draw R T u=x ⬝ᵣ H h) : Closed R T H ⟨u,h⟩ := by
  apply act_ext
  intro y
  obtain ⟨g,eq,r,t,p⟩ := S.trans x y
  have m (v : Text) (z : F) : g (z ⬝ᵣ draw R T v)=g z ⬝ᵣ draw R T v := by
    induction v generalizing z with
    | nil => simp [draw]
    | cons a v ih =>
      simp only [draw,act_mul,ih,t,same_turn g r]
  change y ⬝ᵣ (draw R T u*H h)=y ⬝ᵣ 1
  rw [← eq,act_mul,← m,e,p,← act_mul,S.self]

lemma last_in (x : F) (u : Text) (m : ℕ) (hm : m+1=u.length) :
    trace π R T x u m=π (x ⬝ᵣ draw R T u ⬝ᵣ T) := by
  have h := List.take_succ_eq_append_getElem (l:=u) (show m<u.length by omega)
  rw [hm,List.take_length] at h
  unfold trace
  conv_rhs => rw [h,draw_append,draw,draw,mul_one,act_mul,act_mul,S.back_step,S.fixed_turn]

lemma ring (x : F) (hw : Closed R T H w) (s : w.w.length=n) (hn : 2 ≤ n) :
    let p := fun i : Fin n => trace π R T x w.w i.val
    (∀ i, G.Adj (p i) (p (i+1))) ∧ ∀ i, p i≠p (i+2) := by
  have walk (i : Fin n) := S.path (x ⬝ᵣ draw R T (w.w.take i.val)) (rot d w i.val).w
  constructor
  · intro i
    have h := (walk i).step 0 (by rw [rot_len,s];omega)
    simpa only [S.along hw x s i 0 (by omega),S.along hw x s i 1 (by omega),
      Nat.cast_zero,Nat.cast_one,add_zero] using h
  · intro i
    have h := (walk i).nb 0 (by rw [rot_len,s];omega)
    simpa only [S.along hw x s i 0 (by omega),S.along hw x s i 2 hn,
      Nat.cast_zero,Nat.cast_ofNat,add_zero] using h

lemma reject (x : F) (hg : Girth G) (h32 : ¬ cycleGraph 32 ⊑ G)
    (hw : Closed R T H w) (bad : Bad w) : False := by
  rcases bad with ⟨h,h'⟩|h
  · exact (S.path x w.w).ne hg h h' ((trace_zero π R T x w.w).trans (S.end_eq x hw).symm)
  · obtain ⟨hs,ht⟩ := S.ring x hw h (by decide)
    exact h32 (makeCycle _ (shortRing hg _ hs ht (by decide)) hs)

lemma close_at (x : F) (u : Text) (m : ℕ) (hm : m+1=u.length)
    (hx : trace π R T x u u.length=π x)
    (hne : trace π R T x u 1≠trace π R T x u m) :
    ∃ a h, ok d h ∧ Closed R T H ⟨a::u.tail,h⟩ := by
  rw [S.last_in x u m hm] at hne
  unfold trace at hx
  rw [List.take_length] at hx
  match u with
  | [] => simp at hm
  | b::t =>
    obtain ⟨h,hv,e|⟨a,e⟩⟩ := S.phase _ _ hx.symm
    · exact ⟨b,h,hv,S.globalize _ _ _ e⟩
    by_cases eq : a=b
    · subst a
      exfalso
      apply hne
      rw [e,← act_mul (x ⬝ᵣ turn R b),S.move,act_mul,S.const]
      simp [trace,draw,act_mul]
    have ne : a=(!b) := by cases a <;> cases b <;> simp_all
    subst a
    refine ⟨!b,h,hv,S.globalize (x ⬝ᵣ turn R b ⬝ᵣ turn R b) _ _ ?_⟩
    change x ⬝ᵣ turn R b ⬝ᵣ turn R b ⬝ᵣ draw R T ((!b)::t) =
      x ⬝ᵣ turn R b ⬝ᵣ turn R b ⬝ᵣ H h
    have cancel : turn R b * turn R (!b)=1 := by rw [← turn_inv,mul_inv_cancel]
    have pair : turn R b * turn R b=turn R (!b) := by
      simpa only [turn_inv,Bool.not_not] using S.turns b
    rw [draw,act_mul,act_mul,← act_mul (x ⬝ᵣ turn R b) (turn R b),cancel,act_one,
      ← act_mul x (turn R b) (turn R b),pair,← e]
    rfl

def Tested (d : Mode) (R T : Op F) (H : Phase → Op F) (w : Word) : Prop :=
  ∀ (i : Fin w.w.length) (k : ℕ), 22 ≤ k → 2*k ≤ w.w.length → k%2 = 0 → k ≠ 32 →
    ∀ (a : Bool) (h : Phase), ok d h → ¬Closed R T H ⟨a::((rot d w i.val).w.take k).tail,h⟩

theorem certify (x : F) (hg : Girth G)
    (odd : ∀ m : ℕ, 1 ≤ m → ¬cycleGraph (2*m+1) ⊑ G)
    (h32 : ¬cycleGraph 32 ⊑ G)
    (hw : Closed R T H w) (s : w.w.length=n) (hn : 2 ≤ n)
    (test : Tested d R T H w) : Injective (fun i : Fin n => trace π R T x w.w i.val) := by
  classical
  let p := fun i : Fin n => trace π R T x w.w i.val
  obtain ⟨step,nb⟩ := S.ring x hw s hn
  by_cases hp : Injective p
  · exact hp
  obtain ⟨m,hm,low⟩ := meets_half hp
  let ex : ∃ j, Meets p j := ⟨m,hm⟩
  let k := Nat.find ex
  have small : ∀ j, j < k → ¬ Meets p j := fun _ hj => Nat.find_min ex hj
  have least : k ≤ m := Nat.find_min' ex hm
  obtain ⟨hk,i,e⟩ : Meets p k := Nat.find_spec ex
  have h3 : 3 ≤ k := by
    by_contra! hn
    rcases (show k=1 ∨ k=2 by omega) with h1|h2
    · rw [h1,Nat.cast_one] at e
      exact (step i).ne e.symm
    · rw [h2,Nat.cast_ofNat] at e
      exact nb i e.symm
  have : NeZero k := ⟨by omega⟩
  have hc := simple_cycle (p:=p) step i e small
  have h20 : 22 ≤ k := by
    by_contra! hlt
    exact hg k h3 hlt hc
  have he : k%2=0 := by
    by_contra hne
    apply odd (k/2) (by omega)
    rwa [show 2*(k/2)+1=k by omega]
  let v := (rot d w i.val).w.take k
  let y := x ⬝ᵣ draw R T (w.w.take i.val)
  have len : v.length=k := by
    unfold v
    rw [List.length_take,rot_len,s,min_eq_left (by omega)]
  have a (j : ℕ) (hj : j ≤ k) : trace π R T y v j = p (i+↑j) := by
    unfold trace v
    rw [List.take_take,min_eq_left hj]
    exact S.along hw x s i j (by omega)
  have hv : trace π R T y v v.length=π y := by
    rw [len,a k le_rfl,e]
    rfl
  have ne : trace π R T y v 1 ≠ trace π R T y v (k-1) := by
    rw [a _ (by omega),a _ (by omega)]
    intro heq
    apply small (k-2) (by omega)
    refine ⟨by omega,i+↑(1:ℕ),?_⟩
    rw [add_assoc,← Nat.cast_add,show 1+(k-2)=k-1 by omega]
    exact heq.symm
  obtain ⟨b,h,okh,cl⟩ := S.close_at y v (k-1) (by omega) hv ne
  exact (test ⟨i.val,by omega⟩ k h20 (by omega) he (by intro heq;exact h32 (heq ▸ hc)) b h okh cl).elim

end Frame
end TwentyTwo.Dial
#print axioms TwentyTwo.Dial.Frame.certify
