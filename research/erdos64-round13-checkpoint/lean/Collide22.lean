import G22Geometry
/-!
# Testing collisions on a long closed word

A shortest nonempty subloop of the boundary word is already a simple cycle.
It suffices to rule out even lengths from the girth to half the perimeter.
In the uniform labelling, a subword that closes anywhere acts trivially
everywhere, so the same word operations apply to this extra relation.
-/
namespace TwentyTwo.Labels
open SimpleGraph Function
open Fin.NatCast
variable {V : Type} {G : SimpleGraph V} {d : Bool} {f : Letter → V → V}
variable {w : Word} {n : ℕ} [NeZero n]

structure Loop (f : Letter → V → V) (w : Word) (p : Fin n → V) : Prop where
  size : w.length = n
  next : ∀ i : Fin n, p (i+1) = f (w.get ⟨i.val, by rw [size]; exact i.isLt⟩) (p i)

lemma loop_succ {m : ℕ} [NeZero m] (i : Fin m) : (i+1).val=(i.val+1)%m := by
  rw [Fin.val_add,show (1 : Fin m).val = 1%m by rfl,Nat.add_mod_mod]

lemma Closed.loop (h : Closed f w) (s : w.length=n) (x : V) :
    ∃ p : Fin n → V, Loop f w p := by
  refine ⟨fun i => seq f w x i.val,s,?_⟩
  intro i
  have t := seq_succ (w:=w) f x i.val (by omega)
  change seq f w x (i+1).val = _
  refine Eq.trans ?_ t
  rw [loop_succ]
  by_cases u : i.val+1<n
  · rw [Nat.mod_eq_of_lt u]
  rw [show i.val+1=n by omega,Nat.mod_self,← s]
  simp only [seq,List.take_zero,List.take_length,follow,h x]

variable {p : Fin n → V}

lemma Loop.along (H : Loop f w p) (i : Fin n) {k : ℕ} (hk : k ≤ n) :
    follow f ((w.rotate i.val).take k) (p i) = p (i + ↑k) := by
  induction k with
  | zero => simp [follow]
  | succ k ih =>
    have hlen : k < (w.rotate i.val).length := by rw [List.length_rotate,H.size];omega
    rw [List.take_succ_eq_append_getElem hlen, follow_append, ih (by omega),
      Nat.cast_succ,← add_assoc,H.next (i + ↑k),List.getElem_rotate]
    have index : (k+i.val) % w.length = (i+(↑k:Fin n)).val := by
      rw [H.size,Fin.val_add,Fin.val_natCast,Nat.mod_eq_of_lt (show k<n by omega),Nat.add_comm]
    simp only [index,follow]
    rfl

def atLetter (w : Word) (k : ℕ) : Letter := w[k]?.getD 0

lemma Loop.letter (H : Loop f w p) (i : Fin n) :
    p (i+1) = f (atLetter w i.val) (p i) := by
  rw [H.next,atLetter,List.getElem?_eq_getElem (show i.val<w.length by rw [H.size];omega)]
  rfl

def Distinct (d : Bool) (w : Word) (i k : ℕ) :=
  back d (atLetter w i) ≠ atLetter w ((i+k-1)%w.length)

def Reduced (d : Bool) (w : Word) (n : ℕ) : Prop :=
  ∀ i : Fin n, Distinct d w i.val 2

instance (d : Bool) (w : Word) (n : ℕ) : Decidable (Reduced d w n) := by
  unfold Reduced Distinct
  infer_instance

lemma Loop.shorter (H : Loop f w p) (U : Inverts d f)
    (i : Fin n) {k : ℕ} (hk : 2 ≤ k) (e : p (i+↑k) = p i)
    (bad : ¬ Distinct d w i.val k) :
    p (i+1+↑(k-2 : ℕ)) = p (i+1) := by
  unfold Distinct at bad
  have same := not_not.mp bad
  have dec : (i.val+k-1)%w.length = (i+↑(k-1:ℕ)).val := by
    rw [H.size,Fin.val_add,Fin.val_natCast,Nat.add_mod_mod,Nat.add_sub_assoc (by omega)]
  rw [dec] at same
  rw [show i+1+↑(k-2:ℕ)=i+↑(k-1:ℕ) by
    rw [show k-1=k-2+1 by omega,Nat.cast_add,Nat.cast_one];abel]
  have h := H.letter (i+↑(k-1:ℕ))
  rw [← same, add_assoc,← Nat.cast_succ, show (k-1).succ=k by omega,e] at h
  rw [H.letter i,h]
  simpa only [back_back] using (U (back d (atLetter w i.val)) (p (i+↑(k-1:ℕ)))).symm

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

lemma Loop.cycle (H : Loop f w p) (U : Uniform G d f)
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
    rw [next,H.letter]
    exact U.adj _ _


theorem Uniform.certify (U : Uniform G d f) (x : V) (hg : Girth G)
    (odd : ∀ m : ℕ, 1 ≤ m → ¬cycleGraph (2*m+1) ⊑ G)
    (h32 : ¬cycleGraph 32 ⊑ G)
    (h : Closed f w) (s : w.length=n) (red : Reduced d w n)
    (test : ∀ (i : Fin n) (k : ℕ), 22 ≤ k → 2*k ≤ n → k%2 = 0 → k ≠ 32 →
      Distinct d w i.val k → ¬ Closed f ((w.rotate i.val).take k)) :
    cycleGraph n ⊑ G := by
  classical
  obtain ⟨p,H⟩ := h.loop s x
  by_cases hp : Injective p
  · exact makeCycle p hp (fun i => by rw [H.letter];exact U.adj _ _)
  obtain ⟨m,hm,low⟩ := meets_half hp
  let ex : ∃ j, Meets p j := ⟨m,hm⟩
  let k := Nat.find ex
  have small : ∀ j, j < k → ¬ Meets p j := fun _ hj => Nat.find_min ex hj
  have least : k ≤ m := Nat.find_min' ex hm
  obtain ⟨hk,i,e⟩ : Meets p k := Nat.find_spec ex
  have h3 : 3 ≤ k := by
    by_contra! hn
    rcases (show k=1 ∨ k=2 by omega) with h|h
    · rw [h,Nat.cast_one,H.letter] at e
      exact (U.adj _ _).ne e.symm
    · have h2 := H.letter i
      have h1 := H.letter (i+1)
      rw [h, show (↑(2:ℕ) : Fin n)=1+1 by rw [show (2:ℕ) = 1+1 by rfl,Nat.cast_add,Nat.cast_one],← add_assoc,h1] at e
      apply red i
      rw [show i.val + 2 - 1 = i.val + 1 by omega,s,← loop_succ]
      apply U.inj (p (i+1))
      dsimp only
      rw [e,h2,U.inv]
  have : NeZero k := ⟨by omega⟩
  have hc := H.cycle U i e small
  have h22 : 22 ≤ k := by
    by_contra! hlt
    exact hg k h3 hlt hc
  have he : k%2=0 := by
    by_contra hne
    apply odd (k/2) (by omega)
    rwa [show 2*(k/2)+1=k by omega]
  apply (test i k h22 (by omega) he (by intro heq;exact h32 (heq ▸ hc)) ?_ ?_).elim
  · exact fun hn => small (k-2) (by omega)
      ⟨by omega,i+1,H.shorter U.inv i (by omega) e (fun t => t hn)⟩
  · exact U.transport (p i) ((H.along i (by omega : k ≤ n)).trans e)

end TwentyTwo.Labels
#print axioms TwentyTwo.Labels.Uniform.certify
