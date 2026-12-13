import LiftTrace
/-!
# Testing collisions on a framed relator

A shortest collision determines a simple cycle of length at most half
the word length. The projection forgets one bit, so both possible return
phases must be tested. The matching frame conjugates the prefix whenever
a rotated word crosses a nontrivial return phase.
-/
namespace TwentyTwo.Framed
open SimpleGraph Function
open Fin.NatCast
open TwentyTwo.Labels (Word Letter follow follow_append seq)
variable {V F : Type} {G : SimpleGraph V} {t : Bool} {f : Letter → F → F}
  {R : F → F} {π : F → V} {w : Tagged} {n : ℕ} [NeZero n]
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



lemma Closed.simple_cyclic (cl : Closed f R w) (U : Uniform G t f R π)
    {k : ℕ} (hk : 3 ≤ k) (len : w.1.length = k) (i : Fin n) (x : F)
    (a : ∀ j : ℕ, j ≤ k → trace f π w.1 x j = p (i+↑j))
    (small : ∀ j, j < k → ¬ Meets p j) : cyclic w = true := by
  have pos : 0 < w.1.length := by omega
  apply U.straight_of_walk (v:=stretch w) (x:=x)
  intro j hj eq
  rw [stretch_length pos,len] at hj
  rw [stretch_left x j (by omega),a j (by omega)] at eq
  by_cases sub : j+2 ≤ k
  · rw [stretch_left x (j+2) (by omega),a _ sub,Nat.cast_add,← add_assoc] at eq
    exact small 2 (by omega) ⟨by omega,i+↑j,eq.symm⟩
  · rw [show j+2 = w.1.length+1 by omega,cl.wrap U _ pos,a 1 (by omega)] at eq
    apply small (k-2) (by omega)
    refine ⟨by omega,i+↑(1:ℕ),?_⟩
    rw [add_assoc,← Nat.cast_add,show 1+(k-2)=j by omega]
    exact eq

theorem Uniform.certify (U : Uniform G t f R π) (x : F) (hg : Girth G)
    (odd : ∀ m : ℕ, 1 ≤ m → ¬cycleGraph (2*m+1) ⊑ G)
    (h32 : ¬cycleGraph 32 ⊑ G)
    (h : Closed f R w) (s : w.1.length=n) (red : cyclic w = true)
    (test : ∀ (i : Fin n) (k : ℕ) (e : Bool), 22 ≤ k → 2*k ≤ n → k%2 = 0 → k ≠ 32 →
      let v : Tagged := ((rotate w i.val).1.take k,e)
      cyclic v = true → ¬ Closed f R v) : cycleGraph n ⊑ G := by
  classical
  let p := fun i : Fin n => trace f π w.1 x i.val
  obtain ⟨step,nb⟩ := h.ring U s x red
  by_cases hp : Injective p
  · exact makeCycle p hp step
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
  have h22 : 22 ≤ k := by
    by_contra! hlt
    exact hg k h3 hlt hc
  have he : k%2=0 := by
    by_contra hne
    apply odd (k/2) (by omega)
    rwa [show 2*(k/2)+1=k by omega]
  let v := (rotate w i.val).1.take k
  let y := seq f w.1 x i.val
  have len : v.length=k := by
    rw [show v=(rotate w i.val).1.take k from rfl,List.length_take,rotate_length,s,min_eq_left (by omega)]
  have a (j : ℕ) (hj : j ≤ k) : trace f π v y j = p (i+↑j) := by
    unfold trace seq v
    rw [List.take_take,min_eq_left hj]
    exact h.along U s x i j (by omega)
  have hv : π (follow f v y) = π y := by
    have ec := (a k le_rfl).trans e
    unfold trace seq at ec
    rw [← len,List.take_length] at ec
    exact ec
  obtain ⟨b,cl⟩ := U.transport v y hv
  exact (test i k b h22 (by omega) he (by intro heq;exact h32 (heq ▸ hc))
    (cl.simple_cyclic U h3 len i y a small) cl).elim

end TwentyTwo.Framed
#print axioms TwentyTwo.Framed.Uniform.certify
