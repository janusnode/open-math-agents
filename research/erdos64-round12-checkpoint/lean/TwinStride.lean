import TwinBond
/-!
# Joining arcs into short closed nonbacktracking walks

A turn between two consecutive nonmatching edges cannot occur in an
alternating 20-cycle. This extra restriction matters at length 20,
where girth alone gives no contradiction.
-/
open SimpleGraph Function
open Fin.NatCast
namespace Twenty.Twin
variable {V : Type} {G : SimpleGraph V} {M : V → V}

structure Stride (G : SimpleGraph V) where
  n : ℕ
  v : ℕ → V
  big : 1 ≤ n
  path : Path G v n

namespace Stride
def front (P : Stride G) := P.v 0
def next (P : Stride G) := P.v 1
def prev (P : Stride G) := P.v (P.n-1)
def back (P : Stride G) := P.v P.n

structure Fits (P Q : Stride G) : Prop where
  meet : P.back = Q.front
  ne : P.prev ≠ Q.next

lemma join (P Q : Stride G) (h : Fits P Q) : ∃ R : Stride G,
    R.n=P.n+Q.n ∧ R.front=P.front ∧ R.next=P.next ∧ R.prev=Q.prev ∧ R.back=Q.back := by
  let v (i : ℕ) := if i < P.n then P.v i else Q.v (i-P.n)
  have p := P.big
  have q := Q.big
  have a (i : ℕ) (hi : i ≤ P.n) : v i=P.v i := by
    rcases hi.eq_or_lt with rfl|lt
    · simp [v,show P.v P.n=Q.v 0 from h.meet]
    · exact if_pos lt
  have b (i : ℕ) (hi : P.n ≤ i) : v i=Q.v (i-P.n) := if_neg (not_lt.mpr hi)
  have path : Path G v (P.n+Q.n) := by
    constructor
    · intro i hi
      by_cases e : i < P.n
      · rw [a i e.le,a _ e]
        exact P.path.step _ e
      rw [b i (by omega),b _ (by omega),show i+1-P.n=i-P.n+1 by omega]
      exact Q.path.step _ (by omega)
    · intro i hi
      by_cases e : i+1 < P.n
      · rw [a i (by omega),a _ e]
        exact P.path.nb _ e
      by_cases f : P.n ≤ i
      · rw [b i f,b _ (by omega),show i+2-P.n=i-P.n+2 by omega]
        exact Q.path.nb _ (by omega)
      rw [a i (by omega),b _ (by omega),show i+2-P.n=1 by omega,show i=P.n-1 by omega]
      exact h.ne
  refine ⟨⟨P.n+Q.n,v,by omega,path⟩,rfl,a _ (by omega),a _ (by omega),?_,?_⟩
  · change v (P.n+Q.n-1)=Q.v (Q.n-1)
    rw [b _ (by omega),show P.n+Q.n-1-P.n=Q.n-1 by omega]
  · change v (P.n+Q.n)=Q.v Q.n
    rw [b _ (by omega),Nat.add_sub_cancel_left]


lemma cycle (P : Stride G) {n : ℕ} [NeZero n] (e : P.n=n)
    (h : Fits P P) (hg : Girth G) (lo : 3 ≤ n) (hi : n < 40) :
    let a := fun i : Fin n => P.v i.val
    Injective a ∧ (∀ i, G.Adj (a i) (a (i+1))) := by
  let a := fun i : Fin n => P.v i.val
  have endp : P.v n=P.v 0 := (congrArg P.v e.symm).trans h.meet
  have v1 : (1 : Fin n).val=1 := Nat.mod_eq_of_lt (by omega : 1<n)
  have v2 : (2 : Fin n).val=2 := Nat.mod_eq_of_lt (by omega : 2<n)
  have hs (i : Fin n) : G.Adj (a i) (a (i+1)) := by
    change G.Adj (P.v i.val) (P.v (i+1).val)
    have z := P.path.step i.val (by omega)
    rw [Fin.val_add,v1]
    by_cases u : i.val+1=n
    · rw [u,Nat.mod_self,← endp]
      rwa [u] at z
    rw [Nat.mod_eq_of_lt (by omega)]
    exact z
  have ht (i : Fin n) : a i ≠ a (i+2) := by
    change P.v i.val ≠ P.v (i+2).val
    rw [Fin.val_add,v2]
    by_cases u : i.val+1=n
    · rw [show i.val+2=n+1 by omega, Nat.add_mod_left,Nat.mod_eq_of_lt (by omega : 1<n),
        show i.val=P.n-1 by omega]
      exact h.ne
    by_cases w : i.val+2=n
    · rw [w,Nat.mod_self,← endp]
      have v := P.path.nb i.val (by omega)
      rwa [w] at v
    rw [Nat.mod_eq_of_lt (by omega)]
    exact P.path.nb _ (by omega)
  refine ⟨shortRing hg a hs ht ?_,hs⟩
  intro i j ne
  rw [Fin.val_sub,Fin.val_sub]
  rcases lt_or_gt_of_ne (show i.val ≠ j.val from fun u => ne (Fin.ext u)) with lt|gt
  · rw [show n-i.val+j.val = n+(j.val-i.val) by omega,Nat.add_mod_left,
      Nat.mod_eq_of_lt (by omega : j.val-i.val<n),Nat.mod_eq_of_lt (by omega)]
    omega
  · rw [show n-j.val+i.val = n+(i.val-j.val) by omega,Nat.add_mod_left,
      Nat.mod_eq_of_lt (by omega : i.val-j.val<n),Nat.mod_eq_of_lt (by omega)]
    omega

lemma test [Fintype V] [DecidableRel G.Adj] (S : Rules G M)
    (P : Stride G) (h : Fits P P) (lo : 3 ≤ P.n)
    (en : P.next ≠ M P.front) :
    20 ≤ P.n ∧ P.n ≠ 32 ∧ (P.n=20 → P.prev=M P.back) := by
  have cp (l : P.n < 40) : cycleGraph P.n ⊑ G := by
    let : NeZero P.n := ⟨by omega⟩
    obtain ⟨hi,hs⟩ := P.cycle rfl h S.hg lo l
    exact makeCycle _ hi hs
  refine ⟨le_of_not_gt (fun u => S.hg _ lo u (cp (by omega))),?_,?_⟩
  · intro e
    exact S.no32 (e ▸ cp (by omega))
  · intro e
    have g : Good G (fun i : Pos => P.v i.val) := by
      obtain ⟨hi,hs⟩ := P.cycle e h S.hg (by decide) (by decide)
      exact ⟨hi,hs⟩
    have u : P.front=M (P.v 19) := (S.alt _ g 19).mpr en
    rw [h.meet,u,S.inv]
    unfold prev
    rw [e]

end Stride
end Twenty.Twin
