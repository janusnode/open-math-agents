import TwinBase
/-!
# Aligning all the matching slots around one central face

In a graph with no odd cycle, the length parity of a walk is determined
by its endpoints. The proof cuts any repeated vertex out of a shortest
odd closed walk.
-/
open SimpleGraph Function
open Fin.NatCast
namespace Twenty.Twin
open Halo
variable {V : Type} {G : SimpleGraph V} {M : V → V}
variable {x y z : V} {n m : ℕ} {a b : Ring V}

def Reach (G : SimpleGraph V) (x y : V) (n : ℕ) :=
  ∃ f : ℕ → V, f 0=x ∧ f n=y ∧ ∀ i, i<n → G.Adj (f i) (f (i+1))

lemma Reach.trans (A : Reach G x y n) (B : Reach G y z m) : Reach G x z (n+m) := by
  obtain ⟨f,rfl,rfl,hf⟩ := A
  obtain ⟨g,e,rfl,hg⟩ := B
  let p (i : ℕ) := if i<n then f i else g (i-n)
  have left (i : ℕ) (h : i≤n) : p i=f i := by
    rcases h.eq_or_lt with rfl|l
    · simp [p,e]
    · exact if_pos l
  have right (i : ℕ) (h : n ≤ i) : p i=g (i-n) := if_neg (not_lt.mpr h)
  refine ⟨p,left 0 (by omega),by rw [right _ (by omega),Nat.add_sub_cancel_left],?_⟩
  intro i hi
  by_cases h : i<n
  · rw [left _ h.le,left _ h]
    exact hf i h
  rw [right _ (by omega),right _ (by omega),show i+1-n=i-n+1 by omega]
  exact hg _ (by omega)

lemma Reach.symm (A : Reach G x y n) : Reach G y x n := by
  obtain ⟨f,rfl,rfl,hf⟩ := A
  refine ⟨fun i => f (n-i),by simp,by simp,?_⟩
  intro i hi
  dsimp only
  rw [show n-i=n-(i+1)+1 by omega]
  exact (hf _ (by omega)).symm

lemma Reach.ring (h : Good G a) (i : Pos) : Reach G (a 0) (a i) i.val :=
  ⟨fun j => a ↑j,by simp,by simp,(h.path i.val).step⟩

def Based (G : SimpleGraph V) (x : V) (a : Ring V) :=
  ∃ n, n%2=0 ∧ Reach G x (a 0) n

lemma Based.root (x : V) (h : a 0=x) : Based G x a :=
  ⟨0,rfl,fun _ => x,rfl,h.symm,fun i e => by omega⟩

lemma Based.shift (h : Based G x a) (ga : Good G a) (i : Slot) :
    Based G x (atIndex a (pos i)) := by
  obtain ⟨n,e,p⟩ := h
  refine ⟨n+(pos i).val,by rw [pos_val];omega,?_⟩
  simpa [atIndex] using p.trans (Reach.ring ga (pos i))

lemma Based.neighbor (h : Based G x a) (ga : Good G a) {i : Slot}
    (e : b 0=a (pos i)) : Based G x b := by
  obtain ⟨n,t,p⟩ := h
  exact ⟨n+(pos i).val,by rw [pos_val];omega,e.symm ▸ p.trans (Reach.ring ga (pos i))⟩

lemma Reach.even (odd : ∀ m : ℕ, 1 ≤ m → ¬ cycleGraph (2*m+1) ⊑ G)
    (h : Reach G x x n) : n%2=0 := by
  induction n using Nat.strong_induction_on generalizing x with
  | h n ih =>
    obtain ⟨f,rfl,e,hf⟩ := h
    by_contra no
    by_cases rep : ∃ i j, i<j ∧ j<n ∧ f i=f j
    · obtain ⟨i,j,ij,jn,s⟩ := rep
      have p : Reach G (f i) (f i) (j-i) := by
        refine ⟨fun l => f (i+l),by simp,?_,fun k hk => ?_⟩
        · simpa [Nat.add_sub_of_le ij.le] using s.symm
        · dsimp only
          rw [← add_assoc]
          exact hf _ (by omega)
      have q : Reach G (f 0) (f i) i := ⟨f,rfl,rfl,fun k hk => hf k (by omega)⟩
      have r : Reach G (f i) (f 0) (n-j) := by
        refine ⟨fun l => f (j+l),by simpa using s.symm,?_,fun k hk => ?_⟩
        · simpa [Nat.add_sub_of_le jn.le] using e
        · dsimp only
          rw [← add_assoc]
          exact hf _ (by omega)
      have := ih _ (by omega) p
      have := ih _ (by omega) (q.trans r)
      omega
    have n3 : 3≤n := by
      by_contra! v
      have e1 : n=1 := by omega
      subst n
      exact (hf 0 (by decide)).ne e.symm
    let : NeZero n := ⟨by omega⟩
    have cyc : cycleGraph n ⊑ G := by
      apply makeCycle (fun i => f i.val)
      · intro i j eij
        rcases lt_trichotomy i.val j.val with l|l|l
        · exact (rep ⟨_,_,l,j.isLt,eij⟩).elim
        · exact Fin.ext l
        · exact (rep ⟨_,_,l,i.isLt,eij.symm⟩).elim
      · intro i
        have hv := hf i.val i.isLt
        rw [Fin.val_add,show (1 : Fin n).val = 1 from Nat.mod_eq_of_lt (show 1 < n by omega)]
        by_cases z : i.val+1<n
        · rwa [Nat.mod_eq_of_lt z]
        rw [show i.val+1=n by omega,Nat.mod_self]
        rwa [show i.val+1=n by omega,e] at hv
    exact (odd (n/2) (by omega)) ((show n=2*(n/2)+1 by omega) ▸ cyc)

lemma Based.parity [Fintype V] [DecidableRel G.Adj] (S : Rules G M)
    (ha : Based G x a) (hb : Based G x b) (ga : Good G a) (gb : Good G b) {i j : Pos}
    (e : a i=b j) : i.val%2 = j.val%2 := by
  obtain ⟨n,hn,p⟩ := ha
  obtain ⟨m,hm,q⟩ := hb
  have l := p.trans (Reach.ring ga i)
  have r := q.trans (Reach.ring gb j)
  rw [e] at l
  have := (l.trans r.symm).even S.odd
  omega

end Twenty.Twin
