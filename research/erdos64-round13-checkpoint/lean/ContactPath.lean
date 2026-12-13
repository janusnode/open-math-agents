import ContactSpec
open SimpleGraph Function
open Fin.NatCast
namespace TwentyTwo.Star
variable {V : Type} {G : SimpleGraph V}

structure Trail (G : SimpleGraph V) where
  n : ℕ
  v : ℕ → V
  big : 1 ≤ n
  path : Path G v n

namespace Trail
def front (P : Trail G) := P.v 0
def next (P : Trail G) := P.v 1
def prev (P : Trail G) := P.v (P.n-1)
def back (P : Trail G) := P.v P.n

structure Fits (P Q : Trail G) : Prop where
  meet : P.back = Q.front
  ne : P.prev ≠ Q.next

lemma join (P Q : Trail G) (h : Fits P Q) : ∃ R : Trail G,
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

lemma close (P : Trail G) (e : P.n=32) (h : Fits P P) (hg : Girth G) :
    cycleGraph 32 ⊑ G := by
  let a := fun i : Fin 32 => P.v i.val
  have endp : P.v 32=P.v 0 := (congrArg P.v e.symm).trans h.meet
  have hs (i : Fin 32) : G.Adj (a i) (a (i+1)) := by
    change G.Adj (P.v i.val) (P.v (i+1).val)
    have z := P.path.step i.val (by omega)
    by_cases u : i.val=31
    · rw [u,show (i+1).val=0 by omega,← endp]
      rwa [u] at z
    rw [show (i+1).val=i.val+1 by omega]
    exact z
  have ht (i : Fin 32) : a i ≠ a (i+2) := by
    change P.v i.val ≠ P.v (i+2).val
    by_cases u : i.val=31
    · rw [show i.val=P.n-1 by omega,show (i+2).val=1 by omega]
      exact h.ne
    by_cases w : i.val=30
    · rw [show (i+2).val=0 by omega,← endp]
      have v := P.path.nb i.val (by omega)
      rwa [show i.val+2=32 by omega] at v
    rw [show (i+2).val=i.val+2 by omega]
    exact P.path.nb _ (by omega)
  exact makeCycle a (shortRing hg a hs ht (by decide +kernel)) hs

end Trail

/-- Evenness of any closed walk, using only an exclusion for simple odd cycles. -/
lemma even_of_closed (odd : ∀ m : ℕ, 1 ≤ m → ¬cycleGraph (2*m+1) ⊑ G)
    (n : ℕ) (f : ℕ → V) (h : f n=f 0)
    (e : ∀ i, i<n → G.Adj (f i) (f (i+1))) : n%2=0 := by
  induction n using Nat.strong_induction_on generalizing f with
  | h n ih =>
    by_contra ne
    have l : 3 ≤ n := by
      have t : n ≠ 1 := by
        rintro rfl
        exact (e 0 (by decide)).ne h.symm
      omega
    have : NeZero n := ⟨by omega⟩
    by_cases inj : Injective (fun i : Fin n => f i.val)
    · have eq : 2*(n/2)+1 = n := by omega
      apply odd (n/2) (by omega)
      rw [eq]
      apply makeCycle _ inj
      intro i
      rw [Fin.val_add,show (1 : Fin n).val = 1 from Nat.mod_eq_of_lt (show (1 : ℕ) < n by omega)]
      by_cases hi : i.val+1<n
      · rw [Nat.mod_eq_of_lt hi]
        exact e _ i.isLt
      have u := e i.val i.isLt
      rw [show i.val+1=n by omega,h] at u
      rwa [show i.val+1=n by omega,Nat.mod_self]
    have dup : ∃ i j, i < j ∧ j < n ∧ f i=f j := by
      unfold Injective at inj
      push Not at inj
      obtain ⟨i,j,d,k⟩ := inj
      change f i.val=f j.val at d
      rcases lt_or_gt_of_ne (show i.val ≠ j.val from fun t => k (Fin.ext t)) with lt|lt
      · exact ⟨_,_,lt,j.isLt,d⟩
      · exact ⟨_,_,lt,i.isLt,d.symm⟩
    obtain ⟨i,j,lt,b,d⟩ := dup
    have h1 := ih (j-i) (by omega) (fun k => f (i+k)) (by simpa [Nat.add_sub_of_le lt.le] using d.symm)
      (fun k hk => e (i+k) (by omega))
    let g := fun k => f (if k < i then k else k+(j-i))
    have go (u : ℕ) (a : u ≤ i) : g u=f u := by
      rcases a.eq_or_lt with rfl|hu
      · simp [g,Nat.add_sub_of_le lt.le,d]
      · simp [g,hu]
    have gb (u : ℕ) (a : i ≤ u) : g u=f (u+(j-i)) := by simp [g,not_lt.mpr a]
    have h2 := ih (n-(j-i)) (by omega) g (by
      rw [go 0 (by omega),gb _ (by omega),Nat.sub_add_cancel (by omega),h]) (by
      intro k hk
      by_cases a : k < i
      · rw [go k a.le,go _ a]
        exact e _ (by omega)
      rw [gb k (by omega),gb _ (by omega),show k+1+(j-i)=k+(j-i)+1 by omega]
      exact e _ (by omega))
    omega

variable (hg : Girth G)
  (odd : ∀ m : ℕ, 1 ≤ m → ¬ cycleGraph (2*m+1) ⊑ G) (no : ¬cycleGraph 32 ⊑ G)
include hg odd no
lemma test (P : Trail G) (cl : P.Fits P) : valid P.n := by
  refine ⟨le_of_not_gt (fun h => P.path.ne hg P.big h cl.meet.symm),
    even_of_closed odd P.n P.v cl.meet P.path.step,fun h => no (P.close h cl hg)⟩

lemma tri (P Q R : Trail G) (a : P.Fits Q) (b : Q.Fits R) (c : R.Fits P) :
    valid (P.n+Q.n+R.n) := by
  obtain ⟨T,nT,fT,oT,pT,bT⟩ := P.join Q a
  have tr : T.Fits R := ⟨by rw [bT,b.meet],by rw [pT];exact b.ne⟩
  obtain ⟨U,nU,fU,oU,pU,bU⟩ := T.join R tr
  have cl : U.Fits U := ⟨by rw [bU,fU,fT,c.meet],by rw [pU,oU,oT];exact c.ne⟩
  rw [← nT,← nU]
  exact test hg odd no U cl
end TwentyTwo.Star
