import Any20Insert
/-!
# A tree of seven 20-cycles gives a 128-cycle

The faces may branch. Each new face is numbered starting at the one
edge where it meets a preceding face, called its parent, and must avoid
all other earlier faces. No restriction is placed on the position or
orientation of that edge within the parent.
-/
open SimpleGraph
open Fin.NatCast
namespace Twenty.Any
variable {V : Type} {G : SimpleGraph V} {n m : ℕ} {f : ℕ → Face G}

def Tree (f : ℕ → Face G) (n : ℕ) := ∀ j, j < n →
  ∃ i, i ≤ j ∧ ∃ k : Fin 20,
    Same ((f i).c k) ((f i).c (k+1)) ((f (j+1)).c 0) ((f (j+1)).c 1) ∧
    ∀ l, l ≤ j → ∀ x, x ∈ (f l).car → x ∈ (f (j+1)).car →
      l=i ∧ (x=(f (j+1)).c 0 ∨ x=(f (j+1)).c 1)

theorem Tree.border (h : Tree f n) :
    ∃ Q : Route G, Q.n=20+18*n ∧ Q.last=Q.v 0 ∧
      (∀ x, Q.sees x → ∃ i, i ≤ n ∧ x ∈ (f i).car) ∧
      ∀ i, i ≤ n → ∀ k, (∀ j, j ≤ n → j ≠ i → (f i).c k ∉ (f j).car) →
        Q.edge ((f i).c k) ((f i).c (k+1)) := by
  induction n with
  | zero =>
    let A := f 0
    let Q : Route G := {
      n := 20
      pos := by decide
      v := fun j => A.c (↑j)
      step := (A.ok.path 20).step
      inj := by
        intro i j hi hj he
        have ht := congrArg Fin.val (A.ok.inj he)
        simpa only [Fin.val_natCast,Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hj] using ht
    }
    refine ⟨Q,rfl,congrArg A.c (by decide : ((20:ℕ):Fin 20)=↑(0:ℕ)),?_,?_⟩
    · rintro _ ⟨j,_,rfl⟩
      exact ⟨0,le_rfl,A.mem _⟩
    · intro i hi k _
      rw [show i=0 by omega]
      refine ⟨k.val,k.isLt,Or.inl ?_⟩
      change A.c (↑k.val)=A.c k ∧ A.c (↑(k.val+1 : ℕ))=A.c (k+1)
      simp
  | succ n ih =>
    obtain ⟨P,hP,hc,hv,he⟩ := ih (fun j hj => h j (by omega))
    obtain ⟨i,hi,k,hs,ht⟩ := h n (by omega)
    let A := f (n+1)
    have hy : (f i).c k ∈ A.car := by
      rcases hs with ⟨e,_⟩|⟨e,_⟩
      · rw [e];exact A.mem 0
      · rw [e];exact A.mem 1
    have hp := he i hi k (fun j hj hn hj' =>
      hn (ht j hj _ hj' hy).1)
    have edge : P.edge (A.c 0) (A.c 1) := by
      rcases hs with ⟨e,t⟩|⟨e,t⟩ <;> rw [e,t] at hp
      · exact hp
      · exact Route.edge_symm hp
    have sep (x : V) (hx : P.sees x) (hx' : x ∈ A.car) : x=A.c 0 ∨ x=A.c 1 := by
      obtain ⟨j,hj,hj'⟩ := hv x hx
      exact (ht j hj x hj' hx').2
    obtain ⟨Q,hQ,hclose,hseen,hkeep,hnew⟩ := P.attach hc A edge sep
    refine ⟨Q,by omega,hclose,?_,?_⟩
    · intro x hx
      rcases hseen x hx with hp'|ha
      · obtain ⟨j,hj,hx'⟩ := hv x hp'
        exact ⟨j,by omega,hx'⟩
      · exact ⟨n+1,le_rfl,ha⟩
    · intro j hj t hpriv
      by_cases h : j=n+1
      · subst j
        apply hnew
        rintro rfl
        apply hpriv i (by omega) (by omega)
        rcases hs with ⟨e,_⟩|⟨_,e⟩ <;> rw [← e] <;> exact (f i).mem _
      apply hkeep _ _ (he j (by omega) t (fun l hl => hpriv l (by omega)))
      have hn := hpriv (n+1) le_rfl (by omega)
      rintro (⟨e,_⟩|⟨e,_⟩) <;> apply hn <;> rw [e] <;> exact A.mem _

theorem Tree.perimeter (h : Tree f n) : cycleGraph (20+18*n) ⊑ G := by
  obtain ⟨Q,hQ,hc,_⟩ := h.border
  rw [← hQ]
  exact Q.cycle hc (by omega)

theorem Tree.seven (h : Tree f 6) : cycleGraph 128 ⊑ G := h.perimeter

theorem Chord.tree (h : Chord f m) (hg : Girth G) (hn : n ≤ m) : Tree f n := by
  intro j hj
  have hh := h.follows j
  refine ⟨j,le_rfl,2,Or.inl ⟨hh.h0,hh.h1⟩,?_⟩
  intro l hl x hx hx'
  rcases hl.eq_or_lt with rfl|ht
  · exact ⟨rfl,hh.only' hg hx hx'⟩
  · exact (h.disjoint l (j+1) (by omega) (by omega) x hx hx').elim

theorem Chord.big (h : Chord f m) (hg : Girth G) (hm : 6 ≤ m) :
    cycleGraph 128 ⊑ G := (h.tree hg hm).seven

end Twenty.Any
#print axioms Twenty.Any.Tree.seven
#print axioms Twenty.Any.Chord.big
