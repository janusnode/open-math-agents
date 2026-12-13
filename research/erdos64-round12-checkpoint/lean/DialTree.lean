import DialLex
/-!
# Certificates for the binary tree of minimal words

An internal node splits on the next bit. A proper prefix may be pruned
using a smaller prefix or the common-interval test. At a leaf of length
twenty each possible phase is examined separately.
-/
namespace Twenty.Dial

def finishWord (d : Mode) (ws : List Word) (w : Word) (q : ℕ) : Bool :=
  let j := q/3%160
  let k := q/480
  let v := variant d w j
  if q%3=0 then decide (ok d (flag (j/2))) && earlier v.w w.w
  else if q%3=1 then decide (Bad (merge d v (variant d w k)))
  else decide (ws[q/3]?=some w)

def node (d : Mode) (ws : List Word) (s : Text) (q : ℕ) : Bool :=
  let j := q/4%160
  let k := q/640%160
  if q%4=0 then decide (ok d (flag (j/2))) && earlier (partialWord d s j) s
  else if q%4=1 then decide (ok d (flag (j/2))) && decide (ok d (flag (k/2))) &&
    clash (partialWord d s j) (partialWord d s k)
  else decide (s.length=20) &&
    (List.range (ways d / 2)).all fun i =>
      finishWord d ws ⟨s,flag i⟩ ((q >>> (2+17*i)) % 131072)

def tree (d : Mode) (ws : List Word) : ℕ → Text → ℕ → Bool
  | 0,s,q => node d ws s q
  | n+1,s,q =>
    if q%4=3 then
      let b := q/4%65536
      tree d ws n (s++[false]) ((q >>> 18) % 2^b) &&
        tree d ws n (s++[true]) (q >>> (18+b))
    else node d ws s q

def Covered (d : Mode) (ws : List Word) (s : Text) :=
  ∀ {u w : Word} {A : Arena d u}, Least A w → ∀ t, w.w=s++t → w ∈ ws

variable {d : Mode} {ws : List Word} {s : Text} {u w : Word} {A : Arena d u}
variable {q n : ℕ}

lemma flag_exists {h : Phase} (e : ok d h) : ∃ i, i<ways d/2 ∧ flag i=h := by
  refine ⟨h.1.toNat+2*h.2.toNat,?_⟩
  rcases h with ⟨a,b⟩
  cases d <;> cases a <;> cases b <;> first | decide | contradiction

lemma finishWord_ok (h : finishWord d ws w q=true) (a : Least A w) : w ∈ ws := by
  let j := q/3%160
  let v := variant d w j
  unfold finishWord at h
  dsimp only at h
  split at h
  · obtain ⟨he,t⟩ := Bool.and_eq_true_iff.mp h
    exact (a.forbid (a.1.variant j (of_decide_eq_true he)).begins t [] (by simp)).elim
  split at h
  · exact (A.S.reject A.x A.hg A.no32
      (A.S.merge_ok (A.S.variant_ok a.1.2.2 _) (A.S.variant_ok a.1.2.2 _))
      (of_decide_eq_true h)).elim
  exact List.mem_of_getElem? (of_decide_eq_true h)

lemma node_ok (h : node d ws s q=true) : Covered d ws s := by
  intro u w A a t e
  have b : Begins A s := by
    refine ⟨t,w.h,?_⟩
    rw [← e]
    exact a.1
  unfold node at h
  dsimp only at h
  split at h
  · obtain ⟨he,c⟩ := Bool.and_eq_true_iff.mp h
    exact (a.forbid (b.partialWord _ (of_decide_eq_true he)) c t e).elim
  split at h
  · obtain ⟨hh,c⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨he,hf⟩ := Bool.and_eq_true_iff.mp hh
    exact ((b.partialWord _ (of_decide_eq_true he)).no_clash
      (b.partialWord _ (of_decide_eq_true hf)) c).elim
  obtain ⟨hl,hs⟩ := Bool.and_eq_true_iff.mp h
  have l := of_decide_eq_true hl
  have n := a.1.1
  rw [e,List.length_append] at n
  have ht : t=[] := List.eq_nil_of_length_eq_zero (by omega)
  rw [ht,List.append_nil] at e
  obtain ⟨i,hi,ec⟩ := flag_exists a.1.2.1
  have z := List.all_eq_true.mp hs i (List.mem_range.mpr hi)
  rw [ec,← e] at z
  exact finishWord_ok z a

theorem Covered.branch (l : s.length < 20) (x : Covered d ws (s++[false]))
    (y : Covered d ws (s++[true])) : Covered d ws s := by
  intro u w A a t e
  cases t with
  | nil =>
    rw [List.append_nil] at e
    have n := a.1.1
    rw [e] at n
    omega
  | cons b t =>
    cases b
    · exact x a t (by simp [e])
    · exact y a t (by simp [e])

theorem tree_ok (h : tree d ws n s q=true) (l : s.length+n ≤ 20) : Covered d ws s := by
  induction n generalizing s q with
  | zero => exact node_ok h
  | succ n ih =>
    rw [tree] at h
    split at h
    · obtain ⟨x,y⟩ := Bool.and_eq_true_iff.mp h
      apply Covered.branch (by omega)
      · exact ih x (by simp;omega)
      · exact ih y (by simp;omega)
    · exact node_ok h

def Denials (d : Mode) (ws : List Word) := ∀ w ∈ ws, Denied d w

lemma Denials.nil : Denials d [] := by simp [Denials]
lemma Denials.cons (s : Denied d w) (r : Denials d ws) : Denials d (w::ws) := by
  intro v h
  rcases List.mem_cons.mp h with rfl|hv
  · exact s
  · exact r _ hv

def Solved (d : Mode) := ∀ w : Word, w.w.length=20 → ok d w.h → Denied d w

theorem resolve (c : Covered d ws []) (r : Denials d ws) : Solved d := by
  intro w s h A
  obtain ⟨v,a⟩ := exists_least (A:=A) ⟨s,h,A.start⟩
  apply r v (c a v.w rfl)
  exact ⟨A.V,A.F,A.G,A.π,A.R,A.T,A.H,A.x,A.S,A.hg,A.odd,A.no32,A.no64,A.no128,a.1.2.2⟩

end Twenty.Dial
#print axioms Twenty.Dial.resolve
