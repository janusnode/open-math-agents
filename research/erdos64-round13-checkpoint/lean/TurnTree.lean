import TurnPages
/-!
# A binary search through local turns

Each leaf either yields a smaller word, witnesses a forbidden overlap,
is periodic, or indexes the checked list of remaining words.
-/
namespace TwentyTwo.Dial.Turn
variable {s : Text} {b : Bool} {n q : ℕ}

def page (k : ℕ) : Option ℕ := pages[k/32]?.bind fun ws => ws[k%32]?

def leaf (s : Text) (q : ℕ) : Bool :=
  if q%4=1 then
    let t := sample s (q/8)
    earlier (if q/4%2=1 then t.map Bool.not else t) s
  else if q%4=2 then
    clash (q/4%2==1) (sample s (q/8/44)) (sample s (q/8%44))
  else
    decide (s.length=22) &&
    if q/4=0 then decide (s.rotate 2=s)
    else match page (q/4-1) with
      | some m => decide (letters 22 m=s)
      | none => false

def tree : ℕ → Text → ℕ → Bool
  | 0,_,_ => false
  | k+1,s,q =>
    if q%4=0 then
      let i := q/4%65536
      tree k (s++[false]) ((q >>> 18) % (2^i)) &&
        tree k (s++[true]) (q >>> (18+i))
    else leaf s q

def Covered (s : Text) := ∀ {x}, First x → s <+: x → ∃ m ∈ pages.flatten, letters 22 m=x

lemma join (l : s.length<22) (a : Covered (s++[false])) (b : Covered (s++[true])) :
    Covered s := by
  rintro x h ⟨r,rfl⟩
  cases r with
  | nil =>
    have k := h.1.1
    rw [List.append_nil] at k
    omega
  | cons v r =>
    cases v
    · exact a h ⟨r,by simp⟩
    · exact b h ⟨r,by simp⟩

lemma here (e : leaf s q=true) : Covered s := by
  intro x h px
  unfold leaf at e
  split at e
  · dsimp only at e
    split at e
    · exact (h.small px (q/8) true e).elim
    exact (h.small px (q/8) false e).elim
  split at e
  · exact (h.overlap px _ _ _ e).elim
  rw [Bool.and_eq_true,decide_eq_true_eq] at e
  obtain ⟨n,k⟩ := e
  have r := px.eq_of_length (n.trans h.1.1.symm)
  subst s
  split at k
  · exact (h.1.2.1 (of_decide_eq_true k)).elim
  split at k
  · rename_i m em
    refine ⟨m,?_,of_decide_eq_true k⟩
    obtain ⟨ws,mw,mm⟩ := Option.bind_eq_some_iff.mp em
    exact List.mem_flatten.mpr ⟨ws,List.mem_of_getElem? mw,List.mem_of_getElem? mm⟩
  contradiction

theorem tree_ok (e : tree n s q = true) (l : s.length+n ≤ 23) : Covered s := by
  induction n generalizing s q with
  | zero => simp [tree] at e
  | succ n ih =>
    rw [tree] at e
    split at e
    · obtain ⟨u,v⟩ := Bool.and_eq_true_iff.mp e
      cases n with
      | zero => simp [tree] at u
      | succ n =>
        exact join (by omega) (ih u (by simp;omega)) (ih v (by simp;omega))
    exact here e
end TwentyTwo.Dial.Turn
