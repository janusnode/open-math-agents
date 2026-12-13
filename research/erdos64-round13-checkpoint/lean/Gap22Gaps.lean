import Gap22Gap
/-!
# The only possible runs are one, two, three, five and six

A partial overlap along a nonmatching path rules out runs longer than
six unless a whole face avoids the matching. A six-edge overlap
starting on a matching edge excludes coexistence of five and six.
-/
open SimpleGraph Function
open Fin.NatCast
namespace TwentyTwo.Ports.Run
variable {V : Type} {G : SimpleGraph V} {M : V → V}
variable {a b : Ring V} {r : ℕ}

lemma rotMark (M : V → V) (a : Ring V) (m i : Fin 22) :
    Mark M (atIndex a m) i ↔ Mark M a (i+m) := by
  simp only [Mark,atIndex,add_right_comm i 1 m]

def Free (M : V → V) (a : Ring V) (r : ℕ) :=
  ∀ j : ℕ, j<r → ¬Mark M a ↑j

def Hits (G : SimpleGraph V) (M : V → V) :=
  ∀ a : Ring V, Good G a → ∃ i, Mark M a i

def Has (G : SimpleGraph V) (M : V → V) (r : ℕ) :=
  ∃ a : Ring V, Good G a ∧ Gap M a r

variable [Fintype V] [DecidableRel G.Adj]
variable (S : Setting G M)
include S

lemma along (ha : Good G a) (hb : Good G b)
    (fa : Free M a r) (fb : Free M b r) (hr : 0<r) :
    ∃ g : G ≃g G, ∀ j : ℕ, j ≤ r → a ↑j=g (b ↑j) := by
  obtain ⟨g,h0,h1⟩ := S.nt _ _ _ _ (hb.step 0) (fb 0 hr) (ha.step 0) (fa 0 hr)
  refine ⟨g,?_⟩
  intro j hj
  induction j using Nat.strong_induction_on with
  | h j ih =>
    match j with
    | 0 => exact h0.symm
    | 1 => exact h1.symm
    | k+2 =>
      have zn := ih k (by omega) (by omega)
      have e := ih (k+1) (by omega) (by omega)
      have ne : ¬ Mark M (g ∘ b) (↑(k+1:ℕ)) :=
        (match_map S g _).not.mpr (fb _ (by omega))
      rw [Nat.cast_succ] at e ne
      rw [Nat.cast_succ,Nat.cast_succ]
      refine line S ha (hb.map g) _ zn e (fa _ (by omega)) ?_
      apply iff_of_false _ ne
      simpa only [Nat.cast_succ] using fa (k+1) (by omega)

theorem partialMeet (ha : Good G a) (hb : Good G b)
    (fa : Free M a r) (fb : Free M b r) (hr : 0<r)
    (l : ¬Mark M a 21) (l' : Mark M b 21)
    (y : Mark M a ↑r) (y' : ¬Mark M b ↑r) :
    ∃ g : G ≃g G, Meet G a (g ∘ b) r := by
  obtain ⟨g,he⟩ := along S ha hb fa fb hr
  refine ⟨g,ha,hb.map g,he 0 (by omega),he r le_rfl,?_,?_⟩
  · intro e
    have x : a 0=g (b 0) := he 0 (by omega)
    apply l
    change a 0=M (a 21)
    rw [e,x]
    exact ((match_map S g 21).mpr l')
  · intro e
    apply y'
    apply (match_map S g _).mp
    exact e.symm.trans (y.trans (congrArg M (he r le_rfl)))

theorem noSeven (H : Hits G M) (ha : Good G a) (f : Free M a 7) : False := by
  obtain ⟨i,hi⟩ := H a ha
  have p : ∃ j : ℕ, Mark M a ↑j := ⟨i.val,by simpa using hi⟩
  classical
  let m := Nat.find p
  have hm : Mark M a ↑m := Nat.find_spec p
  have low : 7 ≤ m := by by_contra! h; exact f m h hm
  let b := flip (atIndex a ↑m)
  have hb := (ha.atIndex ↑m).flip
  have pre : Mark M b 21 := by
    unfold b
    rw [turnMark S,show (↑m:Fin 22)-21-1=↑m by
      rw [sub_sub,show (21:Fin 22)+1=0 by decide,sub_zero]]
    exact hm
  have fr : Free M b 7 := by
    intro j hj
    unfold b
    rw [turnMark S,sub_sub,← Nat.cast_succ]
    have e : (↑m:Fin 22)-↑j.succ = ↑(m-j.succ:ℕ) := by
      symm
      apply eq_sub_iff_add_eq.mpr
      rw [← Nat.cast_add,Nat.sub_add_cancel (by omega : j.succ ≤ m)]
    rw [e]
    exact Nat.find_min p (by change m-j.succ < m;omega)
  let c := flip (atIndex b 6)
  have fc : Free M c 6 := by
    intro j hj
    unfold c
    rw [turnMark S]
    interval_cases j
    · exact fr 5 (by decide)
    · exact fr 4 (by decide)
    · exact fr 3 (by decide)
    · exact fr 2 (by decide)
    · exact fr 1 (by decide)
    · exact fr 0 (by decide)
  have cl : ¬ Mark M c 21 := by unfold c; rw [turnMark S]; exact fr 6 (by decide)
  have cr : Mark M c ↑(6:ℕ) := by unfold c; rw [turnMark S]; exact pre
  obtain ⟨g,h⟩ := partialMeet S (hb.atIndex 6).flip hb fc (fun i h => fr i (by omega))
    (by decide) cl pre cr (fr 6 (by decide))
  exact noSix S h

theorem separate (h : Has G M 7) (h' : Has G M 8) : False := by
  obtain ⟨a,ha,f⟩ := h
  obtain ⟨b,hb,q⟩ := h'
  obtain ⟨g,h0,h1,hl,h2⟩ := startM S ha hb f.first q.first true
  change a 2=g (b 2) at h2
  have h3 := line S ha (hb.map g) 1 h1 h2 (f.inside 1 (by decide) (by decide))
    (iff_of_false (f.inside 2 (by decide) (by decide))
      ((match_map S g _).not.mpr (q.inside 2 (by decide) (by decide))))
  have h4 := line S ha (hb.map g) 2 h2 h3 (f.inside 2 (by decide) (by decide))
    (iff_of_false (f.inside 3 (by decide) (by decide))
      ((match_map S g _).not.mpr (q.inside 3 (by decide) (by decide))))
  have h5 := line S ha (hb.map g) 3 h3 h4 (f.inside 3 (by decide) (by decide))
    (iff_of_false (f.inside 4 (by decide) (by decide))
      ((match_map S g _).not.mpr (q.inside 4 (by decide) (by decide))))
  have h6 := line S ha (hb.map g) 4 h4 h5 (f.inside 4 (by decide) (by decide))
    (iff_of_false (f.inside 5 (by decide) (by decide))
      ((match_map S g _).not.mpr (q.inside 5 (by decide) (by decide))))
  apply noSix S (a:=a) (b:=g ∘ b)
  refine ⟨ha,hb.map g,h0,h6,hl,?_⟩
  intro e
  apply q.inside 6 (by decide) (by decide)
  exact (match_map S g _).mp (e.symm.trans (f.last.trans (congrArg M h6)))

theorem possibilities (H : Hits G M) (ha : Good G a) (h : Mark M a 0) :
    Gap M a 3 ∨ Gap M a 4 ∨ Gap M a 5 ∨ Gap M a 7 ∨ Gap M a 8 := by
  have h1 : ¬ Mark M a 1 := next_not S ha h
  by_cases h2 : Mark M a 2
  · left
    refine ⟨by decide,h,?_,h2⟩
    intro i hi hi'; have : i ≤ 1 := by omega
    interval_cases i
    · exact h1
  right
  by_cases h3 : Mark M a 3
  · left
    refine ⟨by decide,h,?_,h3⟩
    intro i hi hi'; have : i ≤ 2 := by omega
    interval_cases i
    · exact h1
    · exact h2
  right
  by_cases h4 : Mark M a 4
  · left
    refine ⟨by decide,h,?_,h4⟩
    intro i hi hi'; have : i ≤ 3 := by omega
    interval_cases i
    · exact h1
    · exact h2
    · exact h3
  right
  have h5 : ¬ Mark M a 5 := by
    intro h5
    apply noFour S ha
    refine ⟨by decide,h,?_,h5⟩
    intro i hi hi'; have : i ≤ 4 := by omega
    interval_cases i
    · exact h1
    · exact h2
    · exact h3
    · exact h4
  by_cases h6 : Mark M a 6
  · left
    refine ⟨by decide,h,?_,h6⟩
    intro i hi hi'; have : i ≤ 5 := by omega
    interval_cases i
    · exact h1
    · exact h2
    · exact h3
    · exact h4
    · exact h5
  right
  have h7 : Mark M a 7 := by
    by_contra hn
    apply noSeven S H (ha.atIndex 1)
    intro i hi
    rw [rotMark]
    interval_cases i
    · exact h1
    · exact h2
    · exact h3
    · exact h4
    · exact h5
    · exact h6
    · exact hn
  refine ⟨by decide,h,?_,h7⟩
  intro i hi hi'; have : i ≤ 6 := by omega
  interval_cases i
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6

end TwentyTwo.Ports.Run
