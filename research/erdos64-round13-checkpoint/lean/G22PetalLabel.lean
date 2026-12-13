import G22Line
import Star22
import ContactSpec

/-! Uniform labels turn a chosen overlap into an actual pair of cycles.
A contact of two exterior paths forces a finite string comparison. -/
open SimpleGraph Function
open Fin.NatCast
namespace TwentyTwo.Labels
open TwentyTwo.Star
variable {V : Type} {G : SimpleGraph V} {A B C : Ring V} {l m n : Line}
  {d : Bool} {f : Letter → V → V} {i j : Index} {x y p q t : ℕ} {u : Bool}

lemma Face.moveTo (h : Face G d f B m) (v : V) :
    ∃ C, Face G d f C m ∧ C 0 = v := by
  obtain ⟨g,e,comm⟩ := h.U.trans (B 0) v
  refine ⟨fun r => g (B r), ⟨h.U,h.good.map g,?_⟩,e⟩
  intro r
  rw [← comm, h.step]

lemma Face.prev (h : Face G d f A l) (i : Index) : f (back d (l (i-1))) (A i) = A (i-1) := by
  have e := h.U.inv (l (i-1)) (A (i-1))
  rwa [h.step,sub_add_cancel] at e

lemma Face.next_iff (h : Face G d f A l) (k : Face G d f B m) (e : A i = B j) :
    A (i+1) = B (j+1) ↔ l i = m j := by
  rw [← h.step,← k.step,e]
  exact (h.U.inj _).eq_iff

lemma Face.prev_iff (h : Face G d f A l) (k : Face G d f B m) (e : A i = B j) :
    A (i-1) = B (j-1) ↔ l (i-1) = m (j-1) := by
  rw [← h.prev, ← k.prev, e]
  have hb : Injective (back d) := LeftInverse.injective (back_back d)
  exact (h.U.inj _).eq_iff.trans hb.eq_iff

/-- A common string of length x with both bordering letters different. -/
def Attach (l m : Line) (i : Index) (x : ℕ) : Prop :=
  0 < x ∧ x ≤ 11 ∧ m (-1) ≠ l (i-1) ∧ m x ≠ l (i+↑x) ∧
    ∀ r : ℕ, r < x → m r = l (i+↑r)

lemma Face.petal (h : Face G d f A l) (k : Face G d f B m) (a : Attach l m i x) :
    ∃ C, Face G d f C m ∧ Petal G A i x C := by
  obtain ⟨C,hC,h0⟩ := k.moveTo (A i)
  obtain ⟨pos,le,left,right,agree⟩ := a
  have along (r : ℕ) (hr : r ≤ x) : C r = A (i+↑r) := by
    induction r with
    | zero => simpa
    | succ r ih =>
      rw [Nat.cast_succ, ← add_assoc]
      exact (hC.next_iff h (ih (by omega))).mpr (agree r hr)
  refine ⟨C,hC,h.good,hC.good,pos,le,along,?_,?_⟩
  · exact fun e => left ((hC.prev_iff h h0).mp e)
  · exact fun e => right ((hC.next_iff h (along x le_rfl)).mp e)

def track (C : Ring V) (q t : ℕ) (u : Bool) : Ring V :=
  fun j => if u then C (-↑q-j) else C (-↑(q+t)+j)

def readTrack (d : Bool) (n : Line) (q t : ℕ) (u : Bool) : Line :=
  fun j => if u then back d (n (-↑q-j-1)) else n (-↑(q+t)+j)

lemma Face.trace (h : Face G d f C n) (q t : ℕ) (u : Bool) :
    Face G d f (track C q t u) (readTrack d n q t u) := by
  have hs (j : Index) : f (readTrack d n q t u j) (track C q t u j) = track C q t u (j+1) := by
    cases u
    · simp only [readTrack,track,Bool.false_eq_true,if_false,← add_assoc,h.step]
    · simp only [readTrack,track,if_true,← sub_sub,h.prev]
  refine ⟨h.U,⟨?_,fun i => by rw [← hs];exact h.U.adj _ _⟩,hs⟩
  intro i j e
  cases u
  · exact add_left_cancel (h.good.inj e)
  · exact sub_right_injective (h.good.inj e)

def Matching (d : Bool) (m n : Line) (x p q t : ℕ) (u : Bool) : Prop :=
  let r := readTrack d n q t u
  m (↑(x+p)-1) ≠ r (-1) ∧ m (↑(x+p+t)) ≠ r t ∧
    ∀ j : ℕ, j < t → m (↑(x+p)+↑j) = r j

lemma Face.matching (h : Face G d f B m) (k : Face G d f C n) (e : Contact B C x y p q t u) :
    Matching d m n x p q t u := by
  obtain ⟨along,left,right⟩ := e
  have ha (j : ℕ) (hj : j ≤ t) : B (↑(x+p)+↑j) = track C q t u j := by
    simpa [track,apply_ite C] using along j hj
  have a0 : B (↑(x+p)) = track C q t u 0 := by simpa using ha 0 (Nat.zero_le _)
  have at' : B (↑(x+p+t)) = track C q t u t := by
    rw [Nat.cast_add (x+p) t]
    exact ha t le_rfl
  have g := k.trace q t u
  refine ⟨?_,?_,?_⟩
  · intro he
    have hh := (h.prev_iff g a0).mpr (by simpa using he)
    exact left (by simpa [track,apply_ite C,sub_eq_add_neg] using hh)
  · intro he
    have hh := (h.next_iff g at').mpr he
    apply right
    cases u <;> simp only [track,Bool.false_eq_true,if_false,if_true] at hh ⊢
    · rw [hh];congr 1;rw [Nat.cast_add];abel
    · rw [hh];congr 1;rw [Nat.cast_add];abel
  · intro j hj
    exact (h.next_iff g (ha j hj.le)).mp (by simpa [add_assoc] using ha (j+1) hj)

end TwentyTwo.Labels
