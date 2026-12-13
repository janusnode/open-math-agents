import Thread22Canonical
import Thread22Tree
open SimpleGraph
open Fin.NatCast
namespace TwentyTwo.Thread
open Ports.Run
variable {V : Type} {G : SimpleGraph V} {M : V → V} {a : Ring V} {w p n : ℕ}

/-- e=true forbids runs of five nonmatching edges. When e=false we
exclude runs of six. The overlap obstruction justifies one of these
choices throughout the graph. -/
def longStep (e : Bool) : ℕ := if e then 7 else 6

def listed (w : Word) : Bool :=
  let c := canonical w
  if c=1398101 then decide (w=1398101) else directory.find c

def scan (e : Bool) : ℕ → ℕ → Word → Bool
  | 0,n,w => if n=22 then listed w else true
  | f+1,n,w =>
    if n<22 then
      let p := w ||| (1 <<< n)
      scan e f (n+2) p && scan e f (n+3) p &&
        scan e f (n+4) p && scan e f (n+longStep e) p
    else if n=22 then listed w else true

structure Prefix (M : V → V) (a : Ring V) (n w : ℕ) : Prop where
  here : Mark M a ↑n
  digits : ∀ j : ℕ, w.testBit j = true ↔ j<n ∧ Mark M a ↑j

lemma Prefix.add (h : Prefix M a n w) (d : ℕ)
    (g : Gap M (atIndex a ↑n) (d+1)) :
    Prefix M a (n+d) (w ||| (1 <<< n)) := by
  have b := g.lo
  constructor
  · have e := g.last
    rwa [rotMark,Nat.cast_succ,add_sub_cancel_right,add_comm,← Nat.cast_add] at e
  intro j
  have q : (1 <<< n : ℕ)=2^n := by simp [Nat.shiftLeft_eq]
  rw [q,Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,h.digits,decide_eq_true_eq]
  constructor
  · rintro (⟨s,v⟩|rfl)
    · exact ⟨by omega,v⟩
    exact ⟨by omega,h.here⟩
  rintro ⟨s,v⟩
  by_cases l : j ≤ n
  · rcases l.eq_or_lt with rfl|l
    · exact .inr rfl
    exact .inl ⟨l,v⟩
  exfalso
  apply g.inside (j-n) (by omega) (by omega)
  rw [rotMark,← Nat.cast_add,Nat.sub_add_cancel (by omega)]
  exact v

variable [Fintype V] [DecidableRel G.Adj]

def Prohibit (G : SimpleGraph V) (M : V → V) (e : Bool) :=
  if e then ¬Has G M 7 else ¬Has G M 8

lemma cover_aux (S : Setting G M) (H : Hits G M) (ha : Good G a) (z : Mark M a 0)
    {e : Bool} (ban : Prohibit G M e)
    {k n w : ℕ} (h : Prefix M a n w) (small : n≤22) (enough : 22 ≤ n+2*k)
    (pass : scan e k n w=true) :
    ∃ p, Glyph M a p ∧ listed p=true := by
  induction k generalizing n w with
  | zero =>
    have eq : n=22 := by omega
    subst n
    exact ⟨w,fun i => by rw [h.digits];simp [i.isLt],by simpa [scan] using pass⟩
  | succ k ih =>
    by_cases lt : n<22
    · rw [scan,if_pos lt] at pass
      simp only [Bool.and_eq_true] at pass
      obtain ⟨⟨⟨ok2,ok3⟩,ok4⟩,okL⟩ := pass
      have more (d : ℕ) (g : Gap M (atIndex a ↑n) (d+1))
          (test : scan e k (n+d) (w ||| (1 <<< n))=true) :
          ∃ p, Glyph M a p ∧ listed p=true := by
        have b := g.lo
        have le : n+d≤22 := by
          by_contra! big
          apply g.inside (22-n) (by omega) (by omega)
          rw [rotMark,← Nat.cast_add,Nat.sub_add_cancel lt.le]
          exact z
        exact ih (h.add d g) le (by omega) test
      have adj : Mark M (atIndex a ↑n) 0 := by simpa [rotMark] using h.here
      rcases possibilities S H (ha.atIndex _) adj with g|g|g|g|g
      · exact more 2 g ok2
      · exact more 3 g ok3
      · exact more 4 g ok4
      · cases e
        · exact more 6 g okL
        · exact (ban ⟨_,ha.atIndex _,g⟩).elim
      cases e
      · exact (ban ⟨_,ha.atIndex _,g⟩).elim
      · exact more 7 g okL
    have eq : n=22 := by omega
    subst n
    exact ⟨w,fun i => by rw [h.digits];simp [i.isLt],by simpa [scan] using pass⟩

end TwentyTwo.Thread
