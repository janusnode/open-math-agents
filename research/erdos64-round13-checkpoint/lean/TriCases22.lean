import TriTest22
open Fin.NatCast
namespace TwentyTwo.Triple
open TwentyTwo.Word (Fits)
variable {k : Bool} {w v : W} {s t : List Bool}

def raw (s : List Bool) : W := fun i => s[i.val]?.getD false
def bitsOf (n : ℕ) : W := fun i => ((n >>> i.val)%2==1)
def catalogue : Bool → List ℕ
  | false => [3720984, 3589848, 3352164]
  | true => [3731080, 3488424, 3494824, 3488360, 3370276, 3590948, 3369380, 3578276]

def Excluded := ∀ k n, n ∈ catalogue k → ¬ Occurs k (bitsOf n)

def select (k : Bool) (s : List Bool) (z : ℕ) : Bool :=
  if z%2=0 then clash s (showBits (rev k (raw s))) (z/4/22) (z/4%22) (z/2%2==1)
  else
    let n := z/176
    let b := turn k (raw s) (z/4%44)
    let c := if z/2%2=1 then neg b else b
    decide (n ∈ catalogue k ∧ ∀ i : I, c i = bitsOf n i)

def terminal : Test := fun s z =>
  decide (s.length=22) && select false s (z%4294967296) && select true s (z/4294967296)

lemma Occurs.turn (o : Occurs k w) (z : ℕ) : Occurs k (turn k w z) := by
  unfold Triple.turn
  split
  · exact o.rotated _
  · exact o.reversed.rotated _

lemma Occurs.deny (o : Occurs k w) (all : Excluded)
    (hs : Fits s w) (hl : s.length=22) {z : ℕ} (e : select k s z) : False := by
  have h : raw s = w := by
    funext i
    simpa [raw] using hs i.val (by rw [hl];exact i.isLt)
  unfold select at e
  rw [h] at e
  split at e
  · exact o.across.no_clash hs (fitsFull _) _ _ _ e
  dsimp only at e
  obtain ⟨mem,eq⟩ := of_decide_eq_true e
  apply all k _ mem
  rw [← funext eq]
  split
  · exact (o.turn _).opposite
  · exact o.turn _

lemma Occurs.stop (o : Occurs k w) (all : Excluded)
    (s : List Bool) (z : ℕ) (hs : Fits s w) (e : terminal s z) : False := by
  simp only [terminal,Bool.and_eq_true,decide_eq_true_eq] at e
  cases k
  · exact o.deny all hs e.1.1 e.1.2
  · exact o.deny all hs e.1.1 e.2

abbrev No001 := Checked terminal [false,false,true]
lemma Occurs.no001 (o : Occurs k w) (all : Excluded) (tr : No001)
    (e0 : w 0=false) (e1 : w 1=false) (e2 : w 2=true) : False := by
  have h : Fits [false,false,true] w := by
    intro i hi
    simp only [List.length_cons,List.length_nil] at hi
    interval_cases i
    · exact e0.symm
    · exact e1.symm
    · exact e2.symm
  exact o.self.no_checked (o.stop all) h tr

lemma Occurs.uniform (o : Occurs k w) (all : Excluded) (tr : No001) (i : I)
    (e : w i=w (i+1)) : w (i+1)=w (i+2) := by
  by_contra hn
  cases a : w i
  · have p : w (i+1) = false := e.symm.trans a
    have q : w (i+2) = true := by cases b : w (i+2) <;> simp_all
    exact (o.rotated i).no001 all tr (by simpa [rot]) p q
  · have p : w (i+1) = true := e.symm.trans a
    have q : w (i+2) = false := by cases b : w (i+2) <;> simp_all
    exact (o.rotated i).opposite.no001 all tr (by simp [neg,rot,a])
      (by simp [neg,rot,p]) (by simp [neg,rot,q])

theorem Occurs.period (o : Occurs k w) (all : Excluded) (tr : No001) : w 0=w 2 := by
  by_cases e : w 0=w 1
  · exact e.trans (o.uniform all tr 0 e)
  by_cases f : w 1=w 2
  · have a (n : ℕ) : w (1+↑n)=w (1+↑n+1) := by
      induction n with
      | zero => exact f
      | succ n ih =>
        simpa only [Nat.cast_succ,← add_assoc, show (2 : Fin 22)=1+1 by decide]
          using o.uniform all tr (1+↑n) ih
    exact (e (a 21)).elim
  cases p : w 0 <;> cases q : w 1 <;> cases r : w 2 <;> simp_all

end TwentyTwo.Triple
