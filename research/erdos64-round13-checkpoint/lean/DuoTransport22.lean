import DuoCases22
open Fin.NatCast
namespace TwentyTwo.Double
open TwentyTwo.Word (Fits)
variable {k : Bool} {w v : W} {s : List Bool}

lemma Relevant.rotateBack {u : I} (h : Relevant k (rot w u)) : Relevant k w := by
  obtain ⟨a,n,hn,j,r,b,e⟩ := h
  refine ⟨a,n,hn,j-u,r,b,?_⟩
  funext i
  have f := congrFun e (i-u)
  cases b <;> simpa [alter,rot,neg,show u+(i-u)=i by abel,
    show j-u+i=j+(i-u) by abel] using f

lemma Relevant.oppositeBack (h : Relevant k (neg w)) : Relevant k w := by
  obtain ⟨a,n,hn,j,r,b,e⟩ := h
  refine ⟨a,n,hn,j,r,!b,?_⟩
  funext i
  have f := congrArg Bool.not (congrFun e i)
  cases b <;> simpa [alter,neg] using f

lemma Relevant.reverseBack (h : Relevant k (rev k w)) : Relevant k w := by
  obtain ⟨rfl,n,hn,j,r,b,e⟩ := h
  refine ⟨rfl,n,hn,-j,!r,b,?_⟩
  funext i
  have f := congrFun e (-i-3)
  have l : -(-i-3)-3=i := by abel
  have m : -(-j+i)-3=j+(-i-3) := by abel
  have u : -(j+(-i-3))-3= -j+i := by abel
  cases r <;> cases b <;>
    simpa only [alter,rot,rev,neg,Bool.not_true,Bool.not_false,if_true,if_false,
      Bool.false_eq_true,Bool.xor_false,l,m,u] using f

lemma Relevant.turnBack {z : ℕ} (h : Relevant k (turn k w z)) : Relevant k w := by
  unfold turn at h
  split at h
  · exact h.rotateBack
  · exact h.rotateBack.reverseBack

lemma Occurs.turn (o : Occurs k w) (z : ℕ) : Occurs k (turn k w z) := by
  unfold Double.turn
  split
  · exact o.rotated _
  · exact o.reversed.rotated _

lemma Occurs.stop (o : Occurs k w) (all : Restricted) (hn : ¬Relevant k w)
    (s : List Bool) (z : ℕ) (hs : Fits s w) (e : terminal k s z) : False := by
  unfold terminal at e
  split at e
  · exact o.denyReverse hs e
  dsimp only at e
  obtain ⟨hl,mem,eq⟩ := of_decide_eq_true e
  rw [raw_full hs hl] at eq
  have hh := all k _ mem
  rw [← funext eq] at hh
  apply hn
  split at hh
  · exact (hh (o.turn _).opposite).oppositeBack.turnBack
  · exact (hh (o.turn _)).turnBack

lemma Occurs.no001 (o : Occurs k w) (all : Restricted) (tr : No001) (hn : ¬Relevant k w)
    (e0 : w 0=false) (e1 : w 1=false) (e2 : w 2=true) : False := by
  have h : Fits [false,false,true] w := by
    intro i hi
    simp only [List.length_cons,List.length_nil] at hi
    interval_cases i
    · exact e0.symm
    · exact e1.symm
    · exact e2.symm
  exact o.self.no_checked (o.stop all hn) h (tr k)

lemma Occurs.uniform (o : Occurs k w) (all : Restricted) (tr : No001) (hr : ¬Relevant k w) (i : I)
    (e : w i=w (i+1)) : w (i+1)=w (i+2) := by
  by_contra hn
  cases a : w i
  · have p : w (i+1) = false := e.symm.trans a
    have q : w (i+2) = true := by cases b : w (i+2) <;> simp_all
    exact (o.rotated i).no001 all tr (fun h => hr h.rotateBack) (by simpa [rot]) p q
  · have p : w (i+1) = true := e.symm.trans a
    have q : w (i+2) = false := by cases b : w (i+2) <;> simp_all
    exact (o.rotated i).opposite.no001 all tr (fun h => hr h.oppositeBack.rotateBack)
      (by simp [neg,rot,a]) (by simp [neg,rot,p]) (by simp [neg,rot,q])

theorem Occurs.periodAtZero (o : Occurs k w) (all : Restricted) (tr : No001)
    (hr : ¬Relevant k w) : w 0=w 2 := by
  by_cases e : w 0=w 1
  · exact e.trans (o.uniform all tr hr 0 e)
  by_cases f : w 1=w 2
  · have a (n : ℕ) : w (1+↑n)=w (1+↑n+1) := by
      induction n with
      | zero => exact f
      | succ n ih =>
        simpa only [Nat.cast_succ,← add_assoc, show (2 : Fin 22)=1+1 by decide]
          using o.uniform all tr hr (1+↑n) ih
    exact (e (a 21)).elim
  cases p : w 0 <;> cases q : w 1 <;> cases r : w 2 <;> simp_all

end TwentyTwo.Double
