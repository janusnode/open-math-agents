import LiftCollision

/-!
# Dyadic boundaries in the presence of a frame reversal
The short-loop test now checks each of the two possible frame changes.
After a first reduction the shortened relation can also serve as a multiplier.
-/
namespace TwentyTwo.Framed.Check
open SimpleGraph
open TwentyTwo.Labels (Word Letter)
variable {V F : Type} {G : SimpleGraph V} {t : Bool} {f : Letter → F → F}
  {R : F → F} {π : F → V} {w v u : Tagged}

def move (t : Bool) (w v u : Tagged) (z : ℕ) : Tagged :=
  let a := if z%2=0 then w else v
  let b := if z/2%2=0 then a else inverse t a
  let c := if z/4%2=0 then b else mirror b
  norm t (join (rotate u (z/512)) (rotate c (z/8%64)))

def run (t : Bool) (w v : Tagged) : ℕ → Tagged → ℕ → Tagged
  | 0,u,_ => u
  | k+1,u,z => if z=0 then u else
      run t w v k (move t w v u (z%65536-1)) (z/65536)

def extra (t : Bool) (w v : Tagged) (data : ℕ) : Tagged :=
  let k := data%16
  let z := data/16
  let u := run t w v k v z
  run t w u 16 u (z >>> (16*k))

theorem runClosed (U : Uniform G t f R π) (hw : Closed f R w) (hv : Closed f R v)
    (k : ℕ) (hu : Closed f R u) (z : ℕ) : Closed f R (run t w v k u z) := by
  induction k generalizing u z with
  | zero => exact hu
  | succ k ih =>
    rw [run]
    split
    · exact hu
    apply ih
    unfold move
    apply Closed.norm _ U
    apply Closed.join (hu.rotate U _) U
    apply Closed.rotate _ U
    split
    · split
      · split <;> assumption
      · apply Closed.inverse _ U
        split <;> assumption
    · apply Closed.mirror _ U
      split
      · split <;> assumption
      · apply Closed.inverse _ U
        split <;> assumption

theorem extraClosed (U : Uniform G t f R π) (h : Closed f R w)
    (hv : Closed f R v) (z : ℕ) : Closed f R (extra t w v z) :=
  runClosed U h (runClosed U h hv _ hv _) _ (runClosed U h hv _ hv _) _

structure Entry where
  stride : ℕ
  even : ℕ
  odd : ℕ

def Entry.read (A : Entry) (i : ℕ) (e : Bool) :=
  ((if e then A.odd else A.even) >>> (i*A.stride)) % (1 <<< A.stride)

def Row (t : Bool) (w u : Tagged) (n j : ℕ) (A : Entry) : Prop :=
  ∀ i : Fin n, ∀ e : Bool,
    let v : Tagged := ((rotate u i.val).1.take (22+2*j), e)
    cyclic v = true →
    let q := extra t w v (A.read i.val e)
    bad q = true ∨ q.1 = List.replicate 22 1 ∨ q.1 = List.replicate 22 2

instance (t : Bool) (w u : Tagged) (n j : ℕ) (A : Entry) :
    Decidable (Row t w u n j A) := by unfold Row; infer_instance

def Done (t : Bool) (w : Tagged) : Prop :=
  ∃ (n recipe : ℕ), (n=64 ∨ n=128) ∧
  let a := run t w w 12 w recipe
  a.1.length = n ∧ cyclic a = true ∧
  ∀ j : Fin (n/4-10), j.val ≠ 5 → ∃ A, Row t w a n j.val A

theorem resolve (U : Uniform G t f R π) (x : F) (hg : Girth G)
    (odd : ∀ m : ℕ, 1 ≤ m → ¬cycleGraph (2*m+1) ⊑ G)
    (no : ∀ k : ℕ, 2 ≤ k → ¬cycleGraph (2^k) ⊑ G)
    (deny : ∀ e, ¬ Closed f R (List.replicate 22 1,e))
    (h : Done t w) (hw : Closed f R w) : False := by
  obtain ⟨n,r,nn,s,red,tests⟩ := h
  have h32 : ¬cycleGraph 32 ⊑ G := no 5 (by decide)
  have : NeZero n := ⟨by omega⟩
  have absence : ¬cycleGraph n ⊑ G := by
    rcases nn with rfl|rfl
    · exact no 6 (by decide)
    · exact no 7 (by decide)
  apply absence
  apply U.certify x hg odd h32 (runClosed U hw hw 12 hw r) s red
  intro i k e hk hk' he hn
  let j : Fin (n/4-10) := ⟨(k-22)/2,by omega⟩
  rw [show k=22+2*j.val by dsimp [j];omega]
  intro v cyc hv
  obtain ⟨A,ha⟩ := tests j (by dsimp [j];omega)
  have hz := extraClosed U hw hv (A.read i.val e)
  rcases ha i e cyc with badq|eqv|eqv
  · exact U.no_bad x hg h32 hz badq
  · apply deny (extra t w v (A.read i.val e)).2
    rw [← eqv]
    exact hz
  · have hmir := hz.mirror U
    unfold mirror at hmir
    rw [eqv] at hmir
    exact deny _ hmir

def All (t : Bool) (ws : List Tagged) := ∀ w ∈ ws, Done t w

theorem cons {ws : List Tagged} (a : Done t w) (b : All t ws) : All t (w::ws) := by
  intro v h
  rcases List.mem_cons.mp h with h|h
  · exact h.symm ▸ a
  · exact b v h

theorem nil (t : Bool) : All t [] := fun _ h => (List.not_mem_nil h).elim

end TwentyTwo.Framed.Check
#print axioms TwentyTwo.Framed.Check.resolve
