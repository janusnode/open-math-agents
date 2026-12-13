import Collide
/-!
# Long relation certificates
Each instruction rotates the current relation and multiplies by a rotation
of the initial relation or of the suspected subloop, in either direction.
All computations of the witnesses are checked using kernel reduction.
-/
namespace Twenty.Labels.Garland
open SimpleGraph

def move (d : Bool) (w v u : Word) (z : ℕ) : Word :=
  let a := if z/2%2=0 then w else v
  let b := if z%2=0 then a else inverse d a
  norm d (u.rotate (z/256) ++ b.rotate (z/4%64))

def run (d : Bool) (w v : Word) : ℕ → Word → ℕ → Word
  | 0, u, _ => u
  | f+1,u,z => if z=0 then u else
      run d w v f (move d w v u (z%65536-1)) (z/65536)

variable {V : Type} {G : SimpleGraph V} {d : Bool} {f : Letter → V → V}
variable {w v u : Word}

theorem runClosed (hi : Inverts d f) (hw : Closed f w) (hv : Closed f v)
    (k : ℕ) (hu : Closed f u) (z : ℕ) : Closed f (run d w v k u z) := by
  induction k generalizing u z with
  | zero => exact hu
  | succ k ih =>
    rw [run]
    split
    · exact hu
    apply ih
    unfold move
    apply Closed.norm hi
    apply Closed.append (hu.rotate hi _)
    apply Closed.rotate hi
    split
    · split <;> assumption
    · apply Closed.inverse hi
      split <;> assumption

structure Book where
  size : ℕ
  recipe : ℕ
  stride : ℕ
  rows : List ℕ

def Book.edge (B : Book) (d : Bool) (w : Word) : Word :=
  run d w w 12 w B.recipe

def Book.read (B : Book) (i j : ℕ) : ℕ :=
  ((B.rows[j]?.getD 0) >>> (i*B.stride)) % (1 <<< B.stride)

def Table (d : Bool) (w : Word) (B : Book) : Prop :=
  let a := B.edge d w
  a.length = B.size ∧ Reduced d a B.size ∧
    ∀ j : Fin (B.size/4-9), ∀ i : Fin B.size, j.val ≠ 6 →
      Distinct d a i.val (20+2*j.val) →
      let v := (a.rotate i.val).take (20+2*j.val)
      bad d (run d w v 16 v (B.read i.val j.val)) = true

instance (d : Bool) (w : Word) (B : Book) : Decidable (Table d w B) := by
  unfold Table Distinct
  infer_instance

theorem close (U : Uniform G d f) (x : V) (hg : Girth G)
    (odd : ∀ m : ℕ, 1 ≤ m → ¬cycleGraph (2*m+1) ⊑ G)
    (h32 : ¬cycleGraph 32 ⊑ G)
    (hw : Closed f w) {B : Book} (h : Table d w B) (hn : 0<B.size) :
    cycleGraph B.size ⊑ G := by
  let a := B.edge d w
  have ha : Closed f a := runClosed U.inv hw hw _ hw _
  have : NeZero B.size := ⟨by omega⟩
  obtain ⟨s,r,tests⟩ := h
  apply U.certify x hg odd h32 ha s r
  intro i k hk hk' he hne hh hloop
  let j : Fin (B.size/4-9) := ⟨(k-20)/2,by omega⟩
  have eq : k=20+2*j.val := by dsimp [j];omega
  rw [eq] at hh hloop
  exact no_bad U.inj U.adj U.inv hg h32 x (runClosed U.inv hw hloop 16 hloop _)
    (tests j i (by omega) hh)

end Twenty.Labels.Garland
#print axioms Twenty.Labels.Garland.close
