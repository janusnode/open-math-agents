import G22Filter

/-!
# A forced additional relator at any contact

Move along the first exterior path to the common vertex. Then return
along the second exterior path to the central cycle and retrace the
central gap. Uniformity makes this a relator at every vertex, so a
short product test can rule out the contact.
-/
open SimpleGraph
open Fin.NatCast
namespace TwentyTwo.Labels
open TwentyTwo.Star

variable {V : Type} {G : SimpleGraph V} {A B C : Ring V} {d : Bool}
  {f : Letter → V → V} {l m n : Line} {i j : Index} {x y g p q t : ℕ} {u : Bool}

def sectionWord (l : Line) (i : Index) : ℕ → Word
  | 0 => []
  | k+1 => l i :: sectionWord l (i+1) k

lemma Face.walk (H : Face G d f A l) (i : Index) (k : ℕ) :
    follow f (sectionWord l i k) (A i) = A (i+↑k) := by
  induction k generalizing i with
  | zero => simp [sectionWord,follow]
  | succ k ih =>
    rw [sectionWord,follow,H.step,ih,Nat.cast_succ]
    congr 1
    abel

def contactWord (d : Bool) (l m n : Line) (i : Index) (x g p q t : ℕ) (u : Bool) : Word :=
  let j := if u then q else q+t
  sectionWord m x p ++ sectionWord n (-↑j) j ++ inverse d (sectionWord l (i+↑x) g)

lemma Face.contactWord (M : Face G d f B m) (N : Face G d f C n) (H : Face G d f A l)
    (P : Petal G A i x B) (Q : Petal G A j y C) (gap : j=i+↑(x+g))
    (e : Contact B C x y p q t u) : Closed f (contactWord d l m n i x g p q t u) := by
  let r := if u then q else q+t
  have touch : B (↑x+↑p) = C (-↑r) := by
    cases u <;> simpa [r] using e.1 0 (Nat.zero_le _)
  have done : C 0 = A (i+↑x+↑g) := by simpa [gap,add_assoc] using Q.common 0 (Nat.zero_le _)
  apply H.U.transport (A (i+↑x))
  change follow f (sectionWord m x p ++ sectionWord n (-↑r) r ++
    inverse d (sectionWord l (i+↑x) g)) _ = _
  rw [follow_append,follow_append,← P.common x le_rfl,M.walk,touch,N.walk,neg_add_cancel,
    done,← H.walk,follow_inverse H.U.inv,P.common x le_rfl]

/-- A step can multiply the current relator either by a copy of itself
or by the seed. Both factors may independently be reversed and rotated. -/
def turnWord (d : Bool) (v : Word) (z k : ℕ) : Word :=
  (if z%2=1 then inverse d v else v).rotate k

def sweep (d : Bool) (w v : Word) (opcode : ℕ) : Word :=
  if opcode=0 then v else
    let z := opcode-1
    let v' := if z/4%2=1 then v else w
    norm d (turnWord d v z (z/512) ++ turnWord d v' (z/2) (z/8%64))

def sweepMore (d : Bool) (w v : Word) (code : ℕ) : Word :=
  let a := sweep d w v (code%65536)
  let b := sweep d w a ((code >>> 16)%65536)
  let c := sweep d w b ((code >>> 32)%65536)
  sweep d w c ((code >>> 48)%65536)

variable {w v : Word}

lemma Closed.turn (hi : Inverts d f) (h : Closed f v) (z k : ℕ) :
    Closed f (turnWord d v z k) := by
  unfold turnWord
  split
  · exact (h.inverse hi).rotate hi k
  · exact h.rotate hi k

lemma Closed.sweep (hi : Inverts d f) (a : Closed f w) (b : Closed f v) (op : ℕ) :
    Closed f (sweep d w v op) := by
  unfold Labels.sweep
  split
  · exact b
  · dsimp only
    apply Closed.norm hi
    apply Closed.append (b.turn hi _ _)
    apply Closed.turn hi
    split
    · exact b
    · exact a

lemma Closed.products (hi : Inverts d f) (a : Closed f w) (b : Closed f v) (z : ℕ) :
    Closed f (sweepMore d w v z) :=
  a.sweep hi (a.sweep hi (a.sweep hi (a.sweep hi b _) _) _) _

end TwentyTwo.Labels
