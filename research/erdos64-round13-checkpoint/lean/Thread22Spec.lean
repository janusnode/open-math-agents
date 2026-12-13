import ZigRange
import Gap22Gaps
open SimpleGraph Function
open Fin.NatCast
namespace TwentyTwo.Thread
open Ports.Run

abbrev Pos := Fin 22
abbrev Word := ℕ

def Glyph {V : Type} (M : V → V) (a : Ring V) (w : Word) : Prop :=
  ∀ i : Pos, Mark M a i ↔ w.testBit i.val

def Live {V : Type} (G : SimpleGraph V) (M : V → V) (w : Word) : Prop :=
  ∃ a : Ring V, Good G a ∧ Glyph M a w

/-- Read from the first edge in the direction of the incoming seam.
The succeeding face reads the second seam backwards. -/
def follows (a b : Word) : Bool :=
  (a.testBit 2 == b.testBit 0) &&
  (a.testBit 2 || ((a.testBit 1 != b.testBit 1) && (a.testBit 3 != b.testBit 21)))

structure Corner where
  x : ℕ
  y : ℕ
  t : ℕ
  u : Bool
deriving DecidableEq, Repr

namespace Corner
variable (C : Corner)

/-- On the first face, the outgoing matching or nonmatching edge starts
at position zero. On the last face, the incoming edge starts at zero.
The two positions x and y record the closing contact in increasing order
on each face. The orientations agree if u is true. -/
def okay :=
  1 ≤ C.t ∧ C.t ≤ 11 ∧ C.t ≠ 6 ∧ 2 ≤ C.x ∧ C.x+C.t < 22 ∧
    2 ≤ C.y ∧ C.y+C.t < 22

instance : Decidable C.okay := by unfold okay;infer_instance

def send (d : Bool) := if C.u then d else !d
def front (d : Bool) := if d then 22-C.x-C.t else C.x-1
def back (e : Bool) := if e then C.y-1 else 22-C.y-C.t
def ends (d e : Bool) := C.front d + C.back e + if C.send d = e then C.t else 0

def short (m : ℕ) (d e : Bool) :=
  C.ends d e + (Zig.toll d false + m + Zig.toll (Zig.evenDir true m) e)

/-- The antipodal return is removable when there are two choices of
a new template with the same incoming edge. -/
def antipode (m : ℕ) : Bool :=
  m == 8 && C.x == 11 && C.y == 11 && C.t == 1 && C.u

end Corner

def Bad (n : ℕ) := n<22 ∨ n%2=1 ∨ ∃ k : ℕ, 2 ≤ k ∧ n=2^k

def Clear (m : ℕ) (C : Corner) :=
  ∀ d e z, Zig.Walk m true d e z → ¬ Bad (C.ends d e+z)

end TwentyTwo.Thread
