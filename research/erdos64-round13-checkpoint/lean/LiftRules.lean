import G22Rules
/-!
# Words on oriented frames

The frame records a choice of one of the two nonmatching neighbors. A
closed word can return to the original frame or to its opposite. Its
Boolean component records the latter possibility. Reversing a matching
edge may itself reverse the frame, depending on the parameter t.
-/
namespace TwentyTwo.Framed
open TwentyTwo.Labels (Word Letter back straight)

abbrev Tagged := Word × Bool
def bar (i : Letter) : Letter := back true i
def change (e : Bool) (i : Letter) : Letter := if e then bar i else i
def twist (e : Bool) (w : Word) := w.map (change e)
def tag (t : Bool) (i : Letter) := t && decide (i = 0)
def rotate (w : Tagged) (j : ℕ) : Tagged :=
  (w.1.drop j ++ twist w.2 (w.1.take j), w.2)
def mirror (w : Tagged) : Tagged := (twist true w.1,w.2)
def join (u v : Tagged) : Tagged := (u.1 ++ v.1, u.2 ^^ v.2)

def inverseAux (t : Bool) : Word → Bool → Tagged
  | [], e => ([],e)
  | i::w, e =>
    let y := inverseAux t w e
    (y.1 ++ [change y.2 (bar i)], y.2 ^^ tag t i)
def inverse (t : Bool) (w : Tagged) : Tagged := inverseAux t w.1 w.2

def push (t : Bool) (i : Letter) : Tagged → Tagged
  | ([], e) => ([i],e)
  | (j::w,e) =>
    if bar i = j then (twist (tag t i) w, e ^^ tag t i) else (i::j::w,e)

def freeAux (t : Bool) : Word → Bool → Tagged
  | [], e => ([],e)
  | i::w, e => push t i (freeAux t w e)

def free (t : Bool) (w : Tagged) : Tagged := freeAux t w.1 w.2
def norm (t : Bool) (w : Tagged) : Tagged :=
  let z := free t w
  free t (rotate z (z.1.length/2))

def cyclic (w : Tagged) : Bool := straight true (w.1 ++ twist w.2 (w.1.take 1))
def bad (w : Tagged) : Bool :=
  if w.1.length=0 then w.2 else
  if w.1.length=32 then cyclic w else
  decide (w.1.length<22) && straight true w.1

end TwentyTwo.Framed
