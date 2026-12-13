import Mathlib.Data.List.Rotate

/-!
# A finite test for twenty-two-letter relators

There are three directed labels, with either three self-inverse labels
or one self-inverse label and a mutually inverse pair. The functions here
only manipulate finite lists. Their graph interpretation is proved separately.
-/

namespace TwentyTwo.Labels
abbrev Letter := Fin 3
abbrev Word := List Letter

def back (d : Bool) (i : Letter) : Letter :=
  if d then (if i=0 then 0 else if i=1 then 2 else 1) else i

def next (d : Bool) (i : Letter) (b : Bool) : Letter :=
  let j := back d i
  if b then (if j = 2 then 1 else 2) else (if j = 0 then 1 else 0)

/-- After the first letter, each nonbacktracking step needs only one bit. -/
def spell (d : Bool) : Letter → ℕ → ℕ → Word
  | i,0,_ => [i]
  | i,n+1,k => i :: spell d (next d i (decide (k%2=1))) n (k/2)

def inverse (d : Bool) (w : Word) := w.reverse.map (back d)

def free (d : Bool) : Word → Word
  | [] => []
  | i::w => match free d w with
    | [] => [i]
    | j::t => if back d i = j then t else i::j::t

def norm (d : Bool) (w : Word) : Word :=
  let u := free d w
  free d (u.rotate (u.length/2))

/-- A positive opcode chooses a rotation of either orientation of the
current relator, followed by a rotation of either orientation of the seed. -/
def variant (d : Bool) (w : Word) (z : ℕ) : Word :=
  (if z < 22 then w else inverse d w).rotate (z%22)

def step (d : Bool) (seed current : Word) (z : ℕ) : Word :=
  if z = 0 then current else
    let q := z-1
    let v := if q%2 = 0 then current else inverse d current
    norm d (v.rotate (q/88) ++ variant d seed (q/2%44))

def straight (d : Bool) : Word → Bool
  | [] | [_] => true
  | i::j::t => decide (back d i ≠ j) && straight d (j::t)

def cyclic (d : Bool) (w : Word) := straight d (w ++ w.take 1)

def bad (d : Bool) (w : Word) : Bool :=
  if w.length = 32 then cyclic d w
  else decide (0 < w.length ∧ w.length < 22) && straight d w


def result (d : Bool) (w : Word) (z : ℕ) : Word :=
  let a := step d w w (z%8192)
  let b := step d w a ((z >>> 13)%8192)
  let c := step d w b ((z >>> 26)%8192)
  step d w c ((z >>> 39)%8192)

def perm (d : Bool) (r : Fin 6) (i : Letter) : Letter :=
  if d then (if r = 0 then i else back true i) else
    match r.val with
    | 0 => i
    | 1 => back true i
    | 2 => if i=0 then 1 else if i=1 then 0 else 2
    | 3 => if i=0 then 1 else if i=1 then 2 else 0
    | 4 => if i=0 then 2 else if i=1 then 0 else 1
    | _ => if i=0 then 2 else if i=1 then 1 else 0


end TwentyTwo.Labels
