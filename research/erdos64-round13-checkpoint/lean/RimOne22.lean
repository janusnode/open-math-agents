import Rim22
/-!
# Alternative 128-cycle when ears share one edge

Use the six ears starting at 0, 2, 6, 10, 14, 18. The first two touch
at one radial edge, while the other gaps have length two.
-/
namespace TwentyTwo.Rim
open Fin.NatCast
def planOne (t : Fin 128) : Addr :=
  let n := t.val
  if n<19 then (0,↑(20-n:ℕ))
  else if n<38 then (2,↑(38-n:ℕ))
  else if n<40 then (21,↑(n-34:ℕ))
  else if n<60 then (6,↑(60-n:ℕ))
  else if n<62 then (21,↑(n-52:ℕ))
  else if n<82 then (10,↑(82-n:ℕ))
  else if n<84 then (21,↑(n-70:ℕ))
  else if n<104 then (14,↑(104-n:ℕ))
  else if n<106 then (21,↑(n-88:ℕ))
  else if n<126 then (18,↑(126-n:ℕ))
  else (21,↑(n-106:ℕ))

theorem scheduleOne : Schedule planOne 1 := by
  constructor
  · decide +kernel
  · unfold next
    decide +kernel
  · unfold separate off away Far
    decide +kernel
end TwentyTwo.Rim
#print axioms TwentyTwo.Rim.scheduleOne
