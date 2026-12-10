import Mathlib

/-! Numeric leaf streams. Consumers still check the exact empty parser tail. -/
namespace OddContact

def leafDigitChar (digit : ℕ) : Char :=
  Char.ofNat (if digit<10 then 48+digit else
    if digit<36 then 55+digit else
    if digit<62 then 61+digit else
    if digit=62 then 45 else 95)

def leafChars : ℕ → ℕ → List Char
  | 0,_ => []
  | count+1,code => leafDigitChar (code%64) :: leafChars count (code/64)

end OddContact
