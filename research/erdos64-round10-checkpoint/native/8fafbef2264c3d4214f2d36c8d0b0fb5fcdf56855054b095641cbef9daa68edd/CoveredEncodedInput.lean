import Mathlib

/-! Plain, kernel-reduced numeric encoding of a list of ASCII certificate
tokens. Decoding establishes no mathematical fact; the complete positive
enumeration checker must still accept the resulting list with an empty tail. -/
namespace CoveredContact

def unpackChars : ℕ → ℕ → List Char
  | 0,_ => []
  | n+1,code => Char.ofNat (code%128) :: unpackChars n (code/128)

def encodedInput (blocks : List (ℕ × ℕ)) : List Char :=
  blocks.flatMap (fun p => unpackChars p.1 p.2)

end CoveredContact
