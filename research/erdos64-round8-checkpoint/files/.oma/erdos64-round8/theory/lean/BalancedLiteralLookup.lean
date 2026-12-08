import FullTurnHintInputs
namespace FullTurnCertificate
open SimpleGraph
inductive LiteralLookup (α : Type*) where
  | leaf (value : α)
  | split (pivot : ℕ) (left right : LiteralLookup α)
def LiteralLookup.get {α : Type*} : LiteralLookup α → ℕ → α
  | .leaf value,_ => value
  | .split pivot left right,index =>
      if index<pivot then left.get index else right.get index
end FullTurnCertificate
