import FullTurnEfficientHints

/-! Literal binary decisions avoid linear kernel reduction of list-backed
array indexing. The representation itself has no trusted interpretation:
concrete tables are checked pointwise before use. -/
namespace FullTurnCertificate
open SimpleGraph

inductive LiteralLookup (α : Type*) where
  | leaf (value : α)
  | split (pivot : ℕ) (left right : LiteralLookup α)

def LiteralLookup.get {α : Type*} : LiteralLookup α → ℕ → α
  | .leaf value,_ => value
  | .split pivot left right,index =>
      if index<pivot then left.get index else right.get index

def LiteralLookup.map {α β : Type*} (f : α → β) : LiteralLookup α → LiteralLookup β
  | .leaf value => .leaf (f value)
  | .split pivot left right => .split pivot (left.map f) (right.map f)

@[simp] theorem LiteralLookup.get_map {α β : Type*} (f : α → β)
    (table : LiteralLookup α) (index : ℕ) : (table.map f).get index=f (table.get index) := by
  induction table with
  | leaf value => rfl
  | split pivot left right ihl ihr =>
    simp only [LiteralLookup.map,LiteralLookup.get]
    split <;> assumption

def literalHintHop {n : ℕ} (table : LiteralLookup (LiteralLookup ℕ))
    (u v : Fin n) : Option (Fin n) :=
  let w := (table.get u.val).get v.val
  if h : w<n then some ⟨w,h⟩ else none

def literalPathOracle {n : ℕ} (hn : 0<n)
    (table : LiteralLookup (LiteralLookup (Option (List ℕ))))
    (u v : Fin n) : Option (List (Fin n)) :=
  ((table.get u.val).get v.val).map (List.map (boundedLabels n hn))

/-- Any pointwise equality to a valid oracle transports its full semantic
contract. This permits a literal cache without a new graph assumption. -/
theorem oracleValid_of_pointwise_eq {U : Type*} (H : SimpleGraph U)
    (cached original : U → U → Option (List U))
    (heq : ∀u v,cached u v=original u v) (ho : OracleValid H original) :
    OracleValid H cached := by
  intro u v
  simpa only [heq] using ho u v

#print axioms LiteralLookup.get_map
#print axioms oracleValid_of_pointwise_eq
end FullTurnCertificate
