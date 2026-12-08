import SupportBitsCompatible
namespace FullTurnCertificate

def matrixPackBits : List Bool → ℕ
  | [] => 0
  | b::rest => (if b then 1 else 0)+2*matrixPackBits rest

def matrixPackRows : List ℕ → ℕ
  | [] => 0
  | row::rest => row+8192*matrixPackRows rest

def matrixUnknownRow {n : ℕ} (sbits : ℕ) (A : Fin 12 → Fin n) : ℕ :=
  matrixPackBits (List.ofFn (fun j : Fin 12 => !sbits.testBit (A j).val))+4096

def matrixKnownRow {n : ℕ} (tbits : ℕ) (A : Fin 12 → Fin n) (u : Fin n) : ℕ :=
  matrixPackBits (List.ofFn (fun j : Fin 12 => u.val==(A j).val))+
    (if tbits.testBit u.val then 0 else 4096)

def makeCompatibleMatrix {n : ℕ} (S : Finset (Fin n))
    (m : Fin 12 → Option (Fin n)) (A : Fin 12 → Fin n) : ℕ :=
  let sbits := supportBits S
  let tbits := supportBits (cycleSupport A)
  let run := fun unknown => matrixPackRows (List.ofFn (fun i : Fin 12 =>
    match m i with
    | none => unknown
    | some u => matrixKnownRow tbits A u))
  match matrixUnknownRow sbits A with
  | 0 => run 0
  | unknown+1 => run (unknown+1)

def matrixCompatibleBool (matrix : ℕ) (p : OverlapPattern) : Bool :=
  (List.finRange 12).all (fun i =>
    let j := match patternAssignment (fun x : Fin 12 => x) p i with
      | none => 12
      | some j => j.val
    matrix.testBit (13*i.val+j))

def foldMatrixPrototype {n : ℕ} {α : Type*}
    (leaf : PartialState (Fin n) → α → Option α)
    (prune : PartialState (Fin n) → Bool) (S : Finset (Fin n))
    (m : Fin 12 → Option (Fin n)) : List (Fin 12 → Fin n) → α → Option α
  | [],input => if prune (S,m) then leaf (S,m) input else some input
  | A::rest,input =>
      let run := fun matrix => (candidatePatterns A m).foldlM (fun tail p =>
        if matrixCompatibleBool matrix p then
          let a := patternAssignment A p
          let nextS := S∪cycleSupport A
          let nextM := mergeAssignment m a
          if prune (nextS,nextM) then
            foldMatrixPrototype leaf prune nextS nextM rest tail else some tail
        else some tail) input
      match makeCompatibleMatrix S m A with
      | 0 => run 0
      | matrix+1 => run (matrix+1)
end FullTurnCertificate
