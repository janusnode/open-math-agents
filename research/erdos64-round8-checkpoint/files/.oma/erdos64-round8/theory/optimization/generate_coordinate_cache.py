from pathlib import Path
import hashlib,json
HERE=Path(__file__).resolve().parent
words=[(1<<48)-1]
for t in range(12):
 for s in range(12):
  for flip in [False,True]:
   for k,L in enumerate([1,2,6]):
    digits=[]
    for i in range(12):
     d=(i-t)%12;digits.append(((s-d if flip else s+d)%12) if d<=L else 15)
    words.append(sum(v<<(4*i) for i,v in enumerate(digits)))
assert len(words)==865
word=sum(v<<(48*i) for i,v in enumerate(words));literal=hex(word)
source='''import FastCompatible
namespace FullTurnCertificate

def coordinateCacheWord : ℕ := '''+literal+'''

def coordinatePatternIndex : OverlapPattern → ℕ
  | none => 0
  | some (t,s,flip,k) => 1+(((t.val*12+s.val)*2+(if flip then 1 else 0))*3+k.val)

def cachedPatternCoordinate (p : OverlapPattern) (i : Fin 12) : Option (Fin 12) :=
  let word := (coordinateCacheWord >>> (48*coordinatePatternIndex p))%281474976710656
  let j := (word >>> (4*i.val))%16
  if h : j<12 then some ⟨j,h⟩ else none

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem cachedPatternCoordinate_correct : ∀ (p : OverlapPattern) (i : Fin 12),
    cachedPatternCoordinate p i=patternAssignment (fun j : Fin 12 => j) p i := by
  decide +kernel

def cachedPatternAssignment {U : Type*} [DecidableEq U]
    (A : Fin 12 → U) (p : OverlapPattern) (i : Fin 12) : Option U :=
  (cachedPatternCoordinate p i).map A

theorem patternAssignment_coordinate_map {U : Type*} [DecidableEq U]
    (A : Fin 12 → U) (p : OverlapPattern) (i : Fin 12) :
    (patternAssignment (fun j : Fin 12 => j) p i).map A=patternAssignment A p i := by
  cases p with
  | none => rfl
  | some p =>
    rcases p with ⟨t,s,flip,k⟩
    by_cases hi : (i-t).val≤overlapLength k
    · simp [patternAssignment,hi]
    · simp [patternAssignment,hi]

theorem cachedPatternAssignment_eq {U : Type*} [DecidableEq U]
    (A : Fin 12 → U) (p : OverlapPattern) : cachedPatternAssignment A p=patternAssignment A p := by
  funext i
  unfold cachedPatternAssignment
  rw [cachedPatternCoordinate_correct p i]
  exact patternAssignment_coordinate_map A p i

def foldFastCoordinates {n : ℕ} {α : Type*}
    (leaf : PartialState (Fin n) → α → Option α)
    (prune : PartialState (Fin n) → Bool) (S : Finset (Fin n))
    (m : Fin 12 → Option (Fin n)) : List (Fin 12 → Fin n) → α → Option α
  | [],input => if prune (S,m) then leaf (S,m) input else some input
  | A::rest,input => (candidatePatterns A m).foldlM (fun tail p =>
      let a := cachedPatternAssignment A p
      if fastCompatibleBool S m (cycleSupport A) a then
        let nextS := S∪cycleSupport A
        let nextM := mergeAssignment m a
        if prune (nextS,nextM) then
          foldFastCoordinates leaf prune nextS nextM rest tail else some tail
      else some tail) input

theorem foldFastCoordinates_eq_fast {n : ℕ} {α : Type*}
    (leaf : PartialState (Fin n) → α → Option α)
    (prune : PartialState (Fin n) → Bool) (S : Finset (Fin n))
    (m : Fin 12 → Option (Fin n)) (faces : List (Fin 12 → Fin n)) (input : α) :
    foldFastCoordinates leaf prune S m faces input=foldFastCompatible leaf prune S m faces input := by
  induction faces generalizing S m input with
  | nil => rfl
  | cons A rest ih =>
    simp only [foldFastCoordinates,foldFastCompatible,cachedPatternAssignment_eq]
    congr 1
    funext tail p
    cases hc : fastCompatibleBool S m (cycleSupport A) (patternAssignment A p)
    · rfl
    · simp only [↓reduceIte]
      cases hp : prune (S∪cycleSupport A,mergeAssignment m (patternAssignment A p))
      · rfl
      · exact ih _ _ _

theorem foldFastCoordinates_eq {n : ℕ} {α : Type*}
    (leaf : PartialState (Fin n) → α → Option α)
    (prune : PartialState (Fin n) → Bool) (S : Finset (Fin n))
    (m : Fin 12 → Option (Fin n)) (faces : List (Fin 12 → Fin n)) (input : α) :
    foldFastCoordinates leaf prune S m faces input=foldEnumeration leaf prune S m faces input :=
  (foldFastCoordinates_eq_fast leaf prune S m faces input).trans
    (foldFastCompatible_eq leaf prune S m faces input)

#print axioms cachedPatternCoordinate_correct
#print axioms cachedPatternAssignment_eq
#print axioms foldFastCoordinates_eq
end FullTurnCertificate
'''
p=HERE/'CoordinateCache.lean';p.write_text(source)
(HERE/'COORDINATE-GENERATION.json').write_text(json.dumps({'status':'generated; finite table equality and generic proofs require strict checks','patterns':865,'positions_per_pattern':12,'coordinate_nibbles':10380,'packed_bits':word.bit_length(),'literal_bytes':len(literal),'source_bytes':len(source.encode()),'source_sha256':hashlib.sha256(source.encode()).hexdigest()},indent=2)+'\n')
print('coordinate table literal bytes',len(literal),'source bytes',len(source.encode()))
