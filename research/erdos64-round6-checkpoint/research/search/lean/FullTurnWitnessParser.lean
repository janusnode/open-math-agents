import FullTurnWitnessSemantics

/-! A total parser for compact finite rejection witnesses. Numeric decoding
has no trust role: the finite checker validates every decoded vertex list. -/

namespace FullTurnCertificate
open SimpleGraph Function

inductive RejectionWitness where
  | degreeFour (center : ℕ) (neighbors : List ℕ)
  | shortCycle (cycle : List ℕ)
  | oddCycle (cycle : List ℕ)
  | cycle16 (cycle : List ℕ)
  | cycle32 (cycle : List ℕ)
  | theta (length : ℕ) (first second : List ℕ)
  deriving DecidableEq, Repr

def WitnessValid (es : List (ℕ × ℕ)) : RejectionWitness → Prop
  | .degreeFour center neighbors => DegreeFourValid es center neighbors
  | .shortCycle c => CycleValid es (c.length-3) c ∧ c.length < 12
  | .oddCycle c => CycleValid es (c.length-3) c ∧ Odd c.length
  | .cycle16 c => CycleValid es 13 c
  | .cycle32 c => CycleValid es 29 c
  | .theta l a b => (l=3 ∨ l=5) ∧ ThetaValid es l a b

instance (es : List (ℕ × ℕ)) (w : RejectionWitness) : Decidable (WitnessValid es w) := by
  cases w <;> unfold WitnessValid <;> infer_instance

structure AvoidsWitnesses {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : Prop where
  degree : ∀ v, G.degree v ≤ 3
  girth : ∀ v (q : G.Walk v v), q.IsCycle → 12 ≤ q.length
  bipartite : G.IsBipartite
  no16 : ¬ cycleGraph 16 ⊑ G
  no32 : ¬ cycleGraph 32 ⊑ G
  noTheta3 : ¬ DodecagonTheta.CleanTheta G 3
  noTheta5 : ¬ DodecagonTheta.CleanTheta G 5

theorem false_of_valid_witness {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {es : List (ℕ × ℕ)}
    (F : ℕ → V) (hF : Set.InjOn F (Vertices es))
    (hadj : ∀ u v, (u,v) ∈ es → G.Adj (F u) (F v))
    (avoid : AvoidsWitnesses G) {w : RejectionWitness} (h : WitnessValid es w) : False := by
  cases w with
  | degreeFour center neighbors =>
    exact false_of_degree_four F hF hadj h avoid.degree
  | shortCycle c =>
    have hL := h.1.1
    have hshort : c.length < 12 := h.2
    exact false_of_short_cycle F hF hadj h.1 (by omega) avoid.girth
  | oddCycle c =>
    have hL := h.1.1
    exact false_of_odd_cycle F hF hadj h.1 (by simpa only [← hL] using h.2) avoid.bipartite
  | cycle16 c => exact avoid.no16 (contains16_of_valid F hF hadj h)
  | cycle32 c => exact avoid.no32 (contains32_of_valid F hF hadj h)
  | theta l a b =>
    rcases h.1 with rfl | rfl
    · exact avoid.noTheta3 (clean_theta_of_valid F hF hadj h.2)
    · exact avoid.noTheta5 (clean_theta_of_valid F hF hadj h.2)

/-- The audit alphabet is 0..9,A..Z,a..z,-,_. -/
def decodeDigit (c : Char) : Option ℕ :=
  let n := c.toNat
  if 48 ≤ n ∧ n ≤ 57 then some (n-48)
  else if 65 ≤ n ∧ n ≤ 90 then some (n-65+10)
  else if 97 ≤ n ∧ n ≤ 122 then some (n-97+36)
  else if n=45 then some 62
  else if n=95 then some 63
  else none

def readDigit : List Char → Option (ℕ × List Char)
  | [] => none
  | c::cs => do
      let n ← decodeDigit c
      pure (n,cs)

def readDigits : ℕ → List Char → Option (List ℕ × List Char)
  | 0, cs => some ([],cs)
  | n+1, cs => do
      let (v,tail) ← readDigit cs
      let (vs,rest) ← readDigits n tail
      pure (v::vs,rest)

/-- Parse one rejecting leaf. Next-patch embeddings have a separate checker;
an N placeholder is deliberately rejected here. -/
def parseWitness : List Char → Option (RejectionWitness × List Char)
  | [] => none
  | tag::input =>
    if tag='D' then do
      let (v,tail) ← readDigit input
      let (neighbors,rest) ← readDigits 4 tail
      pure (.degreeFour v neighbors,rest)
    else if tag='S' ∨ tag='O' ∨ tag='C' then do
      let (n,tail) ← readDigit input
      let (c,rest) ← readDigits n tail
      if tag='S' then pure (.shortCycle c,rest)
      else if tag='O' then pure (.oddCycle c,rest)
      else if n=16 then pure (.cycle16 c,rest)
      else if n=32 then pure (.cycle32 c,rest)
      else none
    else if tag='T' then do
      let (l,tail) ← readDigit input
      let (a,tail) ← readDigits 12 tail
      let (b,rest) ← readDigits 12 tail
      pure (.theta l a b,rest)
    else none

def checkWitness (es : List (ℕ × ℕ)) (input : List Char) : Option (List Char) := do
  let (w,rest) ← parseWitness input
  if WitnessValid es w then pure rest else none

theorem valid_of_checked_parsed {es : List (ℕ × ℕ)} {input rest : List Char}
    {w : RejectionWitness} (hp : parseWitness input = some (w,rest))
    (hc : checkWitness es input = some rest) : WitnessValid es w := by
  by_contra hn
  simp [checkWitness,hp,hn] at hc

theorem checked_witness_exists {es : List (ℕ × ℕ)} {input rest : List Char}
    (hc : checkWitness es input = some rest) :
    ∃ w, parseWitness input = some (w,rest) ∧ WitnessValid es w := by
  cases hp : parseWitness input with
  | none => simp [checkWitness,hp] at hc
  | some pair =>
    rcases pair with ⟨w,tail⟩
    by_cases hv : WitnessValid es w
    · have he : tail=rest := by simpa [checkWitness,hp,hv] using hc
      subst tail
      exact ⟨w,rfl,hv⟩
    · simp [checkWitness,hp,hv] at hc

theorem false_of_checked_witness {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {es : List (ℕ × ℕ)}
    (F : ℕ → V) (hF : Set.InjOn F (Vertices es))
    (hadj : ∀ u v, (u,v) ∈ es → G.Adj (F u) (F v))
    (avoid : AvoidsWitnesses G) {input rest : List Char}
    (hc : checkWitness es input = some rest) : False := by
  obtain ⟨w,_,hw⟩ := checked_witness_exists hc
  exact false_of_valid_witness F hF hadj avoid hw

#print axioms false_of_valid_witness
#print axioms valid_of_checked_parsed
#print axioms false_of_checked_witness
end FullTurnCertificate
