import FastCycle
import EdgeBitCache
namespace FullTurnCertificate

def fastNodupAux (seen : ℕ) : List ℕ → Bool
  | [] => true
  | u::rest => if u<64 then
      if seen.testBit u then false else fastNodupAux (seen ||| (1 <<< u)) rest
    else false

def fastNodup (c : List ℕ) : Bool := fastNodupAux 0 c

theorem fastNodupAux_sound (seen : ℕ) (c : List ℕ) (h : fastNodupAux seen c=true) :
    c.Nodup ∧ ∀ x∈c, seen.testBit x=false := by
  induction c generalizing seen with
  | nil => exact ⟨by simp,by simp⟩
  | cons u rest ih =>
    by_cases hu : u<64
    · cases hs : seen.testBit u with
      | true => simp [fastNodupAux,hu,hs] at h
      | false =>
        have hr : fastNodupAux (seen ||| (1 <<< u)) rest=true := by
          simpa [fastNodupAux,hu,hs] using h
        obtain ⟨hnd,hbits⟩ := ih _ hr
        have hself : (1 <<< u : ℕ).testBit u=true := (shiftOne_bit u u).mpr rfl
        have hnot : u∉rest := by
          intro hmem
          have hh := hbits u hmem
          simp only [Nat.testBit_or,hself,Bool.or_true,Bool.true_eq_false] at hh
        refine ⟨List.nodup_cons.mpr ⟨hnot,hnd⟩,?_⟩
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hs
        · have hh := hbits x hx
          cases hb : seen.testBit x with
          | false => rfl
          | true => simp [Nat.testBit_or,hb] at hh
    · simp [fastNodupAux,hu] at h

theorem fastNodup_sound {c : List ℕ} (h : fastNodup c=true) : c.Nodup :=
  (fastNodupAux_sound 0 c h).1

def fastCycleBits (adj : ℕ → ℕ → Bool) (n : ℕ) (c : List ℕ) : Bool :=
  decide (c.length=n+3) && (fastNodup c &&
    match c with
    | [] => false
    | first::rest => fastClosedChain adj first first rest)

theorem fastCycleBits_sound {adj : ℕ → ℕ → Bool} {es : List (ℕ×ℕ)}
    (adjSound : ∀ u v, adj u v=true → Edge es u v) {n : ℕ} {c : List ℕ}
    (h : fastCycleBits adj n c=true) : CycleValid es n c := by
  cases c with
  | nil => simp [fastCycleBits] at h
  | cons first rest =>
    have hh : (first::rest).length=n+3 ∧ fastNodup (first::rest)=true ∧
        fastClosedChain adj first first rest=true := by
      simpa only [fastCycleBits,Bool.and_eq_true,decide_eq_true_eq] using h
    obtain ⟨hpath,hclose⟩ := fastClosedChain_sound adjSound first first rest hh.2.2
    exact cycleValid_of_closed_chain hh.1 (fastNodup_sound hh.2.1) hpath (by
      intro hn
      simpa only [List.head_cons] using hclose hn)

def fastWitnessValidBits (adj : ℕ → ℕ → Bool) (es : List (ℕ×ℕ)) : RejectionWitness → Bool
  | .degreeFour center neighbors => decide (DegreeFourValid es center neighbors)
  | .shortCycle c => fastCycleBits adj (c.length-3) c && decide (c.length<12)
  | .oddCycle c => fastCycleBits adj (c.length-3) c && decide (Odd c.length)
  | .cycle16 c => fastCycleBits adj 13 c
  | .cycle32 c => fastCycleBits adj 29 c
  | .theta l a b => decide ((l=3 ∨ l=5) ∧ ThetaValid es l a b)

theorem fastWitnessValidBits_sound {adj : ℕ → ℕ → Bool} {es : List (ℕ×ℕ)}
    (adjSound : ∀ u v, adj u v=true → Edge es u v) {w : RejectionWitness}
    (h : fastWitnessValidBits adj es w=true) : WitnessValid es w := by
  cases w with
  | degreeFour center neighbors =>
    simpa only [fastWitnessValidBits,WitnessValid,decide_eq_true_eq] using h
  | shortCycle c =>
    have hh : fastCycleBits adj (c.length-3) c=true ∧ c.length<12 := by
      simpa only [fastWitnessValidBits,Bool.and_eq_true,decide_eq_true_eq] using h
    exact ⟨fastCycleBits_sound adjSound hh.1,hh.2⟩
  | oddCycle c =>
    have hh : fastCycleBits adj (c.length-3) c=true ∧ Odd c.length := by
      simpa only [fastWitnessValidBits,Bool.and_eq_true,decide_eq_true_eq] using h
    exact ⟨fastCycleBits_sound adjSound hh.1,hh.2⟩
  | cycle16 c => exact fastCycleBits_sound adjSound h
  | cycle32 c => exact fastCycleBits_sound adjSound h
  | theta l a b =>
    simpa only [fastWitnessValidBits,WitnessValid,decide_eq_true_eq] using h

#print axioms fastNodup_sound
#print axioms fastCycleBits_sound
#print axioms fastWitnessValidBits_sound
end FullTurnCertificate
