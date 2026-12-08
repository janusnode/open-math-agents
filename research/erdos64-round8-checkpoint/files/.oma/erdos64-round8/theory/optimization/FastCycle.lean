import FullTurnCertificateConsumer
namespace FullTurnCertificate
open SimpleGraph

def fastClosedChain (adj : ℕ → ℕ → Bool) (first : ℕ) : ℕ → List ℕ → Bool
  | u,[] => adj u first
  | u,v::rest => adj u v && fastClosedChain adj first v rest

def fastCycle (adj : ℕ → ℕ → Bool) (n : ℕ) (c : List ℕ) : Bool :=
  decide (c.length=n+3) && (decide c.Nodup &&
    match c with
    | [] => false
    | first::rest => fastClosedChain adj first first rest)

theorem fastClosedChain_sound {adj : ℕ → ℕ → Bool} {es : List (ℕ×ℕ)}
    (adjSound : ∀ u v, adj u v=true → Edge es u v) (first : ℕ) :
    ∀ (u : ℕ) (rest : List ℕ), fastClosedChain adj first u rest=true →
      (u::rest).IsChain (Edge es) ∧
        ∀ h : u::rest≠[], Edge es ((u::rest).getLast h) first := by
  intro u rest
  induction rest generalizing u with
  | nil =>
    intro h
    refine ⟨by simp,?_⟩
    intro hn
    exact adjSound u first h
  | cons v rest ih =>
    intro h
    have hh : adj u v=true ∧ fastClosedChain adj first v rest=true := by
      simpa only [fastClosedChain,Bool.and_eq_true] using h
    obtain ⟨htail,hclose⟩ := ih v hh.2
    refine ⟨List.isChain_cons_cons.mpr ⟨adjSound u v hh.1,htail⟩,?_⟩
    intro hn
    simpa only [List.getLast_cons_cons] using hclose (by simp)

theorem cycleValid_of_closed_chain {es : List (ℕ×ℕ)} {n : ℕ} {c : List ℕ}
    (hlen : c.length=n+3) (hnd : c.Nodup) (hpath : c.IsChain (Edge es))
    (hclose : ∀ h : c≠[], Edge es (c.getLast h) (c.head h)) : CycleValid es n c := by
  refine ⟨hlen,hnd,?_⟩
  intro i
  have hi : i.val<c.length := by have := i.isLt; omega
  have hjlt : (i+1 : Fin (n+3)).val<c.length := by have := (i+1).isLt; omega
  have val : (i+1 : Fin (n+3)).val=(i.val+1)%(n+3) := by
    rw [Fin.val_add,Fin.val_one',Nat.mod_eq_of_lt (by omega : 1<n+3)]
  change Edge es (c.getD i.val 0) (c.getD (i+1).val 0)
  rw [List.getD_eq_getElem c 0 hi,List.getD_eq_getElem c 0 hjlt]
  by_cases inside : i.val+1<c.length
  · have eq : (i+1 : Fin (n+3)).val=i.val+1 :=
      val.trans (Nat.mod_eq_of_lt (by omega))
    simpa only [eq] using hpath.getElem i.val inside
  · have last : i.val=c.length-1 := by omega
    have start : (i+1 : Fin (n+3)).val=0 := by
      rw [val,show i.val+1=n+3 by omega,Nat.mod_self]
    have h := hclose (List.length_pos_iff.mp (by omega))
    simpa only [last,start,List.head_eq_getElem,List.getLast_eq_getElem] using h

theorem fastCycle_sound {adj : ℕ → ℕ → Bool} {es : List (ℕ×ℕ)}
    (adjSound : ∀ u v, adj u v=true → Edge es u v) {n : ℕ} {c : List ℕ}
    (h : fastCycle adj n c=true) : CycleValid es n c := by
  cases c with
  | nil => simp [fastCycle] at h
  | cons first rest =>
    have hh : (first::rest).length=n+3 ∧ (first::rest).Nodup ∧
        fastClosedChain adj first first rest=true := by
      simpa only [fastCycle,Bool.and_eq_true,decide_eq_true_eq] using h
    obtain ⟨hpath,hclose⟩ := fastClosedChain_sound adjSound first first rest hh.2.2
    exact cycleValid_of_closed_chain hh.1 hh.2.1 hpath (by
      intro hn
      simpa only [List.head_cons] using hclose hn)

def fastWitnessValid (adj : ℕ → ℕ → Bool) (es : List (ℕ×ℕ)) : RejectionWitness → Bool
  | .degreeFour center neighbors => decide (DegreeFourValid es center neighbors)
  | .shortCycle c => fastCycle adj (c.length-3) c && decide (c.length<12)
  | .oddCycle c => fastCycle adj (c.length-3) c && decide (Odd c.length)
  | .cycle16 c => fastCycle adj 13 c
  | .cycle32 c => fastCycle adj 29 c
  | .theta l a b => decide ((l=3 ∨ l=5) ∧ ThetaValid es l a b)

theorem fastWitnessValid_sound {adj : ℕ → ℕ → Bool} {es : List (ℕ×ℕ)}
    (adjSound : ∀ u v, adj u v=true → Edge es u v) {w : RejectionWitness}
    (h : fastWitnessValid adj es w=true) : WitnessValid es w := by
  cases w with
  | degreeFour center neighbors =>
    simpa only [fastWitnessValid,WitnessValid,decide_eq_true_eq] using h
  | shortCycle c =>
    have hh : fastCycle adj (c.length-3) c=true ∧ c.length<12 := by
      simpa only [fastWitnessValid,Bool.and_eq_true,decide_eq_true_eq] using h
    exact ⟨fastCycle_sound adjSound hh.1,hh.2⟩
  | oddCycle c =>
    have hh : fastCycle adj (c.length-3) c=true ∧ Odd c.length := by
      simpa only [fastWitnessValid,Bool.and_eq_true,decide_eq_true_eq] using h
    exact ⟨fastCycle_sound adjSound hh.1,hh.2⟩
  | cycle16 c => exact fastCycle_sound adjSound h
  | cycle32 c => exact fastCycle_sound adjSound h
  | theta l a b =>
    simpa only [fastWitnessValid,WitnessValid,decide_eq_true_eq] using h

def fastCheckWitness (adj : ℕ → ℕ → Bool) (es : List (ℕ×ℕ))
    (input : List Char) : Option (List Char) := do
  let (w,rest) ← parseWitness input
  match fastWitnessValid adj es w with
  | true => some rest
  | false => none

theorem fastCheckedWitness_exists {adj : ℕ → ℕ → Bool} {es : List (ℕ×ℕ)}
    (adjSound : ∀ u v, adj u v=true → Edge es u v) {input rest : List Char}
    (h : fastCheckWitness adj es input=some rest) : ∃ w, WitnessValid es w := by
  cases hp : parseWitness input with
  | none => simp [fastCheckWitness,hp] at h
  | some pair =>
    rcases pair with ⟨w,tail⟩
    cases hv : fastWitnessValid adj es w with
    | false => simp [fastCheckWitness,hp,hv] at h
    | true => exact ⟨w,fastWitnessValid_sound adjSound hv⟩

def fastCheckLeaf (adj : ℕ → ℕ → Bool) (targets : List NextTarget)
    (es : List (ℕ×ℕ)) (input : List Char) : Option (List Char) :=
  match fastCheckWitness adj es input with
  | some rest => some rest
  | none => match checkNext targets es input with
    | none => none
    | some (_,rest) => some rest

theorem fastCheckLeaf_sound {adj : ℕ → ℕ → Bool} {targets : List NextTarget}
    {es : List (ℕ×ℕ)} (adjSound : ∀ u v, adj u v=true → Edge es u v)
    {input rest : List Char} (h : fastCheckLeaf adj targets es input=some rest) :
    LeafEvidence es targets := by
  cases hw : fastCheckWitness adj es input with
  | some tail => exact Or.inl (fastCheckedWitness_exists adjSound hw)
  | none =>
    cases hn : checkNext targets es input with
    | none => simp [fastCheckLeaf,hw,hn] at h
    | some pair =>
      rcases pair with ⟨index,tail⟩
      obtain ⟨target,codes,ht,_,hv⟩ := checked_next_exists hn
      exact Or.inr ⟨index,target,codes,ht,hv⟩

#print axioms fastCycle_sound
#print axioms fastWitnessValid_sound
#print axioms fastCheckLeaf_sound
end FullTurnCertificate
