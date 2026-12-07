import FullTurnPatchData

/-! Positive witness checking through a sound fast adjacency view. Old
neighbor hints are verified once; the new twelve edges are always explicit.
No completeness or shortest-path claim is made about the fast view. -/

namespace FullTurnCertificate
open SimpleGraph Function
open Fin.NatCast

def CycleValidBy (R : ℕ → ℕ → Prop) (n : ℕ) (c : List ℕ) : Prop :=
  c.length=n+3 ∧ c.Nodup ∧ ∀ i : Fin (n+3), R (codeAt c i) (codeAt c (i+1))

def WitnessValidBy (R : ℕ → ℕ → Prop) : RejectionWitness → Prop
  | .degreeFour center ns => ns.length=4 ∧ ns.Nodup ∧ ∀ v∈ns, R center v
  | .shortCycle c => CycleValidBy R (c.length-3) c ∧ c.length<12
  | .oddCycle c => CycleValidBy R (c.length-3) c ∧ Odd c.length
  | .cycle16 c => CycleValidBy R 13 c
  | .cycle32 c => CycleValidBy R 29 c
  | .theta l a b => (l=3 ∨ l=5) ∧ CycleValidBy R 9 a ∧ CycleValidBy R 9 b ∧
      (∀ i : Fin 12, (∃ j : Fin 12, codeAt a i=codeAt b j) ↔ i.val≤l) ∧
      (∀ i : Fin 12, i.val≤l → codeAt a i=codeAt b i)

instance (R : ℕ → ℕ → Prop) [DecidableRel R] (n : ℕ) (c : List ℕ) :
    Decidable (CycleValidBy R n c) := by
  unfold CycleValidBy
  infer_instance

instance (R : ℕ → ℕ → Prop) [DecidableRel R] (w : RejectionWitness) :
    Decidable (WitnessValidBy R w) := by
  cases w <;> unfold WitnessValidBy <;> infer_instance

theorem cycleValid_of_by {R : ℕ → ℕ → Prop} {es : List (ℕ × ℕ)}
    (hs : ∀ u v, R u v → Edge es u v) {n : ℕ} {c : List ℕ}
    (h : CycleValidBy R n c) : CycleValid es n c :=
  ⟨h.1,h.2.1,fun i => hs _ _ (h.2.2 i)⟩

theorem witnessValid_of_by {R : ℕ → ℕ → Prop} {es : List (ℕ × ℕ)}
    (hs : ∀ u v, R u v → Edge es u v) {w : RejectionWitness}
    (h : WitnessValidBy R w) : WitnessValid es w := by
  cases w with
  | degreeFour center ns => exact ⟨h.1,h.2.1,fun v hv => hs _ _ (h.2.2 v hv)⟩
  | shortCycle c => exact ⟨cycleValid_of_by hs h.1,h.2⟩
  | oddCycle c => exact ⟨cycleValid_of_by hs h.1,h.2⟩
  | cycle16 c => exact cycleValid_of_by hs h
  | cycle32 c => exact cycleValid_of_by hs h
  | theta l a b =>
    exact ⟨h.1,cycleValid_of_by hs h.2.1,cycleValid_of_by hs h.2.2.1,h.2.2.2⟩

/-- ASCII byte access avoids repeatedly traversing a long literal string. -/
def byteCode (text : String) (i : ℕ) : ℕ := ((text.toUTF8[i]?).getD 0).toNat

def byteDigit (text : String) (i : ℕ) : ℕ :=
  (decodeDigit (Char.ofNat (byteCode text i))).getD 63

def NeighborSound (es : List (ℕ × ℕ)) (n : ℕ) (table : String) : Prop :=
  ∀ u : Fin n, ∀ k : Fin 3,
    byteDigit table (3*u.val+k.val)=63 ∨
      Edge es u.val (byteDigit table (3*u.val+k.val))

instance (es : List (ℕ × ℕ)) (n : ℕ) (table : String) :
    Decidable (NeighborSound es n table) := by
  unfold NeighborSound
  infer_instance

def neighborAdj (n : ℕ) (table : String) (u v : ℕ) : Bool :=
  decide (u<n ∧ v≠63) &&
    (List.finRange 3).any (fun k => byteDigit table (3*u+k.val)==v)

theorem neighborAdj_sound {es : List (ℕ × ℕ)} {n : ℕ} {table : String}
    (hs : NeighborSound es n table) {u v : ℕ} (h : neighborAdj n table u v=true) :
    Edge es u v := by
  obtain ⟨hg,hany⟩ := Bool.and_eq_true_iff.mp h
  have hguard : u<n ∧ v≠63 := of_decide_eq_true hg
  obtain ⟨k,_,hk⟩ := List.any_eq_true.mp hany
  have he : byteDigit table (3*u+k.val)=v := beq_iff_eq.mp hk
  rcases hs ⟨u,hguard.1⟩ k with h63 | he'
  · exact False.elim (hguard.2 (he.symm.trans h63))
  · simpa only [he] using he'

def cycleAdj (labels : Fin 12 → ℕ) (u v : ℕ) : Bool :=
  (List.finRange 12).any (fun i => decide
    ((u=labels i ∧ v=labels (i+1)) ∨ (v=labels i ∧ u=labels (i+1))))

theorem cycleAdj_sound {es : List (ℕ × ℕ)} {labels : Fin 12 → ℕ} {u v : ℕ}
    (h : cycleAdj labels u v=true) : Edge (extensionEdges es labels) u v := by
  obtain ⟨i,_,hi⟩ := List.any_eq_true.mp h
  have he : (labels i,labels (i+1))∈cycleEdges12 labels := List.mem_ofFn.mpr ⟨i,rfl⟩
  rcases of_decide_eq_true hi with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact Or.inl (List.mem_append.mpr (Or.inr he))
  · exact Or.inr (List.mem_append.mpr (Or.inr he))

def patchAdj (p : RawPatchData) (key : List Char) (u v : ℕ) : Bool :=
  neighborAdj p.target.vertexCount p.neighbors u v ||
    cycleAdj (keyCycleLabel p.target.vertexCount key) u v

theorem patchAdj_sound (p : RawPatchData) (key : List Char)
    (hs : NeighborSound p.target.edges p.target.vertexCount p.neighbors)
    {u v : ℕ} (h : patchAdj p key u v=true) : Edge (patchExtensionEdges p key) u v := by
  rcases Bool.or_eq_true_iff.mp h with hold | hnew
  · rcases neighborAdj_sound hs hold with he | he
    · exact Or.inl (List.mem_append.mpr (Or.inl he))
    · exact Or.inr (List.mem_append.mpr (Or.inl he))
  · exact cycleAdj_sound hnew

def checkWitnessBy (R : ℕ → ℕ → Prop) [DecidableRel R]
    (input : List Char) : Option (List Char) := do
  let (w,rest) ← parseWitness input
  if WitnessValidBy R w then pure rest else none

theorem by_valid_of_checked_parsed {R : ℕ → ℕ → Prop} [DecidableRel R]
    {input rest : List Char} {w : RejectionWitness}
    (hp : parseWitness input=some (w,rest))
    (hc : checkWitnessBy R input=some rest) : WitnessValidBy R w := by
  by_contra hn
  simp [checkWitnessBy,hp,hn] at hc

#print axioms witnessValid_of_by
#print axioms patchAdj_sound
end FullTurnCertificate
