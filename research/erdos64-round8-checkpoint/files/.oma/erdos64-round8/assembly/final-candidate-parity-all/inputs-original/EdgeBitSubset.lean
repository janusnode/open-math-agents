import EdgeBitCache
namespace FullTurnCertificate
theorem graphBits_contains {es : List (ℕ×ℕ)} {a b : ℕ}
    (hab : a<64 ∧ b<64) (he : (a,b)∈es) :
    (graphBits es).testBit (64*a+b)=true ∧ (graphBits es).testBit (64*b+a)=true := by
  induction es with
  | nil => simp at he
  | cons e es ih =>
    rcases List.mem_cons.mp he with h | h
    · subst e
      simp [graphBits,edgeBit,hab]
    · obtain ⟨h1,h2⟩ := ih h
      rcases e with ⟨u,v⟩
      simp only [graphBits,Nat.testBit_or,h1,h2,Bool.or_true,and_self]
theorem graphBits_complete {es : List (ℕ×ℕ)} {u v : ℕ}
    (hu : u<64) (hv : v<64) (h : Edge es u v) :
    (graphBits es).testBit (64*u+v)=true := by
  rcases h with h | h
  · exact (graphBits_contains ⟨hu,hv⟩ h).1
  · exact (graphBits_contains ⟨hv,hu⟩ h).2
def bitsSubset (small big : ℕ) : Bool := decide (small &&& big=small)
theorem bitsSubset_sound {small big i : ℕ} (hs : bitsSubset small big=true)
    (hi : small.testBit i=true) : big.testBit i=true := by
  have he : small &&& big=small := of_decide_eq_true hs
  have hh := congrArg (fun word : ℕ => word.testBit i) he
  simpa only [Nat.testBit_and,hi,Bool.true_and] using hh
theorem edge_of_bitsSubset {required actual : List (ℕ×ℕ)}
    (hb : ∀e∈required,e.1<64 ∧ e.2<64)
    (hs : bitsSubset (graphBits required) (graphBits actual)=true)
    {u v : ℕ} (he : Edge required u v) : Edge actual u v := by
  have hbound : u<64 ∧ v<64 := by
    rcases he with h | h
    · exact hb _ h
    · exact (hb _ h).symm
  exact graphBits_sound hbound.1 hbound.2
    (bitsSubset_sound hs (graphBits_complete hbound.1 hbound.2 he))
#print axioms edge_of_bitsSubset
end FullTurnCertificate
