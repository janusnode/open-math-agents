import FullTurnWitnessSemantics
namespace FullTurnCertificate
def edgeBit (a b : ℕ) : ℕ :=
  if a<64 ∧ b<64 then (1 <<< (64*a+b)) ||| (1 <<< (64*b+a)) else 0
def graphBits : List (ℕ×ℕ) → ℕ
  | [] => 0
  | (a,b)::es => edgeBit a b ||| graphBits es
def bitAdj (bits u v : ℕ) : Bool :=
  decide (u<64 ∧ v<64) && bits.testBit (64*u+v)
theorem shiftOne_bit (p q : ℕ) :
    (1 <<< p : ℕ).testBit q=true ↔ p=q := by
  simp only [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq,
    Nat.testBit_one_eq_true_iff_self_eq_zero]
  omega
theorem graphBits_sound {es : List (ℕ×ℕ)} {u v : ℕ}
    (_hu : u<64) (hv : v<64) (h : (graphBits es).testBit (64*u+v)=true) : Edge es u v := by
  induction es with
  | nil => simp [graphBits] at h
  | cons e es ih =>
    rcases e with ⟨a,b⟩
    simp only [graphBits,Nat.testBit_or,Bool.or_eq_true] at h
    rcases h with h | h
    · by_cases hab : a<64 ∧ b<64
      · simp only [edgeBit,if_pos hab,Nat.testBit_or,Bool.or_eq_true,shiftOne_bit] at h
        rcases h with h | h
        · have ha : a=u := by omega
          have hb : b=v := by omega
          subst a; subst b
          exact Or.inl (List.mem_cons_self)
        · have ha : a=v := by omega
          have hb : b=u := by omega
          subst a; subst b
          exact Or.inr (List.mem_cons_self)
      · simp only [edgeBit,if_neg hab,Nat.zero_testBit,Bool.false_eq_true] at h
    · rcases ih h with he | he
      · exact Or.inl (List.mem_cons_of_mem _ he)
      · exact Or.inr (List.mem_cons_of_mem _ he)
theorem bitAdj_sound {es : List (ℕ×ℕ)} {u v : ℕ}
    (h : bitAdj (graphBits es) u v=true) : Edge es u v := by
  simp only [bitAdj,Bool.and_eq_true,decide_eq_true_eq] at h
  exact graphBits_sound h.1.1 h.1.2 h.2
theorem graphBits_append (a b : List (ℕ×ℕ)) :
    graphBits (a++b)=graphBits a ||| graphBits b := by
  induction a with
  | nil => simp [graphBits]
  | cons e es ih =>
    rcases e with ⟨u,v⟩
    simp only [List.cons_append,graphBits,ih,Nat.or_assoc]
#print axioms bitAdj_sound
end FullTurnCertificate
