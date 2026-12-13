import ZigBits
namespace TwentyTwo.Zig
def Below (n : ℕ) := ∀ (s : Bool) (x y : Fin 11) (w : Fin 6),
    w.val < x.val → 1 ≤ y.val → y.val+w.val ≤ 10 →
    screen n s x.val y.val w.val

instance (n : ℕ) : Decidable (Below n) := by unfold Below; infer_instance
set_option maxHeartbeats 4000000
lemma short1 : Below 1 := by decide +kernel
lemma short2 : Below 2 := by decide +kernel
lemma short3 : Below 3 := by decide +kernel
lemma short4 : Below 4 := by decide +kernel
lemma short5 : Below 5 := by decide +kernel
lemma short6 : Below 6 := by decide +kernel
lemma short7 : Below 7 := by decide +kernel
lemma short8 : Below 8 := by decide +kernel
lemma short9 : Below 9 := by decide +kernel
lemma short10 : Below 10 := by decide +kernel
lemma short11 : Below 11 := by decide +kernel
lemma short12 : Below 12 := by decide +kernel
lemma short13 : Below 13 := by decide +kernel
lemma short14 : Below 14 := by decide +kernel
lemma short15 : Below 15 := by decide +kernel
lemma short16 : Below 16 := by decide +kernel
lemma short17 : Below 17 := by decide +kernel
lemma short18 : Below 18 := by decide +kernel
lemma short19 : Below 19 := by decide +kernel
lemma short (L : Layout) (h : L.m ≤ 19) :
    ∃ D, Target (L.total D) (D 0) (D (L.m+1)) := by
  have aux : ∀ n : ℕ, 1 ≤ n → n ≤ 19 → Below n := by
    intro n hlo hhi
    interval_cases n
    · exact short1
    · exact short2
    · exact short3
    · exact short4
    · exact short5
    · exact short6
    · exact short7
    · exact short8
    · exact short9
    · exact short10
    · exact short11
    · exact short12
    · exact short13
    · exact short14
    · exact short15
    · exact short16
    · exact short17
    · exact short18
    · exact short19
  exact screen_sound L (aux L.m L.pos h L.s L.x L.y L.w L.left L.right.1 L.right.2)

end TwentyTwo.Zig
