import ContactSpec

/-!
In a picture of two touching exterior paths there are eight ways to
close a path through the contact. Grouping the mixed lengths in pairs
leaves two independent nonnegative slacks. Both slacks are bounded by
the central gap. This avoids a three-dimensional search through 22³
possible start indices and contact lengths.
-/
namespace TwentyTwo.Star

def Slack (a b d k s : ℕ) : Prop :=
  s+k ≤ d ∧ a+s+k ≤ 11 ∧ d+b ≤ s+11 ∧ s ≠ 5 ∧
    d+b ≠ s+6 ∧ d ≠ s+k+5 ∧ a+s+k ≠ 6

instance (a b d k s : ℕ) : Decidable (Slack a b d k s) := by unfold Slack; infer_instance

variable {x y d p q t : ℕ} {u : Bool}

lemma slack_of {a b k z w : ℕ} (lo : d+b < 22) (hi : d+a < 22)
    (left : valid (z+(d+b)) ∧ valid (z+(22-(d+b))))
    (right : valid (w+(d+a)) ∧ valid (w+(22-(d+a))))
    (sum : z+w+2*k+a+b=44) : ∃ s, Slack a b d k s ∧ z+(d+b)=22+2*s := by
  unfold valid at left right
  refine ⟨(z+(d+b)-22)/2,?_⟩
  unfold Slack
  omega

lemma Possible.slacks (h : Possible x y d p q t u) (sep : x+y+d < 22) :
    ∃ s r : ℕ, Slack (x+y) 0 d (if u then t else 0) s ∧
      Slack x y d (if u then 0 else t) r ∧ p = 11+s+r-d ∧
      q = 11+s-r-(if u then 0 else t) := by
  obtain ⟨hp,hq,ht,_,_,hx,hy,h⟩ := h
  obtain ⟨s,hs,es⟩ := slack_of (d:=d) (a:=x+y) (b:=0) (z:=bridge x y p q t u false false) (w:=bridge x y p q t u true true)
    (k:=if u then t else 0)
    (by omega) (by omega) (h false false) (by
      simpa [gapDist,add_assoc] using h true true)
    (by cases u <;> simp [bridge,Part] <;> omega)
  obtain ⟨r,hr,er⟩ := slack_of (d:=d) (a:=x) (b:=y) (z:=bridge x y p q t u false true) (w:=bridge x y p q t u true false)
    (k:=if u then 0 else t)
    (by omega) (by omega) (by simpa [gapDist] using h false true) (by simpa [gapDist] using h true false)
    (by cases u <;> simp [bridge,Part] <;> omega)
  refine ⟨s,r,hs,hr,?_⟩
  cases u <;> simp [bridge,Part] at es er ⊢ <;> omega

end TwentyTwo.Star
