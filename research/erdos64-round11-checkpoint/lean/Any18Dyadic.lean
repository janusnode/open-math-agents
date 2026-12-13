import Any18Check0
import Any18Check1
import Any18Check2
import Any18Check3
import Any18Check4
import Any18Check5
import Any18Check6
import Any18Check7
import Any18Check8
namespace Any18Dyadic
/-- One concrete choice gives a length below eighteen or a dyadic length.
No upper bound on the number of octadecagons is needed. -/
theorem select {m : ℕ} (hm : 1 ≤ m) (w : Fin 9) (a b : Fin 8) (p q t : Bool)
    (ha : 2*a.val+w.val ≤ 14) (hb : 2*b.val+w.val ≤ 14)
    (he : base m w a b p q t % 2 = 0) :
    ∃ (A B : Bool) (xs : List Bool), xs.length = m ∧
      (cost w a b p q t A B xs < 18 ∨
        ∃ e : ℕ, 2 ≤ e ∧ cost w a b p q t A B xs = 2^e) := by
  by_cases h : 27 ≤ m
  · obtain ⟨xs,hlen,hex⟩ := large h w a b p q t he
    exact ⟨false,false,xs,hlen,Or.inr hex⟩
  have all : ∀ w, Has w := by
    intro k
    fin_cases k
    · exact ok0
    · exact ok1
    · exact ok2
    · exact ok3
    · exact ok4
    · exact ok5
    · exact ok6
    · exact ok7
    · exact ok8
  obtain ⟨data,small_table⟩ := all w
  let v := (data m a.val >>> (28*(b.val+8*p.toNat+16*q.toNat+32*t.toNat))) % 268435456
  refine ⟨bit v,bit (v/2),bits m (v/4),bit_count _ _,?_⟩
  rcases small_table ⟨m,by omega⟩ a b p q t hm ha hb he with h | h | h | h | h
  · exact Or.inl h
  · exact Or.inr ⟨5,by decide,h⟩
  · exact Or.inr ⟨6,by decide,h⟩
  · exact Or.inr ⟨7,by decide,h⟩
  · exact Or.inr ⟨8,by decide,h⟩

end Any18Dyadic

#print axioms Any18Dyadic.select
