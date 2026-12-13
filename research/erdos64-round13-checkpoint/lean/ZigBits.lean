import ZigWalk
namespace TwentyTwo.Zig

/-- Bits mark admissible lengths before the interior faces. -/
structure Row where
  yes : ℕ
  no : ℕ

def Row.get (r : Row) (d : Bool) := if d then r.yes else r.no

def Row.step (r : Row) (p d : Bool) :=
  (r.yes >>> turnCost p d true) ||| (r.no >>> turnCost p d false)

def Row.prepend (r : Row) (p : Bool) : Row :=
  ⟨r.step p true,r.step p false⟩

def table (T : ℕ) (e : Bool) : ℕ → Bool → Row
  | 0, _ => ⟨T >>> toll true e,T >>> toll false e⟩
  | m+1, s => (table T e m (!s)).prepend (!s)

lemma bit_sound {T n c : ℕ} {s d e : Bool}
    (h : ((table T e n s).get d).testBit c) :
    ∃ z, Walk n s d e z ∧ T.testBit (c+z) := by
  induction n generalizing c s d with
  | zero =>
    refine ⟨_,Walk.empty s d e,?_⟩
    cases d <;> simpa [table,Row.get,Nat.testBit_shiftRight,add_comm] using h
  | succ n ih =>
    have he : ((table T e (n+1) s).get d) = (table T e n (!s)).step (!s) d := by
      cases d <;> rfl
    rw [he,Row.step,Nat.testBit_or,Bool.or_eq_true,
      Nat.testBit_shiftRight,Nat.testBit_shiftRight] at h
    rcases h with a|a
    · obtain ⟨z,w,k⟩ := ih (d:=true) (s:=!s) (c:=_) a
      exact ⟨_,Walk.add w,by rwa [show c+(turnCost (!s) d true+z)=turnCost (!s) d true+c+z by omega]⟩
    · obtain ⟨z,w,k⟩ := ih (d:=false) (s:=!s) (c:=_) a
      exact ⟨_,Walk.add w,by rwa [show c+(turnCost (!s) d false+z)=turnCost (!s) d false+c+z by omega]⟩

def flags (d e : Bool) : ℕ :=
  (2^(if d=e then 22 else 23)-1) ||| (2^32) ||| (2^64) ||| (2^128) ||| (2^256)

lemma flags_sound {d e : Bool} {k : ℕ} (h : (flags d e).testBit k) : Target k d e := by
  unfold flags at h
  simp only [Nat.testBit_or,Bool.or_eq_true,Nat.testBit_two_pow,decide_eq_true_eq] at h
  rcases h with (((lo|h32)|h64)|h128)|h256
  · rw [Nat.testBit_two_pow_sub_one,decide_eq_true_eq] at lo
    split at lo
    · exact Or.inl lo
    rename_i ne
    exact (show k<22 ∨ k=22 by omega).imp_right fun e => Or.inl ⟨e,ne⟩
  · exact Or.inr (Or.inr ⟨5,by decide,by omega⟩)
  · exact Or.inr (Or.inr ⟨6,by decide,by omega⟩)
  · exact Or.inr (Or.inr ⟨7,by decide,by omega⟩)
  · exact Or.inr (Or.inr ⟨8,by decide,by omega⟩)

def accepts (m : ℕ) (s d e : Bool) := (table (flags d e) e m s).get d

def test (m : ℕ) (s : Bool) (x y w : ℕ) (d e : Bool) :=
  (accepts m s d e).testBit (endCost x y w d e)

def screen (m : ℕ) (s : Bool) (x y w : ℕ) :=
  let ok := test m s x y w
  ok false false || ok false true || ok true false || ok true true

lemma screen_sound (L : Layout) (h : screen L.m L.s L.x.val L.y.val L.w.val) :
    ∃ D, Target (L.total D) (D 0) (D (L.m+1)) := by
  have aux (d e : Bool) (b : test L.m L.s L.x.val L.y.val L.w.val d e) :
      ∃ D, Target (L.total D) (D 0) (D (L.m+1)) := by
    obtain ⟨z,w,ht⟩ := bit_sound (T:=flags d e) (n:=L.m) (c:=L.ends d e)
      (s:=L.s) (d:=d) (e:=e) b
    exact L.suffices w (flags_sound ht)
  simp only [screen,Bool.or_eq_true] at h
  rcases h with ((b|b)|b)|b
  · exact aux false false b
  · exact aux false true b
  · exact aux true false b
  · exact aux true true b

end TwentyTwo.Zig
