import LiftLeast

/-!
# Every checked branch supplies a remaining framed word

The input is one shortest cycle beginning with a matching edge. The
lexicographically least face also begins with that label. A prefix test
can reject it only by establishing a smaller face, by finding an exact
six-edge intersection or by producing a forbidden short relation.
-/
namespace TwentyTwo.Framed.Trim
open SimpleGraph
open TwentyTwo.Labels (Word Letter extend)
variable {V F : Type} {G : SimpleGraph V} {t : Bool} {f : Letter → F → F}
  {R : F → F} {π : F → V} {w v : Tagged} {u : Word}

def Found (t : Bool) (f : Letter → F → F) (R : F → F) :=
  ∃ z ∈ (table t).flatten, Closed f R z

lemma Live.variant_ok (A : Live G f R π w) (U : Uniform G t f R π) (z : ℕ) :
    Live G f R π (variant t w z) := by
  unfold variant
  apply Live.rotated _ U
  split
  · apply Live.flipped _ U
    split
    · exact A.back U
    exact A
  split
  · exact A.back U
  exact A

lemma finish (U : Uniform G t f R π) (x : F) (hg : Girth G)
    (h32 : ¬cycleGraph 32 ⊑ G) (A : Live G f R π w)
    (M : Minimal G f R π w) (p : u <+: w.1) (z : ℕ) (h : complete t u z = true) : Found t f R := by
  rw [complete,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨len,a⟩,b⟩ := h
  have eq := p.eq_of_length (len.trans A.len.symm)
  subst u
  have he : ∃ y, verdict t w y = true := by
    rcases w with ⟨u,_|_⟩
    · exact ⟨_,a⟩
    exact ⟨_,b⟩
  obtain ⟨y,c⟩ := he
  rw [verdict,A.cyclic U x,Bool.not_true,Bool.false_or] at c
  split at c
  · exact (U.no_bad x hg h32 (Check.runClosed U A.closed A.closed 3 A.closed _) c).elim
  split at c
  · rw [lower,decide_eq_true_eq] at c
    obtain ⟨a,b,e,l⟩ := c
    exact (not_lt_of_ge (M _ (A.variant_ok U (y/4%128))))
      (smaller (List.prefix_refl _) (List.prefix_refl _) _ a b e l) |>.elim
  split at c
  · rw [decide_eq_true_eq,address] at c
    have mem := List.mem_of_getElem? c
    cases h : (table t)[y/4/32]? with
    | none => simp [h] at mem
    | some b =>
      rw [h] at mem
      exact ⟨w,List.mem_flatten.mpr ⟨b,List.mem_of_getElem? h,mem⟩,A.closed⟩
  rw [decide_eq_true_eq] at c
  exact (A.few.ne c).elim

lemma at_leaf (U : Uniform G t f R π) (x : F) (hg : Girth G)
    (h32 : ¬cycleGraph 32 ⊑ G) (A : Live G f R π w) (M : Minimal G f R π w)
    (p : u <+: w.1) (q : ℕ) (h : leaf t u q = true) : Found t f R := by
  unfold leaf at h
  dsimp only at h
  split at h
  · split at h
    · exact (M.no_earlier A U p _ _ _ h).elim
    exact (M.no_prev A U p _ _ _ h).elim
  split at h
  · have H : Window G f R π u := ⟨w,A,p⟩
    exact (H.no_clash U x hg h32 _ _ h).elim
  exact finish U x hg h32 A M p _ h

lemma at_block (U : Uniform G t f R π) (x : F) (hg : Girth G)
    (h32 : ¬cycleGraph 32 ⊑ G) (A : Live G f R π w) (M : Minimal G f R π w)
    (k i q : ℕ) (hm : k+i=21) (h : check t k (w.1.take (i+1)) q = true) :
    Found t f R := by
  induction k generalizing i q with
  | zero => exact at_leaf U x hg h32 A M (List.take_prefix _ _) _ h
  | succ k ih =>
    rw [check] at h
    split at h
    · obtain ⟨e,eq⟩ := advance A U x i (by rw [A.len];omega)
      rw [Bool.and_eq_true] at h
      cases e
      · exact ih (i+1) _ (by omega) (eq ▸ h.1)
      exact ih (i+1) _ (by omega) (eq ▸ h.2)
    exact at_leaf U x hg h32 A M (List.take_prefix _ _) _ h

lemma at_verified (U : Uniform G t f R π) (x : F) (hg : Girth G)
    (h32 : ¬cycleGraph 32 ⊑ G) (A : Live G f R π w) (M : Minimal G f R π w)
    {k : ℕ} (h : Verified t k u) (i : ℕ) (hm : k+i=21)
    (eq : u = w.1.take (i+1)) : Found t f R := by
  induction h generalizing i with
  | block ok => exact at_block U x hg h32 A M _ _ _ hm (eq ▸ ok)
  | @fork k u _ _ ih jh =>
    obtain ⟨e,he⟩ := advance A U x i (by rw [A.len];omega)
    cases e
    · exact ih (i+1) (by omega) (by rw [eq];exact he)
    exact jh (i+1) (by omega) (by rw [eq];exact he)

lemma reduce (U : Uniform G t f R π) (x : F) (hg : Girth G)
    (h32 : ¬cycleGraph 32 ⊑ G) (A : Live G f R π w) (first : w.1.take 1 = [0])
    (checked : Verified t 21 [0]) : Found t f R := by
  obtain ⟨z,B,M⟩ := choose_minimum A
  exact at_verified U x hg h32 B M checked 0 rfl (M.first B A first).symm

end TwentyTwo.Framed.Trim
