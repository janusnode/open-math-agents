import G22Prefix
/-!
# Soundness of the segmented prefix certificate

For each shortest cyclic word choose a lexicographically first representative
among its oriented, relabelled versions. A segment follows that representative
until a failed symmetry or geometric test, or until the full word is recovered.
-/
namespace TwentyTwo.Labels
open SimpleGraph Function Finset
open Fin.NatCast

variable {V : Type} {G : SimpleGraph V}
variable {base : Line} {test : Test} {d : Bool} {f : Letter → V → V} {a : Ring V} {l : Line}

lemma no_leaf (C : Candidate G d base l) (M : Minimal G d base l 22) (hg : Girth G)
    (h32 : ¬cycleGraph 32 ⊑ G) (fail : ∀ z, test (letters l) z ≠ true) (n q : ℕ) : leaf test d (till l n) q ≠ true := by
  obtain ⟨f,a,A⟩ := C.2
  simp only [leaf]
  split
  · exact no_earlier C M _ _ _ _
  split
  · exact no_clash A hg h32 _ _ _
  · exact no_complete A fail _ _

lemma no_check (C : Candidate G d base l) (M : Minimal G d base l 22) (hg : Girth G)
    (h32 : ¬cycleGraph 32 ⊑ G) (fail : ∀ z, test (letters l) z ≠ true)
    (m i q : ℕ) (hm : m+i=21) : check test d m (till l (i+1)) q ≠ true := by
  induction m generalizing i q with
  | zero => rw [check]; exact no_leaf C M hg h32 fail _ _
  | succ m ih =>
    rw [check]
    split
    · intro h
      obtain ⟨f,a,A⟩ := C.2
      obtain ⟨b,he⟩ := next_prefix A ⟨i,by omega⟩ (by simpa using
        (show i < 21 by omega))
      rw [Bool.and_eq_true] at h
      change extend d (till l (i+1)) b = till l (i+2) at he
      cases b
      · exact ih (i+1) _ (by omega) (he ▸ h.1)
      · exact ih (i+1) _ (by omega) (he ▸ h.2)
    · exact no_leaf C M hg h32 fail _ _

lemma no_verified (C : Candidate G d base l) (M : Minimal G d base l 22) (hg : Girth G)
    (h32 : ¬cycleGraph 32 ⊑ G) (fail : ∀ z, test (letters l) z ≠ true)
    {k u} (h : Verified test d k u) (i : ℕ) (hm : k+i=21)
    (hu : u = till l (i+1)) : False := by
  induction h generalizing i with
  | block ok => exact no_check C M hg h32 fail _ _ _ hm (hu ▸ ok)
  | @fork k u left right ih jh =>
    obtain ⟨f,a,A⟩ := C.2
    obtain ⟨b,he⟩ := next_prefix A ⟨i,by omega⟩ (by simpa using (show i < 21 by omega))
    change extend d (till l (i+1)) b = till l (i+2) at he
    cases b
    · exact ih (i+1) (by omega) (by rw [hu];exact he)
    · exact jh (i+1) (by omega) (by rw [hu];exact he)

theorem Face.representative (A : Face G d f a l) (hg : Girth G)
    (h32 : ¬cycleGraph 32 ⊑ G) (all : ∀ i, Verified test d 21 [i]) :
    ∃ m f' b, Orbit d l m ∧ Face G d f' b m ∧ ∃ z, test (letters m) z = true := by
  obtain ⟨m,C,M⟩ := choose_minimum (G:=G) (d:=d) (base:=l) (l:=l)
    ⟨.start,f,a,A⟩ 22 le_rfl
  obtain ⟨f',b,B⟩ := C.2
  refine ⟨m,f',b,C.1,B,?_⟩
  by_contra! np
  exact no_verified C M hg h32 np (all (m 0)) 0 rfl rfl

end TwentyTwo.Labels
