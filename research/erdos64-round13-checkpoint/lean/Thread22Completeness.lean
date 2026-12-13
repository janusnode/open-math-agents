import Thread22Scan
/-! Exhaustiveness of the list of nonalternating matching patterns.
A cycle is read from some matching edge. Its next matching edge is at
distance 2, 3, 4, 6 or 7, and distances 6 and 7 cannot both occur.
Every rotated or reversed copy of a word is still realizable. -/
open SimpleGraph
open Fin.NatCast
namespace TwentyTwo.Thread
open Ports.Run
variable {V : Type} {G : SimpleGraph V} {M : V → V} {a : Ring V} {w p n : ℕ}

def Checked := ∀ e, scan e 11 0 0 = true

lemma straightAlternation (g : Glyph M a 1398101) :
    ∀ i, Mark M a i ↔ ¬ Mark M a (i+1) := by
  intro i
  rw [g.edge,g.edge]
  exact (by decide +kernel : ∀ i, letter 1398101 i = true ↔ ¬letter 1398101 (i+1) = true) i

variable [Fintype V] [DecidableRel G.Adj]
variable (S : Setting G M) (H : Hits G M) (check : Checked)
include S H check

lemma findListed (g : Good G a) (z : Mark M a 0) : ∃ p, Glyph M a p ∧ listed p=true := by
  have ban : ∃ e, Prohibit G M e := by
    by_cases u : Has G M 7
    · exact ⟨false,separate S u⟩
    exact ⟨true,u⟩
  obtain ⟨e,no⟩ := ban
  have h : Prefix M a 0 0 := ⟨z,by simp⟩
  exact cover_aux S H g z no h (by decide) (by decide) (check e)

lemma canonCover (hw : Live G M w) :
    Live G M (canonical w) ∧ (canonical w ∈ representatives ∨ canonical w = 1398101) := by
  refine ⟨canonical_is_live S hw,?_⟩
  obtain ⟨a,g,h⟩ := hw
  obtain ⟨r,m⟩ := H a g
  obtain ⟨p,k,u⟩ := findListed S H check (g.atIndex r) (by simpa [rotMark] using m)
  rw [← canonical_shift w r,canonical_congr ((h.rotate r).unique k)]
  unfold listed at u
  dsimp only at u
  split at u
  · rename_i eq
    exact Or.inr eq
  · exact Or.inl (found u)

lemma fullCover (n : ¬Zig.Alternates G M) : ∃ w ∈ representatives, Live G M w := by
  by_contra no
  apply n
  intro a g i
  obtain ⟨r,m⟩ := H a g
  obtain ⟨p,k,u⟩ := findListed S H check (g.atIndex r) (by simpa [rotMark] using m)
  unfold listed at u
  dsimp only at u
  split at u
  · rw [decide_eq_true_eq] at u
    subst p
    have v := straightAlternation k (i-r)
    rw [rotMark,rotMark,sub_add_cancel,show i-r+1+r=i+1 by abel] at v
    simpa only [Mark,(by decide : ∀ s : Pos, s+1+1=s+2) i] using v
  · exact (no ⟨canonical p,found u,canonical_is_live S ⟨_,g.atIndex r,k⟩⟩).elim

end TwentyTwo.Thread
