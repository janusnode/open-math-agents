import Garland
open SimpleGraph
namespace Twenty.Labels.Garland

def Done (d : Bool) (w : Word) := ∃ B, Table d w B ∧ (B.size=64 ∨ B.size=128)

theorem Done.false_of_noPower {V : Type} {G : SimpleGraph V} {d : Bool} {f : Letter → V → V}
    {w : Word} (h : Done d w) (U : Uniform G d f) (x : V) (hg : Girth G)
    (odd : ∀ m : ℕ, 1 ≤ m → ¬cycleGraph (2*m+1) ⊑ G)
    (no : ∀ k : ℕ, 2 ≤ k → ¬cycleGraph (2^k) ⊑ G)
    (hw : Closed f w) : False := by
  obtain ⟨B,ht,hs⟩ := h
  have h32 : ¬ cycleGraph 32 ⊑ G := no 5 (by decide)
  have hc := close U x hg odd h32 hw ht (by omega)
  rcases hs with h64|h128
  · rw [h64] at hc
    exact no 6 (by decide) hc
  · rw [h128] at hc
    exact no 7 (by decide) hc

def All (d : Bool) (ws : List Word) := ∀ w ∈ ws, Done d w

theorem cons {d : Bool} {w : Word} {ws : List Word} (a : Done d w)
    (b : All d ws) : All d (w::ws) := by
  intro v h
  rcases List.mem_cons.mp h with h|h
  · exact h.symm ▸ a
  · exact b v h

theorem nil (d : Bool) : All d [] := fun _ h => (List.not_mem_nil h).elim

end Twenty.Labels.Garland
