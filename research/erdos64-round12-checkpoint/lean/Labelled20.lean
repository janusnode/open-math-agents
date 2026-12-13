import Leaf0X0
import Leaf0X6
import Leaf0X12
import Leaf0X18
import Leaf0X24
import Leaf0X30
import Leaf0X36
import Leaf0X42
import Leaf0X48
import Leaf0X54
import Leaf0X60
import Leaf0X66
import Leaf0X72
import Leaf1X0
import Leaf1X6
import Leaf1X12
import Leaf1X18
import Leaf1X24
import Leaf1X30
import Leaf1X36
import Leaf1X42
import Leaf1X48
import Leaf1X54
import Canopy67
import Canopy75
import Canopy122
import Canopy134
import G20Elimination
/-!
# The case of three invariant directed labels
All uneliminated words are covered by the short or the long certificates.
-/
open SimpleGraph
namespace Twenty.Labels.Garland

private def Covered (d : Bool) (ws : List Word) : Prop :=
  ∀ w ∈ ws, Done d w ∨ Extended d w

private theorem transfer {d : Bool} {ws : List Word} (h : All d ws)
    (i n : ℕ) : Covered d ((ws.drop i).take n) := by
  intro w mem
  exact .inl (h _ (List.mem_of_mem_drop (List.mem_of_mem_take mem)))

private theorem single {d : Bool} {w : Word} (h : Extended d w) : Covered d [w] := by
  intro v hv
  rw [List.mem_singleton.mp hv]
  exact .inr h

private theorem add {d : Bool} {xs ys : List Word}
    (a : Covered d xs) (b : Covered d ys) : Covered d (xs++ys) := by
  intro w h
  exact (List.mem_append.mp h).elim (a w) (b w)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem coverage (d : Bool) : Covered d (survivors d) := by
  cases d
  · exact (add (transfer allLeaf0X0 0 6)
      (add (transfer allLeaf0X6 0 6)
      (add (transfer allLeaf0X12 0 6)
      (add (transfer allLeaf0X18 0 6)
      (add (transfer allLeaf0X24 0 6)
      (add (transfer allLeaf0X30 0 6)
      (add (transfer allLeaf0X36 0 6)
      (add (transfer allLeaf0X42 0 6)
      (add (transfer allLeaf0X48 0 6)
      (add (transfer allLeaf0X54 0 6)
      (add (transfer allLeaf0X60 0 6)
      (add (transfer allLeaf0X66 0 1)
      (add (single checkTree67)
      (add (transfer allLeaf0X66 1 5)
      (transfer allLeaf0X72 0 2)))))))))))))))
  · exact (add (single checkTree75)
      (add (transfer allLeaf1X0 0 6)
      (add (transfer allLeaf1X6 0 6)
      (add (transfer allLeaf1X12 0 6)
      (add (transfer allLeaf1X18 0 6)
      (add (transfer allLeaf1X24 0 6)
      (add (transfer allLeaf1X30 0 6)
      (add (transfer allLeaf1X36 0 6)
      (add (transfer allLeaf1X42 0 4)
      (add (single checkTree122)
      (add (transfer allLeaf1X42 4 2)
      (add (transfer allLeaf1X48 0 6)
      (add (transfer allLeaf1X54 0 3)
      (add (single checkTree134)
      (transfer allLeaf1X54 3 3)))))))))))))))

theorem rigid {V : Type} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    (L : Ports.Labelled G) (hd : ∀ x, G.degree x=3) (hg : Girth G)
    (odd : ∀ m : ℕ, 1 ≤ m → ¬cycleGraph (2*m+1) ⊑ G)
    (C : (cycleGraph 20).Copy G)
    (no : ∀ k : ℕ, 2 ≤ k → ¬cycleGraph (2^k) ⊑ G) : Tiling G := by
  rcases Ports.labelled_cases L hd hg (no 5 (by decide)) C with h|⟨d,f,w,U,mem,hw⟩
  · exact h
  rcases coverage d w mem with h|h
  · exact (h.false_of_noPower U (C 0) hg odd no hw).elim
  · exact extended U (C 0) hg hd odd no h hw

end Twenty.Labels.Garland
#print axioms Twenty.Labels.Garland.rigid
