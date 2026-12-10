import OldOrFresh
import GraphRealization

namespace OldOrFresh.DegreeTwoCase
open SimpleGraph OddContact
open Fin.NatCast

def seedEdges : List (ℕ × ℕ) := [(0,2),(0,4),(0,13),(1,9),(1,10),(1,16),(2,12),(2,18),(3,15),(3,17),(3,23),(4,5),(5,6),(6,7),(7,8),(8,9),(10,11),(10,29),(11,12),(13,14),(14,15),(15,24),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23),(24,25),(25,26),(26,27),(27,28),(28,29)]
def seedGraph : SimpleGraph (Fin 30) := natEdgeGraph 30 seedEdges
def oldEdges (c : Fin 30) : List (ℕ × ℕ) := seedEdges++[(4,c.val)]
def oldGraph (c : Fin 30) : SimpleGraph (Fin 30) := natEdgeGraph 30 (oldEdges c)
def freshGraph : SimpleGraph (Fin 31) := natEdgeGraph 31 (seedEdges++[(4,30)])
instance : DecidableRel seedGraph.Adj := by unfold seedGraph; infer_instance
instance (c : Fin 30) : DecidableRel (oldGraph c).Adj := by unfold oldGraph; infer_instance
instance : DecidableRel freshGraph.Adj := by unfold freshGraph; infer_instance

def oldWitness : Fin 30 → RejectionWitness := ![(.shortCycle []),(.degreeFour 1 [4,9,10,16]),(.degreeFour 2 [0,4,12,18]),(.degreeFour 3 [4,15,17,23]),(.shortCycle []),(.shortCycle []),(.shortCycle [0,2,12,11,10,1,9,8,7,6,4]),(.shortCycle [0,2,12,11,10,1,9,8,7,4]),(.shortCycle [0,2,12,11,10,1,9,8,4]),(.shortCycle [0,2,12,11,10,1,9,4]),(.degreeFour 10 [1,4,11,29]),(.shortCycle [0,2,12,11,4]),(.shortCycle [0,2,12,4]),(.oddCycle [0,2,12,11,10,1,9,8,7,6,5,4,13]),(.shortCycle [0,4,14,13]),(.degreeFour 15 [3,4,14,24]),(.shortCycle [0,2,12,11,10,1,16,4]),(.oddCycle [0,2,12,11,10,1,9,8,7,6,5,4,17,3,15,14,13]),(.cycle16 [0,2,12,11,10,1,16,17,3,23,22,21,20,19,18,4]),(.oddCycle [0,2,12,11,10,1,9,8,7,6,5,4,19,20,21,22,23,3,15,14,13]),(.shortCycle [0,2,18,19,20,4]),(.oddCycle [0,2,12,11,10,1,9,8,7,6,5,4,21,22,23,3,15,14,13]),(.cycle16 [0,2,12,11,10,29,28,27,26,25,24,15,3,23,22,4]),(.oddCycle [0,2,12,11,10,1,9,8,7,6,5,4,23,3,15,14,13]),(.cycle16 [0,2,12,11,10,1,9,8,7,6,5,4,24,15,14,13]),(.oddCycle [0,2,12,11,10,1,9,8,7,6,5,4,25,24,15,14,13]),(.shortCycle [0,2,12,11,10,29,28,27,26,4]),(.oddCycle [0,2,12,11,10,1,9,8,7,6,5,4,27,26,25,24,15,14,13]),(.cycle16 [0,2,12,11,10,1,16,17,3,15,24,25,26,27,28,4]),(.oddCycle [0,2,12,11,10,1,9,8,7,6,5,4,29,28,27,26,25,24,15,14,13])]

theorem old_edges_bounded : ∀ c : Fin 30, c ≠ 4 →
    ∀ e ∈ oldEdges c, e.1 < 30 ∧ e.2 < 30 ∧ e.1 ≠ e.2 := by decide

theorem all_old_witnesses_valid : ∀ c : Fin 30, c ≠ 4 → c ≠ 0 → c ≠ 5 →
    WitnessValid (oldEdges c) (oldWitness c) := by decide

theorem source_bounds : ∀ e ∈ seedEdges, e.1 < 30 ∧ e.2 < 30 := by decide

theorem root_neighbors : seedGraph.neighborFinset 4 = {0,5} := by decide

theorem no_old_copies {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (avoid : AvoidsBadWitnesses G)
    (c : Fin 30) (hc : c ≠ 4) (h0 : c ≠ 0) (h5 : c ≠ 5) :
    ¬Nonempty ((oldGraph c).Copy G) := by
  rintro ⟨f⟩
  let R := realizationOfCopy (by decide : 0 < 30) (oldEdges c) (old_edges_bounded c hc) f
  exact false_of_valid_witness R.labels R.injective R.adjacent avoid (all_old_witnesses_valid c hc h0 h5)

theorem fresh_star_of_seed_copy {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hdeg : ∀ v, G.degree v = 3) (avoid : AvoidsBadWitnesses G)
    (f : seedGraph.Copy G) : Nonempty (freshGraph.Copy G) := by
  rcases old_or_fresh_extension hdeg seedEdges source_bounds f (4 : Fin 30) (0 : Fin 30) (5 : Fin 30)
    (by decide) (by decide) (by decide) with ⟨c,hc,h0,h5,hcopy⟩ | hcopy
  · exact False.elim (no_old_copies G avoid c hc h0 h5 hcopy)
  · exact hcopy

#print axioms all_old_witnesses_valid
#print axioms no_old_copies
#print axioms fresh_star_of_seed_copy
end OldOrFresh.DegreeTwoCase
