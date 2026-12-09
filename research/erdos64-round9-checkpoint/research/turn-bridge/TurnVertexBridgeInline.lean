import Mathlib

/-! Standalone inline dependencies, reused verbatim from the checked Janus
round6/round8 source except for the namespace.  They provide cycle reversal
and the three-neighbor enumeration; no new normalization is proved here. -/
namespace R9TurnReuse
namespace DodecagonTheta
open SimpleGraph
open Fin.NatCast
def reindex (i : Fin 12) (flip : Bool) (j : Fin 12) : Fin 12 :=
  if flip then i - j else i + j
private lemma reindex_inj : ∀ i flip, Function.Injective (reindex i flip) := by decide
private lemma reindex_surj : ∀ i flip, Function.Surjective (reindex i flip) := by decide
private lemma reindex_adj : ∀ i flip j k,
    (cycleGraph 12).Adj j k → (cycleGraph 12).Adj (reindex i flip j) (reindex i flip k) := by decide
def reparam {V : Type*} {G : SimpleGraph V} (c : (cycleGraph 12).Copy G)
    (i : Fin 12) (flip : Bool) : (cycleGraph 12).Copy G := {
  toHom := {
    toFun := fun j => c (reindex i flip j)
    map_rel' := fun {_ _} h => c.toHom.map_rel' (reindex_adj i flip _ _ h)
  }
  injective' := c.injective.comp (reindex_inj i flip)
}
end DodecagonTheta
namespace ThetaTwoCoverage
open SimpleGraph
theorem neighborFinset_of_three {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v = 3) (v p q r : V)
    (hp : G.Adj v p) (hq : G.Adj v q) (hr : G.Adj v r)
    (hpq : p≠q) (hpr : p≠r) (hqr : q≠r) :
    G.neighborFinset v = {p,q,r} := by
  classical
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact (G.mem_neighborFinset _ _).mpr hp
    · exact (G.mem_neighborFinset _ _).mpr hq
    · exact (G.mem_neighborFinset _ _).mpr hr
  · have hc : ({p,q,r} : Finset V).card=3 := by simp [hpq,hpr,hqr]
    rw [hc]
    exact (hdeg v).le
end ThetaTwoCoverage
namespace FullTurnCertificate
open SimpleGraph
def FullTurnCoverage {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ x v y, G.Adj x v → G.Adj v y → x≠y →
    ∃ E : (cycleGraph 12).Copy G, E 0=x ∧ E 1=v ∧ E 2=y
end FullTurnCertificate
end R9TurnReuse

/-!
Actual C12 turns at a single cubic vertex force full ordered coverage in a
vertex-transitive graph.  Reuses the checked Janus round6/round8 cycle
reparametrization and cubic-neighbor enumeration; no girth or theta hypothesis
is used.  A support-membership assertion alone is deliberately not used here.
-/
namespace TurnVertexBridge
open SimpleGraph Function R9TurnReuse.FullTurnCertificate
open Fin.NatCast

def CoversTurn {U : Type*} (H : SimpleGraph U) (p v q : U) : Prop :=
  ∃ C : (cycleGraph 12).Copy H, C 0 = p ∧ C 1 = v ∧ C 2 = q

def FullAt {V : Type*} (G : SimpleGraph V) (v : V) : Prop :=
  ∀ p q, G.Adj v p → G.Adj v q → p ≠ q → CoversTurn G p v q

theorem coversTurn_reverse {U : Type*} {H : SimpleGraph U} {p v q : U}
    (h : CoversTurn H p v q) : CoversTurn H q v p := by
  obtain ⟨C,h0,h1,h2⟩ := h
  refine ⟨R9TurnReuse.DodecagonTheta.reparam C 2 true,?_,?_,?_⟩
  · change C (R9TurnReuse.DodecagonTheta.reindex 2 true 0) = q
    exact (by simpa [R9TurnReuse.DodecagonTheta.reindex] using h2)
  · change C (R9TurnReuse.DodecagonTheta.reindex 2 true 1) = v
    exact (by simpa [R9TurnReuse.DodecagonTheta.reindex] using h1)
  · change C (R9TurnReuse.DodecagonTheta.reindex 2 true 2) = p
    exact (by simpa [R9TurnReuse.DodecagonTheta.reindex] using h0)

theorem coversTurn_map {U V : Type*} {H : SimpleGraph U} {G : SimpleGraph V}
    (f : H.Copy G) {p v q : U} (h : CoversTurn H p v q) :
    CoversTurn G (f p) (f v) (f q) := by
  obtain ⟨C,h0,h1,h2⟩ := h
  exact ⟨f.comp C,congrArg f h0,congrArg f h1,congrArg f h2⟩

/-- Vertex transitivity alone propagates actual ordered turns from one vertex. -/
theorem fullTurnCoverage_of_fullAt {V : Type*} {G : SimpleGraph V} {v : V}
    (hvt : ∀ x y, ∃ g : G ≃g G, g x = y) (h : FullAt G v) :
    FullTurnCoverage G := by
  intro p w q hp hq hpq
  obtain ⟨g,hg⟩ := hvt v w
  have hp' : G.Adj v (g.symm p) := by
    have hh := g.symm.toHom.map_rel' hp.symm
    change G.Adj (g.symm w) (g.symm p) at hh
    simpa only [←hg,g.symm_apply_apply] using hh
  have hq' : G.Adj v (g.symm q) := by
    have hh := g.symm.toHom.map_rel' hq
    change G.Adj (g.symm w) (g.symm q) at hh
    simpa only [←hg,g.symm_apply_apply] using hh
  have hpq' : g.symm p ≠ g.symm q := fun he => hpq (g.symm.injective he)
  have hh := coversTurn_map g.toCopy (h _ _ hp' hq' hpq')
  change CoversTurn G (g (g.symm p)) (g v) (g (g.symm q)) at hh
  simpa only [CoversTurn,g.apply_symm_apply,hg] using hh

/-- A small patch certificate stores three actual C12 copies, not just a
Python assertion about supports.  The cycle coordinates certify all edges. -/
structure ThreeTurnWitness {U : Type*} (H : SimpleGraph U) where
  center : U
  p : U
  q : U
  r : U
  pq : (cycleGraph 12).Copy H
  pr : (cycleGraph 12).Copy H
  qr : (cycleGraph 12).Copy H
  pq0 : pq 0 = p
  pq1 : pq 1 = center
  pq2 : pq 2 = q
  pr0 : pr 0 = p
  pr1 : pr 1 = center
  pr2 : pr 2 = r
  qr0 : qr 0 = q
  qr1 : qr 1 = center
  qr2 : qr 2 = r

theorem fullAt_of_three_turns {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v = 3) {v p q r : V}
    (hpq : CoversTurn G p v q) (hpr : CoversTurn G p v r)
    (hqr : CoversTurn G q v r) : FullAt G v := by
  classical
  obtain ⟨A,hA0,hA1,hA2⟩ := hpq
  obtain ⟨B,hB0,hB1,hB2⟩ := hpr
  obtain ⟨C,hC0,hC1,hC2⟩ := hqr
  have hp : G.Adj v p := by
    rw [←hA1,←hA0]; exact A.toHom.map_rel' (by decide)
  have hq : G.Adj v q := by
    rw [←hA1,←hA2]; exact A.toHom.map_rel' (by decide)
  have hr : G.Adj v r := by
    rw [←hB1,←hB2]; exact B.toHom.map_rel' (by decide)
  have hpq' : p ≠ q := by
    rw [←hA0,←hA2]; exact fun he => (by decide : (0 : Fin 12) ≠ 2) (A.injective he)
  have hpr' : p ≠ r := by
    rw [←hB0,←hB2]; exact fun he => (by decide : (0 : Fin 12) ≠ 2) (B.injective he)
  have hqr' : q ≠ r := by
    rw [←hC0,←hC2]; exact fun he => (by decide : (0 : Fin 12) ≠ 2) (C.injective he)
  have hN := R9TurnReuse.ThetaTwoCoverage.neighborFinset_of_three hdeg v p q r hp hq hr hpq' hpr' hqr'
  have hPQ : CoversTurn G p v q := ⟨A,hA0,hA1,hA2⟩
  have hPR : CoversTurn G p v r := ⟨B,hB0,hB1,hB2⟩
  have hQR : CoversTurn G q v r := ⟨C,hC0,hC1,hC2⟩
  intro x y hx hy hxy
  have hx' : x = p ∨ x = q ∨ x = r := by
    have hh := (G.mem_neighborFinset v x).mpr hx
    rw [hN] at hh
    simpa only [Finset.mem_insert,Finset.mem_singleton] using hh
  have hy' : y = p ∨ y = q ∨ y = r := by
    have hh := (G.mem_neighborFinset v y).mpr hy
    rw [hN] at hh
    simpa only [Finset.mem_insert,Finset.mem_singleton] using hh
  rcases hx' with rfl | rfl | rfl <;> rcases hy' with rfl | rfl | rfl
  · exact False.elim (hxy rfl)
  · exact hPQ
  · exact hPR
  · exact coversTurn_reverse hPQ
  · exact False.elim (hxy rfl)
  · exact hQR
  · exact coversTurn_reverse hPR
  · exact coversTurn_reverse hQR
  · exact False.elim (hxy rfl)

/-- The faithful finite-patch interface: any actual copy of the witness patch
in a cubic vertex-transitive graph forces full ordered C12 coverage. -/
theorem ThreeTurnWitness.full_coverage {U V : Type*} [Fintype V]
    {H : SimpleGraph U} {G : SimpleGraph V} [DecidableRel G.Adj]
    (T : ThreeTurnWitness H) (f : H.Copy G)
    (hdeg : ∀ v, G.degree v = 3)
    (hvt : ∀ x y, ∃ g : G ≃g G, g x = y) : FullTurnCoverage G := by
  apply fullTurnCoverage_of_fullAt hvt (v := f T.center)
  apply fullAt_of_three_turns hdeg
  · exact coversTurn_map f ⟨T.pq,T.pq0,T.pq1,T.pq2⟩
  · exact coversTurn_map f ⟨T.pr,T.pr0,T.pr1,T.pr2⟩
  · exact coversTurn_map f ⟨T.qr,T.qr0,T.qr1,T.qr2⟩

theorem ThreeTurnWitness.not_copy_of_missing {U V : Type*} [Fintype V]
    {H : SimpleGraph U} {G : SimpleGraph V} [DecidableRel G.Adj]
    (T : ThreeTurnWitness H) (hdeg : ∀ v, G.degree v = 3)
    (hvt : ∀ x y, ∃ g : G ≃g G, g x = y)
    (hmissing : ¬FullTurnCoverage G) : ¬Nonempty (H.Copy G) := by
  rintro ⟨f⟩
  exact hmissing (T.full_coverage f hdeg hvt)

#print axioms fullTurnCoverage_of_fullAt
#print axioms fullAt_of_three_turns
#print axioms ThreeTurnWitness.full_coverage
#print axioms ThreeTurnWitness.not_copy_of_missing
end TurnVertexBridge

namespace R9TurnReuse.FullTurnCertificate
open SimpleGraph Function
open Fin.NatCast
def copyOfNext {U : Type*} {n : ℕ} (H : SimpleGraph U) (v : Fin (n+2) → U)
    (hinj : Injective v) (hnext : ∀ i, H.Adj (v i) (v (i+1))) :
    (cycleGraph (n+2)).Copy H where
  toHom := {
    toFun := v
    map_rel' := by
      intro i j hij
      rw [cycleGraph_adj] at hij
      rcases hij with hij | hij
      · have heq : i=j+1 := (sub_eq_iff_eq_add').mp hij
        rw [heq]
        exact (hnext j).symm
      · have heq : j=i+1 := (sub_eq_iff_eq_add').mp hij
        rw [heq]
        exact hnext i
  }
  injective' := hinj
def natEdgeGraph (n : ℕ) (es : List (ℕ × ℕ)) : SimpleGraph (Fin n) :=
  SimpleGraph.fromRel (fun u v => (u.val,v.val) ∈ es)
instance (n : ℕ) (es : List (ℕ × ℕ)) : DecidableRel (natEdgeGraph n es).Adj := by
  unfold natEdgeGraph
  infer_instance
end R9TurnReuse.FullTurnCertificate

/-! Rigid subdivided K4 certificate. Literal graph and three actual C12 copies
from the theta5-missing scout. All injection and edge facts below are checked
by Lean kernel evaluation (`decide`), not Python correctness claims. -/
namespace TurnVertexBridge.RigidK4
open SimpleGraph R9TurnReuse.FullTurnCertificate
open Fin.NatCast

def edges : List (ℕ × ℕ) := [(0,2),(0,4),(0,13),(1,3),(1,7),(1,8),(2,12),(2,18),(3,17),(3,21),(4,5),(5,6),(6,7),(8,9),(9,10),(10,11),(11,12),(13,14),(14,15),(15,16),(16,17),(18,19),(19,20),(20,21)]
def graph : SimpleGraph (Fin 22) := natEdgeGraph 22 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance

def pqLabels : Fin 12 → Fin 22 := ![2,0,4,5,6,7,1,8,9,10,11,12]
def pq : (cycleGraph 12).Copy graph :=
  copyOfNext (n := 10) graph pqLabels (by decide) (by decide)

def prLabels : Fin 12 → Fin 22 := ![2,0,13,14,15,16,17,3,21,20,19,18]
def pr : (cycleGraph 12).Copy graph :=
  copyOfNext (n := 10) graph prLabels (by decide) (by decide)

def qrLabels : Fin 12 → Fin 22 := ![4,0,13,14,15,16,17,3,1,7,6,5]
def qr : (cycleGraph 12).Copy graph :=
  copyOfNext (n := 10) graph qrLabels (by decide) (by decide)

def witness : ThreeTurnWitness graph where
  center := 0
  p := 2
  q := 4
  r := 13
  pq := pq
  pr := pr
  qr := qr
  pq0 := rfl
  pq1 := rfl
  pq2 := rfl
  pr0 := rfl
  pr1 := rfl
  pr2 := rfl
  qr0 := rfl
  qr1 := rfl
  qr2 := rfl

theorem full_coverage {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (f : graph.Copy G)
    (hdeg : ∀ v, G.degree v = 3)
    (hvt : ∀ x y, ∃ g : G ≃g G, g x = y) : FullTurnCoverage G :=
  witness.full_coverage f hdeg hvt

theorem rejected_when_missing {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v = 3)
    (hvt : ∀ x y, ∃ g : G ≃g G, g x = y)
    (hmissing : ¬FullTurnCoverage G) : ¬Nonempty (graph.Copy G) :=
  witness.not_copy_of_missing hdeg hvt hmissing

#print axioms witness
#print axioms full_coverage
#print axioms rejected_when_missing
end TurnVertexBridge.RigidK4
