import OldOrFresh
import OddRowRoots

namespace OldOrFresh
open SimpleGraph Function OddContact
open Fin.NatCast

theorem other_port_cases {U V : Type*} [Fintype V]
    {H : SimpleGraph U} {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v = 3) (f : H.Copy G)
    (E : (cycleGraph 12).Copy G) (center anchor p q : U)
    (ha : H.Adj center anchor) (hp : H.Adj center p) (hq : H.Adj center q)
    (hap : anchor ≠ p) (haq : anchor ≠ q) (hpq : p ≠ q)
    (h0 : E 0 = f center) (h1 : E 1 = f anchor) :
    E 11 = f p ∨ E 11 = f q := by
  classical
  have hN := ThetaTwoCoverage.neighborFinset_of_three hdeg (f center) (f anchor) (f p) (f q)
    (f.toHom.map_rel' ha) (f.toHom.map_rel' hp) (f.toHom.map_rel' hq)
    (fun h => hap (f.injective h)) (fun h => haq (f.injective h)) (fun h => hpq (f.injective h))
  have hadj : G.Adj (f center) (E 11) := by
    rw [←h0]
    exact E.toHom.map_rel' (by decide)
  have hh := (G.mem_neighborFinset _ _).mpr hadj
  rw [hN] at hh
  simp only [Finset.mem_insert,Finset.mem_singleton] at hh
  rcases hh with h | h | h
  · exact False.elim ((by decide : (11 : Fin 12) ≠ 1) (E.injective (h.trans h1.symm)))
  · exact Or.inl h
  · exact Or.inr h

/-- A new C12 may use either nonmatching old neighbor. Each case records the
other neighbor as absent; selecting just one row would not be complete. -/
theorem both_root_cases_cover {U V : Type*} [Fintype U] [DecidableEq U] [Fintype V]
    {H : SimpleGraph U} {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v = 3)
    (hmin : ∀ v (r : G.Walk v v), r.IsCycle → 12 ≤ r.length)
    (f : H.Copy G) (E : (cycleGraph 12).Copy G) (center anchor p q : U)
    (ha : H.Adj center anchor) (hp : H.Adj center p) (hq : H.Adj center q)
    (hap : anchor ≠ p) (haq : anchor ≠ q) (hpq : p ≠ q)
    (h0 : E 0 = f center) (h1 : E 1 = f anchor) :
    (E 11 = f p ∧ RootExact f E (rowRootSupport center anchor p q)
      (rowRootAssignment center anchor p)) ∨
    (E 11 = f q ∧ RootExact f E (rowRootSupport center anchor q p)
      (rowRootAssignment center anchor q)) := by
  rcases other_port_cases hdeg f E center anchor p q ha hp hq hap haq hpq h0 h1 with h | h
  · exact Or.inl ⟨h,rowRoot_exact hmin f E center anchor p q h0 h1 h hq haq.symm hpq.symm⟩
  · exact Or.inr ⟨h,rowRoot_exact hmin f E center anchor q p h0 h1 h hp hap.symm hpq⟩

#print axioms other_port_cases
#print axioms both_root_cases_cover
end OldOrFresh
