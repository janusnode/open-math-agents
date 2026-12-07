import InitialThetaTwoPatch
import FullTurnEnumeration

/-! The initial pendant label need not belong to either old face. It is
already covered by the forced root assignment, which suffices for exact
contact enumeration. No unknown cycle position is declared fresh. -/

namespace FullTurnCertificate
open SimpleGraph Function
open Fin.NatCast

def initialFaceFunctions : List (Fin 12 → Fin 22) := [initialA,initialB]

def initialRootAssignment (i : Fin 12) : Option (Fin 22) :=
  if i=0 then some 0 else if i=1 then some 1 else if i=2 then some 21
  else if i=11 then some 11 else none

theorem initial_faces_and_forced_cover :
    supportAfter (assignmentSupport initialRootAssignment) initialFaceFunctions=Finset.univ := by
  decide

/-- The normalized first actual C12 has one complete exact contact record
in the universal baseline enumeration, including the pendant old label21. -/
theorem initialThetaTwo_enumerated_extension {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v=3)
    (hmin : ∀ v (q : G.Walk v v), q.IsCycle → 12≤q.length)
    (htheta : DodecagonTheta.CleanTheta G 2)
    (h16 : ¬ cycleGraph 16 ⊑ G)
    (hn3 : ¬ DodecagonTheta.CleanTheta G 3)
    (hn5 : ¬ DodecagonTheta.CleanTheta G 5)
    (hcover : FullTurnCoverage G) :
    ∃ f : initialThetaTwoGraph.Copy G, ∃ E : (cycleGraph 12).Copy G,
      ∃ contact : Fin 12 → Option (Fin 22),
      ExactContacts f E contact ∧
      Fits contact (assignmentSupport initialRootAssignment) initialRootAssignment ∧
      (∀ A∈initialFaceFunctions, ∃ p : OverlapPattern,
        ∀ i j, contact i=some (A j) ↔ OverlapRel p i j) ∧
      (Finset.univ,contact)∈enumerateStates (fun _ => true)
        (assignmentSupport initialRootAssignment) initialRootAssignment initialFaceFunctions := by
  obtain ⟨f,E,h0,h1,h2,h11⟩ := initialThetaTwo_normalized G hdeg hmin htheta hcover
  obtain ⟨contact,hc⟩ := exists_exactContacts f.injective E
  have hfit : Fits contact (assignmentSupport initialRootAssignment) initialRootAssignment := by
    apply fits_of_extends (exactContacts_oldInjective E.injective hc)
    intro i u hi
    apply (hc i u).mpr
    fin_cases i <;> simp_all [initialRootAssignment]
  have hpattern (D : (cycleGraph 12).Copy initialThetaTwoGraph)
      (h21 : (21 : Fin 22)∉Set.range D) :
      ∃ p : OverlapPattern, ∀ i j, contact i=some (D j) ↔ OverlapRel p i j := by
    have hne : Set.range E≠Set.range (f.comp D) := by
      intro he
      have hm : E 2∈Set.range E := ⟨2,rfl⟩
      rw [h2,he] at hm
      obtain ⟨j,hj⟩ := hm
      exact h21 ⟨j,f.injective hj⟩
    exact exactContacts_overlapPattern (fun v => (hdeg v).le)
      hmin h16 hn3 hn5 f E hc D hne
  have hp : ∀ A∈initialFaceFunctions, ∃ p : OverlapPattern,
      ∀ i j, contact i=some (A j) ↔ OverlapRel p i j := by
    intro A hA
    simp [initialFaceFunctions] at hA
    rcases hA with rfl | rfl
    · exact hpattern initialA (by decide)
    · exact hpattern initialB (by decide)
  refine ⟨f,E,contact,hc,hfit,hp,?_⟩
  apply unpruned_enumeration_complete contact initialFaceFunctions ?_ hp
    (assignmentSupport initialRootAssignment) initialRootAssignment hfit initial_faces_and_forced_cover
  intro A hA
  simp [initialFaceFunctions] at hA
  rcases hA with rfl | rfl
  · exact initialA.injective
  · exact initialB.injective

#print axioms initial_faces_and_forced_cover
#print axioms initialThetaTwo_enumerated_extension
end FullTurnCertificate
