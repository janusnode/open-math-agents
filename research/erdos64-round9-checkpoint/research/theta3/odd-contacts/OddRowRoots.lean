import OddGraphEnumeration
/-! Exact root support for center0/mate1/other11 contact streams. The unused
third neighbor is recorded as absent even when it is off all stored faces. -/
namespace OddContact
open SimpleGraph Function

def rowRootAssignment {U : Type*} (center anchor other : U) (i : Fin 12) : Option U :=
  if i=0 then some center else if i=1 then some anchor else if i=11 then some other else none

def rowRootSupport {U : Type*} [Fintype U] [DecidableEq U]
    (center anchor other unused : U) : Finset U :=
  insert unused (assignmentSupport (rowRootAssignment center anchor other))

theorem rowRoot_forced {U V : Type*} {f : U → V} {E : Fin 12 → V}
    (center anchor other : U) (h0 : E 0=f center) (h1 : E 1=f anchor) (h11 : E 11=f other) :
    ∀ i u, rowRootAssignment center anchor other i=some u → E i=f u := by
  intro i u hi
  by_cases hi0 : i=0
  · subst i
    simp only [rowRootAssignment,ite_true,Option.some.injEq] at hi
    subst u
    exact h0
  by_cases hi1 : i=1
  · subst i
    simp only [rowRootAssignment,show (1 : Fin 12)≠0 from by decide,ite_false,ite_true,
      Option.some.injEq] at hi
    subst u
    exact h1
  by_cases hi11 : i=11
  · subst i
    simp only [rowRootAssignment,show (11 : Fin 12)≠0 from by decide,
      show (11 : Fin 12)≠1 from by decide,ite_false,ite_true,Option.some.injEq] at hi
    subst u
    exact h11
  simp only [rowRootAssignment,hi0,hi1,hi11,ite_false] at hi
  cases hi

/-- Exact support for the three used root positions and the unused old third
neighbor. No unused neighbor is silently removed or assumed globally fresh. -/
theorem rowRoot_exact {U V : Type*} [Fintype U] [DecidableEq U]
    {H : SimpleGraph U} {G : SimpleGraph V}
    (hmin : ∀ v (q : G.Walk v v), q.IsCycle → 12≤q.length)
    (f : H.Copy G) (E : (cycleGraph 12).Copy G)
    (center anchor other unused : U)
    (h0 : E 0=f center) (h1 : E 1=f anchor) (h11 : E 11=f other)
    (hadj : H.Adj center unused) (hna : unused≠anchor) (hno : unused≠other) :
    RootExact f E (rowRootSupport center anchor other unused)
      (rowRootAssignment center anchor other) := by
  have habsent : f unused∉Set.range E := by
    apply unused_neighbor_not_on_cycle hmin E 0 (f unused)
    · rw [h0]
      exact f.toHom.map_rel' hadj
    · change f unused≠E 1
      rw [h1]
      exact fun h => hna (f.injective h)
    · change f unused≠E 11
      rw [h11]
      exact fun h => hno (f.injective h)
  exact (rootExact_of_forced E.injective (rowRootAssignment center anchor other)
    (rowRoot_forced center anchor other h0 h1 h11)).insert_absent unused habsent

#print axioms rowRoot_exact
end OddContact
