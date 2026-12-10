import OddPhaseConstraints
/-! Injective label transport for positive finite matching-phase certificates.
The concrete certificates can be checked using natural labels and then applied
to Fin n graph copies without assuming a global mate table. -/
namespace OddContact
open SimpleGraph Function ThetaThreeMatching

lemma phaseNeighbor_map {U W : Type*} (label : U → W)
    (A : Fin 12 → U) (mu : Fin 2) (i : Fin 12) :
    phaseNeighbor (fun j => label (A j)) mu i=label (phaseNeighbor A mu i) := by
  unfold phaseNeighbor
  split <;> rfl

lemma phaseConstraintBool_map {U W : Type*} [DecidableEq U] [DecidableEq W]
    (label : U → W) (hinj : Injective label) {k : ℕ}
    (faces : Fin k → Fin 12 → U) (c : PhaseConstraint k) (sigma : Fin k → Fin 2) :
    phaseConstraintBool (fun a i => label (faces a i)) c sigma=
      phaseConstraintBool faces c sigma := by
  simp only [phaseConstraintBool,phaseNeighbor_map,hinj.eq_iff]

lemma phaseConstraintsBool_map {U W : Type*} [DecidableEq U] [DecidableEq W]
    (label : U → W) (hinj : Injective label) {k : ℕ}
    (faces : Fin k → Fin 12 → U) (cs : List (PhaseConstraint k)) (sigma : Fin k → Fin 2) :
    phaseConstraintsBool (fun a i => label (faces a i)) cs sigma=
      phaseConstraintsBool faces cs sigma := by
  simp only [phaseConstraintsBool,phaseConstraintBool_map label hinj]

/-- Kernel-checked unique phases of injective labels force the actual matching
phase in every actual graph copy. The label binding is explicit in the inputs. -/
theorem stored_phases_of_label_constraints {U W V : Type*}
    [DecidableEq U] [DecidableEq W] [Fintype V]
    {H : SimpleGraph U} {G : SimpleGraph V} {k : ℕ}
    (hm : HasMate G) (hvt : ∀ x y, ∃ g : G ≃g G, g x=y)
    (hmin : ∀ v (q : G.Walk v v), q.IsCycle → 12≤q.length)
    (f : H.Copy G) (A : Fin k → (cycleGraph 12).Copy H)
    (label : U → W) (hinj : Injective label)
    (cs : List (PhaseConstraint k)) (stored : Fin k → Fin 2)
    (hshared : ∀ c∈cs, SharedPhaseConstraint (fun a i => label (A a i)) c)
    (hunique : ∀ sigma : Fin k → Fin 2,
      phaseConstraintsBool (fun a i => label (A a i)) cs sigma=true → sigma=stored) :
    (∀ a i, mate hm (f (A a i))=f (A a (i+1)) ↔ i.val%2=(stored a).val) ∧
    (∀ a i, mate hm (f (A a i))=f (phaseNeighbor (fun j => A a j) (stored a) i)) := by
  apply stored_phases_of_constraints hm hvt hmin f A cs stored
  · intro c hc
    apply hinj
    exact hshared c hc
  · intro sigma hs
    apply hunique sigma
    rw [phaseConstraintsBool_map label hinj]
    exact hs

#print axioms stored_phases_of_label_constraints
end OddContact
