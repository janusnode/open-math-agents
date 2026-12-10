import OddMateFromFaces
/-! Small positive shared-vertex phase certificates. Actual matching phases
exist by the checked matching alternation theorem. A finite unique assignment
check identifies them with stored row data; no global mate table is assumed. -/
namespace OddContact
open SimpleGraph Function ThetaThreeMatching
open Fin.NatCast

abbrev PhaseConstraint (k : ℕ) := Fin k × Fin 12 × Fin k × Fin 12

def phaseNeighbor {U : Type*} (A : Fin 12 → U) (mu : Fin 2) (i : Fin 12) : U :=
  if i.val%2=mu.val then A (i+1) else A (i+11)

def SharedPhaseConstraint {U : Type*} {k : ℕ}
    (faces : Fin k → Fin 12 → U) (c : PhaseConstraint k) : Prop :=
  faces c.1 c.2.1=faces c.2.2.1 c.2.2.2

def phaseConstraintBool {U : Type*} [DecidableEq U] {k : ℕ}
    (faces : Fin k → Fin 12 → U) (c : PhaseConstraint k) (sigma : Fin k → Fin 2) : Bool :=
  decide (phaseNeighbor (faces c.1) (sigma c.1) c.2.1 =
    phaseNeighbor (faces c.2.2.1) (sigma c.2.2.1) c.2.2.2)

def phaseConstraintsBool {U : Type*} [DecidableEq U] {k : ℕ}
    (faces : Fin k → Fin 12 → U) (cs : List (PhaseConstraint k))
    (sigma : Fin k → Fin 2) : Bool := cs.all (fun c => phaseConstraintBool faces c sigma)

lemma exists_mate_phase {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hm : HasMate G) (hvt : ∀ x y, ∃ g : G ≃g G, g x=y)
    (hmin : ∀ v (q : G.Walk v v), q.IsCycle → 12≤q.length)
    (A : (cycleGraph 12).Copy G) :
    ∃ mu : Fin 2, ∀ i : Fin 12, mate hm (A i)=A (i+1) ↔ i.val%2=mu.val := by
  classical
  let mu : Fin 2 := if mate hm (A 0)=A 1 then 0 else 1
  have hzero : mate hm (A 0)=A 1 ↔ mu.val=0 := by
    by_cases h : mate hm (A 0)=A 1 <;> simp [mu,h]
  exact ⟨mu,mate_forward_phase hm hvt hmin A mu hzero⟩

lemma mate_eq_phase_neighbor {V : Type*} {G : SimpleGraph V}
    (hm : HasMate G) (hmin : ∀ v (q : G.Walk v v), q.IsCycle → 12≤q.length)
    (A : (cycleGraph 12).Copy G) (mu : Fin 2)
    (hphase : ∀ i : Fin 12, mate hm (A i)=A (i+1) ↔ i.val%2=mu.val) (i : Fin 12) :
    mate hm (A i)=phaseNeighbor A mu i := by
  by_cases hi : i.val%2=mu.val
  · simp only [phaseNeighbor,hi,ite_true]
    exact (hphase i).mpr hi
  · simp only [phaseNeighbor,hi,ite_false]
    rcases mate_on_cycle hm hmin A i with h | h
    · exact False.elim (hi ((hphase i).mp h))
    · exact h

/-- A finite unique compatible phase assignment is forced in every actual G
copy of the old model. The shared-position constraints are positive equalities. -/
theorem stored_phases_of_constraints {U V : Type*} [DecidableEq U] [Fintype V]
    {H : SimpleGraph U} {G : SimpleGraph V} {k : ℕ}
    (hm : HasMate G) (hvt : ∀ x y, ∃ g : G ≃g G, g x=y)
    (hmin : ∀ v (q : G.Walk v v), q.IsCycle → 12≤q.length)
    (f : H.Copy G) (A : Fin k → (cycleGraph 12).Copy H)
    (cs : List (PhaseConstraint k)) (stored : Fin k → Fin 2)
    (hshared : ∀ c∈cs, SharedPhaseConstraint (fun a i => A a i) c)
    (hunique : ∀ sigma : Fin k → Fin 2,
      phaseConstraintsBool (fun a i => A a i) cs sigma=true → sigma=stored) :
    (∀ a i, mate hm (f (A a i))=f (A a (i+1)) ↔ i.val%2=(stored a).val) ∧
    (∀ a i, mate hm (f (A a i))=f (phaseNeighbor (fun j => A a j) (stored a) i)) := by
  classical
  have hex : ∀ a : Fin k, ∃ mu : Fin 2,
      ∀ i : Fin 12, mate hm (f (A a i))=f (A a (i+1)) ↔ i.val%2=mu.val :=
    fun a => exists_mate_phase hm hvt hmin (f.comp (A a))
  choose sigma hsigma using hex
  have hpredict : ∀ a i, mate hm (f (A a i))=
      f (phaseNeighbor (fun j => A a j) (sigma a) i) := by
    intro a i
    have h := mate_eq_phase_neighbor hm hmin (f.comp (A a)) (sigma a) (hsigma a) i
    by_cases hi : i.val%2=(sigma a).val <;> simpa only [phaseNeighbor,hi,ite_true,ite_false,SimpleGraph.Copy.comp_apply] using h
  have hvalid : phaseConstraintsBool (fun a i => A a i) cs sigma=true := by
    apply List.all_eq_true.mpr
    intro c hc
    rcases c with ⟨a,i,b,j⟩
    change decide (phaseNeighbor (fun q => A a q) (sigma a) i =
      phaseNeighbor (fun q => A b q) (sigma b) j)=true
    apply decide_eq_true
    apply f.injective
    have hsame : A a i=A b j := hshared (a,i,b,j) hc
    calc
      f (phaseNeighbor (fun q => A a q) (sigma a) i) = mate hm (f (A a i)) := (hpredict a i).symm
      _ = mate hm (f (A b j)) := congrArg (mate hm) (congrArg f hsame)
      _ = f (phaseNeighbor (fun q => A b q) (sigma b) j) := hpredict b j
  have heq := hunique sigma hvalid
  rw [heq] at hsigma hpredict
  exact ⟨hsigma,hpredict⟩

#print axioms stored_phases_of_constraints
end OddContact
