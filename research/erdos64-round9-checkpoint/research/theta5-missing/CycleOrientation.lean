import ThetaFiveMissingMatching

/-! Checked orientation used by every row packet: K0=center,K1=mate(center),
K11=other neighbor. The support-incidence choice theorem produces E in the
reverse orientation E0=mate,E1=center,E2=other. -/
namespace ThetaFiveMissing.Orientation
open SimpleGraph ThetaThreeMatching
open Fin.NatCast

def centerFirst {V : Type*} {G : SimpleGraph V} (E : (cycleGraph 12).Copy G) :
    (cycleGraph 12).Copy G := DodecagonTheta.reparam E 1 true

@[simp] theorem centerFirst_zero {V : Type*} {G : SimpleGraph V}
    (E : (cycleGraph 12).Copy G) : centerFirst E 0 = E 1 := rfl

@[simp] theorem centerFirst_one {V : Type*} {G : SimpleGraph V}
    (E : (cycleGraph 12).Copy G) : centerFirst E 1 = E 0 := by
  change E (DodecagonTheta.reindex 1 true 1) = E 0
  simp [DodecagonTheta.reindex]

@[simp] theorem centerFirst_eleven {V : Type*} {G : SimpleGraph V}
    (E : (cycleGraph 12).Copy G) : centerFirst E 11 = E 2 := rfl

theorem range_centerFirst {V : Type*} {G : SimpleGraph V}
    (E : (cycleGraph 12).Copy G) : Set.range (centerFirst E) = Set.range E :=
  DodecagonTheta.range_reparam E 1 true

theorem matching_centerFirst {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hm : HasMate G) (hvt : ∀ x y, ∃ g : G ≃g G, g x = y)
    (E : (cycleGraph 12).Copy G) (hE : mate hm (E 0) = E 1) :
    mate hm (centerFirst E 0) = centerFirst E 1 := by
  simp only [centerFirst_zero,centerFirst_one]
  have h := mate_involution hm hvt (E 0)
  rwa [hE] at h

#print axioms range_centerFirst
#print axioms matching_centerFirst
end ThetaFiveMissing.Orientation
