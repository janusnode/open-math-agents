import TwinRigid
import TwinSix
import TwinClose
/-!
# Independent matching stabilizers with alternating shortest cycles

When every frame determines a face, six consecutive exterior neighbors
are disjoint unless the first and sixth meet exactly opposite the
central face. The two configurations give cycles of length 128 and 64.
When some frame has more than one completion, the triangle-free
intersection graph argument gives a cycle of length 128.
-/
open SimpleGraph Function
open Fin.NatCast
namespace Twenty.Twin
open Halo
variable {V : Type} {G : SimpleGraph V} {M : V → V} {a : Ring V}
variable [Fintype V] [DecidableRel G.Adj]

def firstSix (u : Fin 6) : Slot := ⟨u.val,by omega⟩

theorem rigid_case (S : Rules G M) (L : Rigid G M) (f : Face G M a) :
    cycleGraph 64 ⊑ G ∨ cycleGraph 128 ⊑ G := by
  choose D h using exterior S f
  by_cases e : Meets (D 0) (D 5)
  · obtain ⟨p,-,b⟩ := (h 0).contact S f (h 5) (by decide) e
    rw [(L.opposite S f (h 0) (h 5) (by decide) b).2] at b
    exact .inl (close64 S f (h 0) (h 5) (h 1) (h 2) b
      (L.apart S f (h 0) (h 1) (by decide) (by decide))
      (L.apart S f (h 0) (h 2) (by decide) (by decide))
      (L.apart S f (h 5) (h 1) (by decide) (by decide))
      (L.apart S f (h 5) (h 2) (by decide) (by decide))
      (L.apart S f (h 1) (h 2) (by decide) (by decide)))
  · right
    apply sixLeaves f firstSix (D ∘ firstSix) (fun _ => h _)
    intro u v ne m
    have n := (by decide : ∀ u v, u≠v → firstSix u ≠ firstSix v) u v ne
    obtain ⟨_,_,b⟩ := (h _).contact S f (h _) n m
    have z := (L.opposite S f (h _) (h _) n b).1
    rcases (by decide : ∀ u v, firstSix v-firstSix u=5 →
        u=0 ∧ v=5 ∨ u=5 ∧ v=0) u v z with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact e m
    · exact e m.symm

theorem independent_alternating (S : Ports.Action G M) (I : Ports.Independent G M)
    (alt : Alternates G M) (odd : ∀ m : ℕ, 1 ≤ m → ¬cycleGraph (2*m+1) ⊑ G)
    {a : Ring V} (g : Good G a) :
    cycleGraph 32 ⊑ G ∨ cycleGraph 64 ⊑ G ∨ cycleGraph 128 ⊑ G := by
  by_cases h : cycleGraph 32 ⊑ G
  · exact .inl h
  have R : Rules G M := ⟨S,I,alt,odd,h⟩
  have ex : ∃ b, Face G M b := by
    by_cases e : a 1=M (a 0)
    · exact ⟨_,g,e⟩
    · exact ⟨_,g.atIndex 1,show a 2=M (a 1) from
        Classical.byContradiction (fun u => e ((alt _ g 0).mpr u))⟩
  obtain ⟨b,f⟩ := ex
  by_cases k : Rigid G M
  · exact .inr (rigid_case R k f)
  · exact .inr (.inr (multiple R k f))

end Twenty.Twin
#print axioms Twenty.Twin.independent_alternating
