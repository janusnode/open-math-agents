import Collide22
import G22Tiling
/-! A 64-cycle for a square word with two inverse labels.
A shortest collision is excluded by testing only the lengths 22 through 30.
The girth, parity and 32-cycle assumptions handle the other possibilities. -/
namespace TwentyTwo.Labels.RarePair
open SimpleGraph

def move (d : Bool) (w v u : Word) (z : ℕ) : Word :=
  let a := if z%2=0 then w else v
  let b := if z/2%2=0 then a else inverse d a
  norm d (u.rotate (z/512) ++ b.rotate (z/8%64))

def run (d : Bool) (w v : Word) : ℕ → Word → ℕ → Word
  | 0, u, _ => u
  | f+1,u,z => if z=0 then u else
      run d w v f (move d w v u (z%65536-1)) (z/65536)

variable {V : Type} {G : SimpleGraph V} {d : Bool} {f : Letter → V → V}
variable {w v u : Word}

theorem runClosed (hi : Inverts d f) (hw : Closed f w) (hv : Closed f v)
    (k : ℕ) (hu : Closed f u) (z : ℕ) : Closed f (run d w v k u z) := by
  induction k generalizing u z with
  | zero => exact hu
  | succ k ih =>
    rw [run]
    split
    · exact hu
    apply ih
    unfold move
    apply Closed.norm hi
    apply Closed.append (hu.rotate hi _)
    apply Closed.rotate hi
    split
    · split <;> assumption
    · apply Closed.inverse hi
      split <;> assumption


def extra (w v : Word) (code : ℕ) : Word :=
  let k := code%16
  let b := code/16
  let u := run true w v k v b
  run true w u 16 u (b >>> (16*k))

theorem extraClosed (hi : Inverts true f) (hw : Closed f w)
    (hv : Closed f v) (z : ℕ) : Closed f (extra w v z) :=
  runClosed hi hw (runClosed hi hw hv _ hv _) _ (runClosed hi hw hv _ hv _) _

def seed : Word := [0,1,0,1,1,0,1,0,2,2,2,0,1,0,1,1,0,1,0,2,2,2]
def edge := run true seed seed 3 seed 26642458679867

def CheckRow (k bits packed : ℕ) : Prop :=
  ∀ i : Fin 64, Distinct true edge i.val k →
    bad true (extra seed ((edge.rotate i.val).take k)
      ((packed >>> (bits*i.val)) % (1 <<< bits))) = true

instance (k bits packed : ℕ) : Decidable (CheckRow k bits packed) := by
  unfold CheckRow Distinct
  infer_instance

set_option maxRecDepth 12288
set_option maxHeartbeats 15000000

theorem row22 : ∃ b v, CheckRow 22 b v :=
  ⟨18,0x790460411890464411000028411a9044239110e446391000000000000018031680c5c031780c60031880c40000980c68031a80c40000000000131006c421b100ac40000000000000000000000804c62131000026131a04c40000082c40000000018211688440000000020211888440000000000000a88440211088444211188440000012440000000000000690440000,by decide +kernel⟩
theorem row24 : ∃ b v, CheckRow 24 b v :=
  ⟨32,0x20411000224110002441100026411000000000002a4110002c4110002e4110000041100000491000024910000000064b0009264b020920001c0310001e03100020031000220310002403100026031000280310002a0310002c03100000000000044b100000000000001310000213100000000853002b2853022b200000000000000000000000000000000000000000000000000000000000000000000000000000000000020b1000040b1000060b10001c2110001e2110002021100022211000242110002621100000000000000000002c2110002e211000002110000221100000311000000000000000000000491000024910000449100000000,by decide +kernel⟩
theorem row26 : ∃ b v, CheckRow 26 b v :=
  ⟨32,0x204110002241100024411000264110000000000000000000000000002e411000304110003241100000411000004910000000084b0001284b000920000000000000000000220310002403100026031000280310002a0310002c0310002e0310000000000000000000121310001413100016131000181310001a131a53002b2a53022b20000000000000000a7424131a742613100000000a092a132a092c132000000000000000000018211a0900132a0902132a0904132a0906132000222110002421100026211000282110002a2110002c2110002e211000302110003221100002191000000000000031100000000000004110000241100004411,by decide +kernel⟩
theorem row28 : ∃ b v, CheckRow 28 b v :=
  ⟨50,0x20e401248000000000000000000008904400000002441100000000990440000000284110000000000000000000000000000000000000000000003041100000000c904400000003441100000000d904400000000000000000000000000000000000000000000000000000000000000000000000000000000002403100000000980c400000002803100000000a80c400000002c03100000000b80c400000003003100000000c80c40000000000000000182c504c800000000003100000000080c400000000013100000000084c40000000041310000314c00ac80000c53022b20000314c10ac80000c53062b2ca883024a04c400000000000089243024b04c80000213142120000084c588480000213182120000084c6884800000001c21100003024004c80000c09001b20000000088844000000024211000000009884400000002821100000000a884400000002c21100000000b884400000003021100000000c8844000000034211000000000000000000000609100000000000000000000000000000000000e44000083900412,by decide +kernel⟩
theorem row30 : ∃ b v, CheckRow 30 b v :=
  ⟨34,0x99044000284110000a90440002c411000000000000304110000c9044000344110000d90440000000000000000000000000312c01248c4b02492000000000c4b00092000000000000000000000a80c40002c031000000000000000000000c80c40003403100000000000038031180c604c8000025310000114c4e5300132394c084c8e5304132394c184cb03326132c0cca04c80000000000000000000000000d84c5884b613182120000688440001c21100007884400020211000000000e09001b2000098844000282110000a88440002c2110000b8844000302110000c8844000342110000d88440003821100000000000000000000000a4400000000,by decide +kernel⟩

theorem solve (U : Uniform G true f) (x : V) (hg : Girth G)
    (odd : ∀ m : ℕ, 1 ≤ m → ¬cycleGraph (2*m+1) ⊑ G) (hw : Closed f seed) :
    cycleGraph 32 ⊑ G ∨ cycleGraph 64 ⊑ G := by
  by_cases h : cycleGraph 32 ⊑ G
  · exact .inl h
  right
  apply U.certify x hg odd h (show Closed f edge from runClosed U.inv hw hw 3 hw _)
    (by decide +kernel) (by decide +kernel)
  intro i k hk hi he hs ne hit
  have ok : ∃ b v, CheckRow k b v := by
    rcases (show k=22 ∨ k=24 ∨ k=26 ∨ k=28 ∨ k=30 by omega) with rfl|rfl|rfl|rfl|rfl
    · exact row22
    · exact row24
    · exact row26
    · exact row28
    · exact row30
  obtain ⟨b,v,t⟩ := ok
  exact no_bad U.inj U.adj U.inv hg h x (extraClosed U.inv hw hit _) (t i ne)
end TwentyTwo.Labels.RarePair
namespace TwentyTwo.Labels
open SimpleGraph
theorem Face.specialPair {V : Type} {G : SimpleGraph V} {a : Ring V} {f : Letter → V → V} {l : Line}
    (A : Face G true f a l) (eq : letters l = RarePair.seed) (hg : Girth G)
    (odd : ∀ m : ℕ, 1 ≤ m → ¬cycleGraph (2*m+1) ⊑ G) :
    cycleGraph 32 ⊑ G ∨ cycleGraph 64 ⊑ G := by
  have hw := A.closed
  rw [eq] at hw
  exact RarePair.solve A.U (a 0) hg odd hw
end TwentyTwo.Labels
#print axioms TwentyTwo.Labels.Face.specialPair
