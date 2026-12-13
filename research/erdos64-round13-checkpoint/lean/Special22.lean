import Collide22
import G22Tiling
/-! A 64-cycle for a word whose maximal self-overlaps all have odd length.
A shortest collision is excluded by testing only the lengths 22 through 30.
The girth, parity and 32-cycle assumptions handle the other possibilities. -/
namespace TwentyTwo.Labels.Rare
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
  let u := run false w v k v b
  run false w u 16 u (b >>> (16*k))

theorem extraClosed (hi : Inverts false f) (hw : Closed f w)
    (hv : Closed f v) (z : ℕ) : Closed f (extra w v z) :=
  runClosed hi hw (runClosed hi hw hv _ hv _) _ (runClosed hi hw hv _ hv _) _

def seed : Word := [0,1,0,1,0,1,0,1,0,1,0,2,1,2,1,2,0,2,1,2,1,2]
def edge := run false seed seed 3 seed 99029703266817

def CheckRow (k bits packed : ℕ) : Prop :=
  ∀ i : Fin 64, Distinct false edge i.val k →
    bad false (extra seed ((edge.rotate i.val).take k)
      ((packed >>> (bits*i.val)) % (1 <<< bits))) = true

instance (k bits packed : ℕ) : Decidable (CheckRow k bits packed) := by
  unfold CheckRow Distinct
  infer_instance

set_option maxRecDepth 12288
set_option maxHeartbeats 15000000

theorem row22 : ∃ b v, CheckRow 22 b v :=
  ⟨32,0x21910000029100002291000003910000000000000491000000000000059100000611000026110000a1100000c1100000000000000590000009100000000000000000000000000001a1110001c1110001e11100020111000221110002411100026111000281110002a11100000111000000000000021100000000000000000000039100002391000004910000249100000000c010061000000000000000000000000000002491000000000001c4910001e4910002049100022491000000000002649100028491000000000000000000000511000005910000259100000691000026910000469100006691000008910000289100026211,by decide +kernel⟩
theorem row24 : ∃ b v, CheckRow 24 b v :=
  ⟨33,0x10c8800000a440000000000000391000000000000000000000000000000591a08803095044098480001c42000010210000000000000000000000000000000000000000000000000000000000000020111000110888000904440004c22200028111000150888000b04444b20932400000111000000000000000000000052200002291000001c8800008e440000092200000000000000000000000000000000000000000000000000000000000003c92200020491000112488000912440004c922000000000000000000000000000000000000000000000028880000944400008a22000065110000428880002944400018a220000e511,by decide +kernel⟩
theorem row26 : ∃ b v, CheckRow 26 b v :=
  ⟨33,0x22c8040900000000000000000000000000000000000000000000000000000002910000000000000000000000000000000000000000068040164ac2200c2561102612000070080000000000000102000000000000000000000000000003c22200000000000110888000904440004c22200028111000150888000b04440005c222000301110000b288800000000000003220000219100000148800008a440000072200000000000002488000092440000000000000000000000000000712440003c92200000000000112488000912440004c92200028491000000000000b124400000000000000000000000000000904400000a2200000591000012c88000116440000cb2200000791,by decide +kernel⟩
theorem row28 : ∃ b v, CheckRow 28 b v :=
  ⟨33,0xcb201024000000000000000000000000000068422000000000000000000000000000000000000000000000000000000000000000001c0100592c088030900000000000000000000000003288d0888000000000003c22200000000000000000000000000004c222000281112088728910444144882224a24411145122088b2890000000000000000000002091000000c88000086440000052200000000000001c8800008e464020092320102491000000000000712440003c92200020491000112488000000000004c922000284910000000000000000000000000000304910000000009246884800000000000000000000028880000164400004b2200000691,by decide +kernel⟩
theorem row30 : ∃ b v, CheckRow 30 b v :=
  ⟨49,0xd00842c80409800000000000000000006842200000000000000000001c10880000000e88440000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000520400444144e902002224a27481001114513a4080088b28980000000d044400000000000000000003811100000000000000000000082440000000003220000000000000000000001488000000008a440000000007220000000023910000124802490000000000000000049200b24000000020491000000011248800000009124400000004c922000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a22000000002511,by decide +kernel⟩

theorem solve (U : Uniform G false f) (x : V) (hg : Girth G)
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
end TwentyTwo.Labels.Rare
namespace TwentyTwo.Labels
open SimpleGraph
theorem Face.special {V : Type} {G : SimpleGraph V} {a : Ring V} {f : Letter → V → V} {l : Line}
    (A : Face G false f a l) (eq : letters l = Rare.seed) (hg : Girth G)
    (odd : ∀ m : ℕ, 1 ≤ m → ¬cycleGraph (2*m+1) ⊑ G) :
    cycleGraph 32 ⊑ G ∨ cycleGraph 64 ⊑ G := by
  have hw := A.closed
  rw [eq] at hw
  exact Rare.solve A.U (a 0) hg odd hw
end TwentyTwo.Labels
#print axioms TwentyTwo.Labels.Face.special
