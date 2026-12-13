import ZigBond
open SimpleGraph Function
open Fin.NatCast
open scoped Classical
namespace TwentyTwo.Zig
variable {V : Type} {G : SimpleGraph V} {M : V → V} {a b : Ring V}

def evenDir (s : Bool) (i : ℕ) : Bool := if i%2=0 then s else !s
def sideSlot (s : Bool) : Slot := if s then 1 else 10

lemma sideSlot_pos (s : Bool) : 1 ≤ (sideSlot s).val :=
  (by decide : ∀ s, 1 ≤ (sideSlot s).val) s

structure Stream (G : SimpleGraph V) (M : V → V) (x : V)
    (f : ℕ → Ring V) (m : ℕ) (s : Bool) : Prop where
  pos : 1 ≤ m
  face : ∀ i, Face G M (f i)
  based : ∀ i, Based G x (f i)
  follows : ∀ i, Bond (f i) (f (i+1)) (gate (sideSlot (evenDir s i)))
  meet : Meets (f (m+1)) (f 0)
  far : ∀ i j, i+2 ≤ j → j ≤ i+m → ¬ Meets (f i) (f j)

variable [Fintype V] [DecidableRel G.Adj] (S : Rules G M)
include S

lemma exterior (f : Face G M a) (i : Slot) : ∃ b, Face G M b ∧ Bond a b (gate i) := by
  let c := atIndex a (pos i)
  have g : Face G M c := f.shift S i
  obtain ⟨b,hb,e0,e1,l,r⟩ := S.cross c g.good g.entry
  refine ⟨b,⟨hb,by rw [e0,e1,g.entry]⟩,strict f.good hb S.hg ?_ l r⟩
  intro z hz
  change z.val<2 at hz
  rcases (by decide : ∀ z : Pos, z.val<2 → z=0 ∨ z=1) z hz with rfl|rfl
  · exact e0.symm
  · exact e1.symm

lemma stream_exists (h : Face G M a) :
    ∃ f m s, Stream G M (a 0) f m s := by
  let A := {t : Ring V // Face G M t}
  have choices (i : ℕ) (b : A) :
      ∃ c : A, Bond b.val c.val (gate (sideSlot (evenDir true i))) := by
    obtain ⟨c,hc,bc⟩ := exterior S b.property (sideSlot (evenDir true i))
    exact ⟨⟨c,hc⟩,bc⟩
  choose next hnext using choices
  let F (i : ℕ) : Ring V := (Nat.rec (motive := fun _ => A) ⟨a,h⟩ next i).val
  have ok (i : ℕ) : Face G M (F i) := (Nat.rec (motive := fun _ => A) ⟨a,h⟩ next i).property
  have fol (i : ℕ) : Bond (F i) (F (i+1)) (gate (sideSlot (evenDir true i))) :=
    hnext i _
  have base (i : ℕ) : Based G (a 0) (F i) := by
    induction i with
    | zero => exact Based.root _ rfl
    | succ i ih => exact ih.neighbor (ok i).good (fol i).zero.symm
  let P (n : ℕ) := 2 ≤ n ∧ ∃ i, Meets (F i) (F (i+n))
  have hp : ∃ n, P n := by
    have ne := not_injective_infinite_finite (fun i : ℕ => F (2*i) 0)
    unfold Injective at ne
    push Not at ne
    obtain ⟨i,j,he,hij⟩ := ne
    have aux : ∀ s t : ℕ, s < t → F (2*s) 0 = F (2*t) 0 → ∃ n, P n := by
      intro s t h e
      refine ⟨2*t-2*s,by omega,2*s,_,⟨0,rfl⟩,0,?_⟩
      rw [show 2*s + (2*t-2*s) = 2*t by omega,e]
    rcases hij.lt_or_gt with h|h
    · exact aux i j h he
    · exact aux j i h he.symm
  obtain ⟨h2,i,x,hx,hx'⟩ := Nat.find_spec hp
  refine ⟨fun j => F (i+j), Nat.find hp-1,evenDir true i,by omega,
    fun j => ok (i+j),fun j => base (i+j),?_,⟨x,?_,hx⟩,?_⟩
  · intro j
    have e : evenDir (evenDir true i) j = evenDir true (i+j) := by
      unfold evenDir
      split_ifs <;> first | rfl | omega
    rw [e]
    exact fol (i+j)
  · rwa [show Nat.find hp - 1 + 1 = Nat.find hp by omega]
  · rintro j k hj hk ⟨y,hy,hy'⟩
    apply Nat.find_min hp (m := k-j) (by omega)
    refine ⟨by omega,i+j,y,hy,?_⟩
    rw [show i+j+(k-j) = i+k by omega]
    exact hy'

end TwentyTwo.Zig
