import ZigStream
open SimpleGraph Function
open Fin.NatCast
namespace TwentyTwo.Zig
variable {V : Type} {G : SimpleGraph V} {M : V → V}
variable {f : ℕ → Ring V} {z : V} {s : Bool} {m : ℕ}

/-- A ring of m+2 alternating faces. The closing contact has w+1 slots.
In the first and last face, x and y respectively count the slots from
the beginning of the incoming contact to the beginning of the outgoing
one. The m intervening faces alternate steps of +1 and -1. -/
structure Layout where
  m : ℕ
  s : Bool
  w : Fin 6
  x : Slot
  y : Slot
  pos : 1 ≤ m
  left : w.val < x.val
  right : 1 ≤ y.val ∧ y.val+w.val ≤ 10

namespace Layout

def next (L : Layout) (i : ℕ) := if i=L.m+1 then 0 else i+1
def width (L : Layout) (i : ℕ) : Fin 6 := if i=0 then L.w else 0
def dist (L : Layout) (i : ℕ) : Slot :=
  if i=0 then L.x else if i=L.m+1 then L.y else sideSlot (evenDir L.s i)
def pin (L : Layout) (i : ℕ) : Pin := ⟨L.dist i,0,L.width (L.next i)⟩

lemma at_zero (L : Layout) : L.pin 0 = gate L.x := by simp [pin,width,dist,next,gate]
lemma at_last (L : Layout) : L.pin (L.m+1) = ⟨L.y,0,L.w⟩ := by simp [pin,width,dist,next]
lemma at_mid (L : Layout) {i : ℕ} (hi : 0 < i) (hj : i ≤ L.m) :
    L.pin i = gate (sideSlot (evenDir L.s i)) := by
  simp [pin,width,dist,next,gate,hi.ne',show i≠L.m+1 by omega]

lemma sep (L : Layout) (i : ℕ) :
    (L.width i).val < (L.dist i).val ∧
      (L.dist i).val + (L.width (L.next i)).val ≤ 10 := by
  by_cases h : i=0
  · subst i
    simpa [width,dist,next] using And.intro L.left (show L.x.val ≤ 10 by omega)
  by_cases e : i=L.m+1
  · subst i
    simp [width,dist,next]
    exact L.right
  simp only [width,dist,next,if_neg h,if_neg e,if_neg (Nat.succ_ne_zero i),Fin.val_zero]
  have := sideSlot_pos (evenDir L.s i)
  omega

end Layout

structure Necklace (G : SimpleGraph V) (M : V → V) (L : Layout) (f : ℕ → Ring V) : Prop where
  face : ∀ i, Face G M (f i)
  link : ∀ i, i ≤ L.m+1 → Bond (f i) (f (L.next i)) (L.pin i)
  far : ∀ i j, i+2 ≤ j → j ≤ L.m+1 → j ≤ i+L.m → ¬ Meets (f i) (f j)

lemma Stream.corner (H : Stream G M z f m s) {u : V} :
    u ∈ Set.range (f 0) → u ∈ Set.range (f (m+1)) →
      u ∉ Set.range (f 1) ∧ u ∉ Set.range (f m) := by
  intro h0 hlast
  by_cases e : m=1
  · subst m
    suffices t : u ∉ Set.range (f 1) from ⟨t,t⟩
    obtain ⟨i,hi⟩ := h0
    obtain ⟨j,hj⟩ := hlast
    rintro ⟨k,hk⟩
    have a := ((H.follows 0).sym (H.face 1).good.inj).only k i (hk.trans hi.symm)
    have b := (H.follows 1).only k j (hk.trans hj.symm)
    change (k-(0:Pos)).val < 2 at a
    rw [sub_zero] at a
    exact (by decide : ∀ d : Bool, ∀ v : Pos, v.val<2 →
      ¬ (v-Zig.pos (sideSlot d)).val < 2) (evenDir s 1) k a b
  have := H.pos
  exact ⟨fun u1 => H.far 1 (m+1) (by omega) (by omega) ⟨u,u1,hlast⟩,
    fun um => H.far 0 m (by omega) (by omega) ⟨u,h0,um⟩⟩

lemma Stream.boundary (H : Stream G M z f m s) :
    f 0 (Zig.pos (sideSlot (evenDir s 0))) ∉ Set.range (f (m+1)) ∧
      f (m+1) 0 ∉ Set.range (f 0) := by
  constructor
  · exact fun h => (H.corner ⟨_,rfl⟩ h).1 ⟨0,(H.follows 0).zero.symm⟩
  · exact fun h => (H.corner h ⟨_,rfl⟩).2 ⟨_,(H.follows m).zero⟩

lemma Stream.ends (H : Stream G M z f m s) {p : Pin}
    (b : Bond (f (m+1)) (f 0) p) :
    p.w.val < (sideSlot (evenDir s 0) - p.s).val ∧
      1 ≤ p.r.val ∧ p.r.val + p.w.val ≤ 10 := by
  have h := H.boundary
  constructor
  · by_contra! hx
    let u := sideSlot (evenDir s 0)
    apply h.1
    have lo : (Zig.pos (u-p.s)).val < p.size := by
      rw [pos_val]
      unfold Pin.size Pin.width
      change (u-p.s).val ≤ _ at hx
      omega
    have e := b.eq _ lo
    rw [pos_sub,sub_add_cancel] at e
    exact ⟨_,e⟩
  have hn : ¬ (0-Zig.pos p.r).val < p.size := by
    intro lo
    apply h.2
    have e := b.eq _ lo
    rw [sub_add_cancel] at e
    exact ⟨_,e.symm⟩
  exact (by decide : ∀ r : Slot, ∀ w : Fin 6,
    ¬ (0-Zig.pos r).val < 2*(w.val+1) → 1 ≤ r.val ∧ r.val+w.val ≤ 10) p.r p.w hn

lemma necklace_exists [Fintype V] [DecidableRel G.Adj] (S : Rules G M)
    {a : Ring V} (h : Face G M a) : ∃ L f, Necklace G M L f := by
  obtain ⟨f,m,s,H⟩ := stream_exists S h
  obtain ⟨p,b⟩ := existsBond S (H.face (m+1)) (H.face 0) (H.based (m+1)) (H.based 0)
    (fun sub => H.boundary.2 (sub ⟨0,rfl⟩)) H.meet
  have t := H.ends b
  let L : Layout :=
    ⟨m,s,p.w,sideSlot (evenDir s 0)-p.s,p.r,H.pos,t.1,t.2⟩
  let r (i : ℕ) : Slot := if i=0 then p.s else 0
  refine ⟨L, fun i => atIndex (f i) (pos (r i)),fun i => (H.face i).shift S _,?_,?_⟩
  · intro i hi
    by_cases e : i=L.m+1
    · subst i
      rw [L.at_last,show L.next (L.m+1)=0 by simp [Layout.next]]
      have k := b.shift (r (m+1)) (r 0)
      simp only [r,Nat.succ_ne_zero,↓reduceIte,sub_zero,sub_self] at k
      exact k
    rw [show L.next i=i+1 from if_neg e]
    have k := (H.follows i).shift (r i) (r (i+1))
    by_cases u : i=0
    · subst i
      rw [L.at_zero]
      simpa [r,gate,L] using k
    rw [L.at_mid (by omega) (by omega)]
    simpa [r,u,gate,L] using k
  · intro i j h1 _ h2
    unfold Meets
    rw [ZigRoute.rot_range,ZigRoute.rot_range]
    exact H.far i j h1 h2

end TwentyTwo.Zig
