import Thread22Return
import Thread22Cases
open SimpleGraph Function
open Fin.NatCast
namespace TwentyTwo.Thread
open Ports.Run
open Zig (Meets evenDir)
variable {V : Type} {G : SimpleGraph V} {M : V → V}
variable {T : ℕ → Choice} {avoid : Bool} {f : ℕ → Ring V} {w : ℕ → Word}
variable {m : ℕ} {a b : Ring V} {L : Layout}

namespace Return
variable (R : Return G M T avoid f w L.m)
include R

lemma array (h : Closing (left f) (right f L.m) L.C) :
    ArrayRing G L (frame f L.C) := by
  constructor
  · intro i
    by_cases e : i=0
    · subst i;exact R.left_good.atIndex _
    simp only [frame,if_neg e,turned]
    split
    · exact R.good _
    · exact (R.good _).rev
  · intro i hi
    by_cases endpt : i=L.m+1
    · subst i
      simpa [Layout.next,Layout.dist,Layout.aligned,Layout.width,frame,Closing,right] using h
    by_cases first : i=0
    · subst i
      have eq : atIndex (atIndex (left f) ↑L.C.x) ↑(22-L.C.x:ℕ)=left f := by
        have bound : L.C.x ≤ 22 := by have := L.good;unfold Corner.okay at this;omega
        funext j
        simp only [atIndex,add_assoc,← Nat.cast_add,Nat.sub_add_cancel bound,show (↑(22:ℕ):Pos)=0 by decide,add_zero]
      have s : Direct (left f) (turned 1 (f 1)) 1 := R.step 0
      simpa [Layout.next,Layout.dist,Layout.aligned,Layout.width,frame,orient,eq] using s
    have k := (R.step i).rotate i
    simpa [Layout.next,Layout.dist,Layout.aligned,Layout.width,frame,first,endpt,orient] using k
  · intro i j hi _ hj
    unfold Meets
    rw [frame_range,frame_range]
    exact R.far i j hi hj

lemma ink [Fintype V] [DecidableRel G.Adj] (S : Setting G M) :
    Ink M L (frame f L.C) w := by
  constructor
  · exact ((R.glyph 0).rotate 2).rotate _
  · intro i hi _
    simp only [frame,if_neg (by omega : i≠0),turned,evenDir]
    by_cases even : i%2=0
    · simpa [even] using (R.glyph i 1)
    have b := ((R.glyph i).rev S).edge 21
    rw [reindex,pack_at] at b
    simp only [even,↓reduceIte]
    exact b
  · have eq : Mark M (f L.m) 2 ↔ (w (L.m+1)).testBit 0 := by
      change _ ↔ letter (w (L.m+1)) 0
      rw [← (R.glyph _).edge 0]
      have ⟨e0,e1⟩ := (R.step L.m).beginning
      change (f L.m 3=M (f L.m 2)) ↔ (f (L.m+1) 1=M (f (L.m+1) 0))
      rw [e0,e1]
      exact ⟨S.flip_match,S.flip_match⟩
    simp only [frame,if_neg L.hm.ne',turned,evenDir]
    by_cases even : L.m%2=0
    · simpa [even] using eq
    simp only [even,↓reduceIte]
    exact (show Mark M (rev (f L.m)) 20 ↔ Mark M (f L.m) 2 from
      ⟨S.flip_match,S.flip_match⟩).trans eq
  · exact right_code S (R.glyph (L.m+1)) L.m

end Return

structure Window (G : SimpleGraph V) (M : V → V) (avoid : Bool)
    (m : ℕ) (C : Corner) (a b mid : Word) : Prop where
  shape : C.okay
  member : C ∈ candidates m
  guard : avoid → ¬ C.antipode m
  hit : C.compatible m a b
  valid : ruled G M m C a b mid

lemma Return.window [Fintype V] [DecidableRel G.Adj] (S : Setting G M)
    (R : Return G M T avoid f w m)
    (odd : ∀ n : ℕ, 1 ≤ n → ¬cycleGraph (2*n+1) ⊑ G) (no : ¬ Zig.Power G) :
    ∃ C, Window G M avoid m C (w 0) (w (m+1)) (Middle w m) := by
  obtain ⟨C,o,h⟩ := R.closure S
  let K : Layout := ⟨m,C,R.pos,o⟩
  have H : Painted G M K (frame f C) w :=
    ⟨Return.array (L:=K) R h,Return.ink (L:=K) R S⟩
  exact ⟨C,o,all_cases R.pos o (H.clear S.hg odd no),R.not_anti h,
    Closing.compatible S h R.left_good R.right_good ((R.glyph 0).rotate 2)
      (right_code S (R.glyph _) m),H.transfer S.inv S.hg⟩

lemma middle_main (H : Schedule G M T avoid) (i m : ℕ)
    (v : ∀ j, (T (i+j)).accept (w j)) :
    Middle w m = Middle (fun j => (T (i+j)).main) m := by
  have eq (j : ℕ) : (w j).testBit 1=(T (i+j)).main.testBit 1 := by
    rcases v j with u|u
    · rw [u]
    · rw [u,H.middle]
  unfold Middle
  simp only [eq]

lemma Schedule.window [Fintype V] [DecidableRel G.Adj] (S : Setting G M)
    (H : Schedule G M T avoid) (odd : ∀ n : ℕ, 1 ≤ n → ¬cycleGraph (2*n+1) ⊑ G)
    (no : ¬ Zig.Power G) :
    ∃ i m C a b, (T i).accept a ∧ (T (i+m+1)).accept b ∧
      Window G M avoid m C a b (Middle (fun j => (T (i+j)).main) m) := by
  obtain ⟨f,w,F⟩ := H.build S
  obtain ⟨i,m,R⟩ := F.first
  obtain ⟨C,k⟩ := R.window S odd no
  rw [middle_main H i _ R.allowed] at k
  exact ⟨i,m,C,_,_,R.allowed 0,R.allowed (m+1),k⟩

end TwentyTwo.Thread
