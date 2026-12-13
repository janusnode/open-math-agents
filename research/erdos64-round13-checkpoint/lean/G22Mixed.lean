import G22StarCheck

/-! A second 22-cycle with the same ambient labelling can provide some
of the three outer faces. This computes precisely the same perimeter
test as for a single seed. -/
open SimpleGraph
open Fin.NatCast
namespace TwentyTwo.Labels
open TwentyTwo.Star

variable {V : Type} {G : SimpleGraph V} {A B : Ring V} {d : Bool}
  {f : Letter → V → V} {l v : Line} {i : Index} {x : ℕ}

def selectLine (d : Bool) (l v : Line) (a : ℕ) : Line :=
  if a < 44 then orient d l a else orient d v (a-44)

lemma Face.selectLine (H : Face G d f A l) (K : Face G d f B v) (a : ℕ) :
    ∃ C, Face G d f C (selectLine d l v a) := by
  unfold TwentyTwo.Labels.selectLine
  split
  · exact H.rebase a
  · exact K.rebase (a-44)

def mixedStar (d : Bool) (l v : Line) (i : Index) (a b c x y z g h k : ℕ) : Bool :=
  let m := selectLine d l v a
  let n := selectLine d l v b
  let o := selectLine d l v c
  let j := i+↑(x+g)
  let r := j+↑(y+h)
  decide (0<g ∧ 0<h ∧ 0<k ∧ g+h+k=10 ∧ x+y+z=12) &&
    attached l m i x && attached l n j y && attached l o r z &&
    noHit d m n x y g && noHit d n o y z h && noHit d o m z x k

def inspectMixed (d : Bool) (l v : Line) (code : ℕ) : Bool :=
  let i := code % 22
  let a := code / 22 % 88
  let b := code / 1936 % 88
  let c := code / 170368 % 88
  let x := code / 14992384 % 11 + 1
  let y := code / 164916224 % 11 + 1
  let g := code / 1814078464 % 8 + 1
  let h := code / 14512627712 % 8 + 1
  mixedStar d l v i a b c x y (12-x-y) g h (10-g-h)

variable [Fintype V] [DecidableRel G.Adj]

theorem Face.mixedStar (H : Face G d f A l) (K : Face G d f B v) (hg : Girth G)
    (hd : ∀ v, G.degree v = 3) (odd : ∀ a : ℕ, 1 ≤ a → ¬cycleGraph (2*a+1) ⊑ G)
    (no32 : ¬cycleGraph 32 ⊑ G) {a b c y z g h k : ℕ}
    (ok : mixedStar d l v i a b c x y z g h k = true) : cycleGraph 64 ⊑ G := by
  simp only [TwentyTwo.Labels.mixedStar,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨pg,ph,pk,gaps,width⟩,ea⟩,eb⟩,ec⟩,ab⟩,bc⟩,ca⟩ := ok
  obtain ⟨_,ha⟩ := H.selectLine K a
  obtain ⟨_,hb⟩ := H.selectLine K b
  obtain ⟨_,hc⟩ := H.selectLine K c
  obtain ⟨B,M,P⟩ := H.petal ha (attached_sound ea)
  obtain ⟨C,N,Q⟩ := H.petal hb (attached_sound eb)
  obtain ⟨D,O,R⟩ := H.petal hc (attached_sound ec)
  have close : i = i+↑(x+g)+↑(y+h)+↑(z+k) := by
    rw [add_assoc,add_assoc,← Nat.cast_add,← Nat.cast_add,
      show x+g+(y+h+(z+k))=22 by omega]
    simp
  have sep1 := M.no_meeting N P Q hg hd odd no32 (g:=g) rfl (by omega) ab
  have sep2 := N.no_meeting O Q R hg hd odd no32 (g:=h) rfl (by omega) bc
  have sep3 := O.no_meeting M R P hg hd odd no32 close (by omega) ca
  exact star64 hg P Q R (d:=g) (e:=h) rfl rfl width gaps sep1
    (fun r s e => sep3 s r e.symm) sep2

theorem Face.mixedStarCode (H : Face G d f A l) (K : Face G d f B v) (hg : Girth G)
    (hd : ∀ v, G.degree v = 3) (odd : ∀ a : ℕ, 1 ≤ a → ¬cycleGraph (2*a+1) ⊑ G)
    (no32 : ¬cycleGraph 32 ⊑ G) {code : ℕ}
    (ok : inspectMixed d l v code = true) : cycleGraph 64 ⊑ G := by
  unfold inspectMixed at ok
  exact H.mixedStar K hg hd odd no32 ok

end TwentyTwo.Labels
#print axioms TwentyTwo.Labels.Face.mixedStarCode
