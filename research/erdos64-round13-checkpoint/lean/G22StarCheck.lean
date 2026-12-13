import ContactCheck22
import G22Tiling

/-! A star certificate specifies the initial position, three ways to
read the seed relator around the outer faces, two overlap lengths, and
two gaps. The last overlap and last gap follow from their sums. -/
open SimpleGraph
open Fin.NatCast
namespace TwentyTwo.Labels
open TwentyTwo.Star

variable {V : Type} {G : SimpleGraph V} {A : Ring V} {d : Bool}
  {f : Letter → V → V} {l m : Line} {i : Index} {x : ℕ}

def attached (l m : Line) (i : Index) (x : ℕ) : Bool :=
  decide (0 < x ∧ x ≤ 11 ∧ m (-1) ≠ l (i-1) ∧ m x ≠ l (i+↑x)) &&
    sameString l m i x

lemma attached_sound (e : attached l m i x = true) : Attach l m i x := by
  obtain ⟨r,t⟩ := Bool.and_eq_true _ _ |>.mp e
  obtain ⟨h1,h2,h3,h4⟩ := of_decide_eq_true r
  exact ⟨h1,h2,h3,h4,fun j hj =>
    (of_decide_eq_true (List.all_eq_true.mp t j (List.mem_range.mpr hj))).symm⟩

def star (d : Bool) (l : Line) (i : Index) (a b c x y z g h k : ℕ) : Bool :=
  let m := orient d l a
  let n := orient d l b
  let o := orient d l c
  let j := i+↑(x+g)
  let r := j+↑(y+h)
  decide (0<g ∧ 0<h ∧ 0<k ∧ g+h+k=10 ∧ x+y+z=12) &&
    attached l m i x && attached l n j y && attached l o r z &&
    noHit d m n x y g && noHit d n o y z h && noHit d o m z x k

def inspectStar (d : Bool) (l : Line) (code : ℕ) : Bool :=
  let i := code % 22
  let a := code / 22 % 44
  let b := code / 968 % 44
  let c := code / 42592 % 44
  let x := code / 1874048 % 11 + 1
  let y := code / 20614528 % 11 + 1
  let g := code / 226759808 % 8 + 1
  let h := code / 1814078464 % 8 + 1
  star d l i a b c x y (12-x-y) g h (10-g-h)

variable [Fintype V] [DecidableRel G.Adj]

theorem Face.star (H : Face G d f A l) (hg : Girth G)
    (hd : ∀ v, G.degree v = 3) (odd : ∀ a : ℕ, 1 ≤ a → ¬cycleGraph (2*a+1) ⊑ G)
    (no32 : ¬cycleGraph 32 ⊑ G) {a b c y z g h k : ℕ}
    (ok : star d l i a b c x y z g h k = true) : cycleGraph 64 ⊑ G := by
  simp only [TwentyTwo.Labels.star,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨pg,ph,pk,gaps,width⟩,ea⟩,eb⟩,ec⟩,ab⟩,bc⟩,ca⟩ := ok
  obtain ⟨_,ha⟩ := H.rebase a
  obtain ⟨_,hb⟩ := H.rebase b
  obtain ⟨_,hc⟩ := H.rebase c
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

theorem Face.starCode (H : Face G d f A l) (hg : Girth G)
    (hd : ∀ v, G.degree v = 3) (odd : ∀ a : ℕ, 1 ≤ a → ¬cycleGraph (2*a+1) ⊑ G)
    (no32 : ¬cycleGraph 32 ⊑ G) {code : ℕ}
    (ok : inspectStar d l code = true) : cycleGraph 64 ⊑ G := by
  unfold inspectStar at ok
  exact H.star hg hd odd no32 ok

end TwentyTwo.Labels
#print axioms TwentyTwo.Labels.Face.starCode
