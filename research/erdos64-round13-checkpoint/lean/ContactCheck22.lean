import ContactBounds22
import Contact22
import G22PetalLabel

/-! A finite contact exclusion test for two labelled, outward pointing 22-cycles.
     The slacks parameterize all potential contacts, in either direction. -/
open SimpleGraph
open Fin.NatCast
namespace TwentyTwo.Star

def choices (a b d k : ℕ) : List ℕ :=
  (List.range (d+1-k)).filter fun s => decide (Slack a b d k s)

lemma Slack.mem {a b d k s : ℕ} (h : Slack a b d k s) : s ∈ choices a b d k :=
  List.mem_filter.mpr ⟨List.mem_range.mpr (by have := h.1; omega), decide_eq_true h⟩

abbrev Query := ℕ → ℕ → ℕ → Bool → Bool

def checkSide (x y d t : ℕ) (u : Bool) (F : Query) : Bool :=
  let l := if u then t else 0
  let k := if u then 0 else t
  (choices (x+y) 0 d l).all fun s =>
    (choices x y d k).all fun r =>
      let p := 11+s+r-d
      let q := 11+s-r-k
      !(decide (0 < p ∧ 0 < q ∧ x+p+t < 22 ∧ y+q+t < 22)) || F p q t u

def testContacts (x y d : ℕ) (F : Query) : Bool :=
  (List.range (d+1)).all fun t =>
    (t == 0 || t == 6) || (checkSide x y d t false F && checkSide x y d t true F)

theorem Possible.checked {x y d p q t : ℕ} {u : Bool} {F : Query}
    (h : Possible x y d p q t u) (sep : x+y+d < 22) (ok : testContacts x y d F = true) :
    F p q t u = true := by
  obtain ⟨s,r,hs,hr,ep,eq⟩ := h.slacks sep
  obtain ⟨hp,hq,ht,_,hn,hx,hy,_⟩ := h
  have td : t < d+1 := by have := hs.1;have := hr.1;cases u <;> simp_all only [Bool.false_eq_true,if_true,if_false] <;> omega
  have e := List.all_eq_true.mp ok t (List.mem_range.mpr td)
  have side : checkSide x y d t u F = true := by
    have tt : t ≠ 0 := Nat.ne_of_gt ht
    simp [tt,hn] at e
    cases u
    · exact e.1
    · exact e.2
  unfold checkSide at side
  have v := List.all_eq_true.mp (List.all_eq_true.mp side s hs.mem) r hr.mem
  dsimp only at v
  rw [← ep,← eq] at v
  simpa [hp,hq,hx,hy] using v

end TwentyTwo.Star

namespace TwentyTwo.Labels
open TwentyTwo.Star
variable {d : Bool} {l m n : Line} {x y g p q t : ℕ} {u : Bool}

/-- If the two exterior paths touch, their common path has edges on
which their labels agree, and maximality forces both boundary mismatches. -/
def sameString (l m : Line) (i : Index) (t : ℕ) : Bool :=
  (List.range t).all fun j => decide (l (i+↑j) = m j)

def noMatch (d : Bool) (m n : Line) (x : ℕ) : Query := fun p q t u =>
  let a := readTrack d n q t u
  decide (m (↑(x+p)-1) = a (-1)) ||
    decide (m (↑(x+p+t)) = a t) ||
    !(sameString m a ↑(x+p) t)

lemma Matching.rejected (h : Matching d m n x p q t u) :
    noMatch d m n x p q t u = false := by
  obtain ⟨left,right,body⟩ := h
  have he : sameString m (readTrack d n q t u) ↑(x+p) t = true :=
    List.all_eq_true.mpr (fun j hj => decide_eq_true (body j (List.mem_range.mp hj)))
  simp [noMatch,left,right,he,-Nat.cast_add]

def noHit (d : Bool) (m n : Line) (x y g : ℕ) : Bool :=
  testContacts x y g (noMatch d m n x)

variable {V : Type} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
  {A B C : Ring V} {f : Letter → V → V} {i j : Index}

theorem Face.no_meeting (M : Face G d f B m) (N : Face G d f C n)
    (h : Petal G A i x B) (k : Petal G A j y C) (hg : Girth G)
    (hd : ∀ v, G.degree v = 3) (odd : ∀ a : ℕ, 1 ≤ a → ¬cycleGraph (2*a+1) ⊑ G)
    (no32 : ¬cycleGraph 32 ⊑ G) (gap : j=i+↑(x+g)) (sep : 0<g ∧ x+y+g<22)
    (ok : noHit d m n x y g = true) : ∀ v w, B v ≠ C w := by
  intro v w e
  obtain ⟨p,q,t,u,hp,hc⟩ := h.contact k hg hd odd no32 gap sep ⟨v,w,e⟩
  have yes := hp.checked sep.2 (F:=noMatch d m n x) ok
  rw [(M.matching N hc).rejected] at yes
  contradiction

end TwentyTwo.Labels
