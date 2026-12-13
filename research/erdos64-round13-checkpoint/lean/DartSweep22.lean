import DartStep22
import Thread22Window

/-!
# A short route cannot traverse many edges of an old chart

With unique two-edge completion, a route of length 22 that includes
three initial vertices of a piece must coincide with that entire
piece's chart. The first-return separation contradicts this. The
finite list of possible corners leaves just the antipodal one.
-/
open SimpleGraph Function Finset
open Fin.NatCast
namespace TwentyTwo.Single
open Thread ZigRoute
variable {V : Type} {G : SimpleGraph V} {M : V → V}
variable {L : Layout} {a : ℕ → Ring V} {d e : Bool}

def Big (m : ℕ) (C : Thread.Corner) (d e : Bool) : Bool :=
  let left := 3 ≤ headLen C d
  let right := 3 ≤ C.back e + if C.send d=e then C.t else 0
  decide (C.short m d e=22 ∧ ((left ∧ right) ∨ (2≤m ∧ (left ∨ right))))

lemma big_cases {m : ℕ} {C : Thread.Corner} (hm : m ≤ 20) (c : C ∈ candidates m) (t : C.t=1) :
    C.antipode m ∨ ∃ d e, Big m C d e := by
  have test : (List.range 21).all fun n => (candidates n).all fun p =>
      p.t != 1 || p.antipode n || Big n p false false || Big n p false true ||
        Big n p true false || Big n p true true := by decide +kernel
  have ok := List.all_eq_true.mp (List.all_eq_true.mp test m (List.mem_range.mpr (by omega))) C c
  simp only [t,bne_self_eq_false,Bool.false_or,Bool.or_eq_true] at ok
  rcases ok with (((u|u)|u)|u)|u
  · exact .inl u
  · exact .inr ⟨false,false,u⟩
  · exact .inr ⟨false,true,u⟩
  · exact .inr ⟨true,false,u⟩
  · exact .inr ⟨true,true,u⟩

def readArc (a : Ring V) (A : Arc) := if A.d then atIndex a ↑A.src else flip a
lemma readArc_good {b : Ring V} (h : Good G b) (A : Arc) : Good G (readArc b A) := by
  unfold readArc;split
  · exact h.atIndex _
  · exact h.flip

lemma readArc_range (b : Ring V) (A : Arc) : Set.range (readArc b A) = Set.range b := by
  unfold readArc;split
  · exact rot_range _ _
  · exact flip_range _

lemma readArc_at (b : Ring V) (A : Arc) (j : ℕ) : readArc b A ↑j = b (A.idx j) := by
  cases h : A.d <;> simp [readArc,h,atIndex,flip,Arc.idx,add_comm]

def wrap (P : Route G) : Ring V := fun i => P.v i.val

namespace Track
variable {P : Route G} (H : ArrayRing G L a) (pieces : Indexed P (H.path (L.choices d e)) (L.m+1))
  (hp : P.n=22)
include pieces hp

lemma here {i : ℕ} (hi : i ≤ L.m+1) (j : ℕ) (hj : j < (L.piece d e i).len) :
    atIndex (wrap P) ↑(L.offset d e i) ↑j=readArc (a i) (L.piece d e i) ↑j := by
  have size : L.offset d e i+(j+1) ≤ P.n := (pieces i hi (j+1) hj).1
  have b : P.v (L.offset d e i+j)=a i ((L.piece d e i).idx j) := (pieces i hi j hj.le).2
  rw [readArc_at,← b,atIndex,wrap,add_comm,← Nat.cast_add,Fin.val_natCast,Nat.mod_eq_of_lt (by omega)]

lemma hit {i : ℕ} (hi : i ≤ L.m+1) : Zig.Meets (wrap P) (a i) := by
  have e0 := here H pieces hp hi 0 (L.piece d e i).bounds.1
  rw [readArc_at] at e0
  exact ⟨_,⟨_,e0⟩,_,rfl⟩

lemma whole (U : Unique2 G) (q : Good G (wrap P)) {i : ℕ} (hi : i ≤ L.m+1)
    (h : 3 ≤ (L.piece d e i).len) : Set.range (wrap P)=Set.range (a i) := by
  have eq := U _ _ (q.atIndex ↑(L.offset d e i)) (readArc_good (H.face i) (L.piece d e i))
    (here H pieces hp hi 0 (by omega)) (here H pieces hp hi 1 (by omega))
    (here H pieces hp hi 2 h)
  rw [← rot_range (wrap P) ↑(L.offset d e i),eq,readArc_range]

end Track

variable {T : ℕ → Choice} {avoid : Bool} {w : ℕ → Word}

lemma no_big (hg : Girth G) (U : Unique2 G)
    (R : Return G M T avoid a w L.m) (H : ArrayRing G L (frame a L.C)) (b : Big L.m L.C d e) :
    False := by
  simp only [Big,decide_eq_true_eq] at b
  obtain ⟨len,u⟩ := b
  obtain ⟨P,hp,close,pieces⟩ := H.assembled (L.choices d e) hg
  rw [L.short_len,len] at hp
  have q : Good G (wrap P) := good_wrap P close hp
  have hit (i : ℕ) (hi : i ≤ L.m+1) : Zig.Meets (wrap P) (a i) := by
    simpa only [Zig.Meets,frame_range] using Track.hit H pieces hp hi
  have whole (i : ℕ) (hi : i ≤ L.m+1) (long : 3 ≤ (L.piece d e i).len) :
      Set.range (wrap P)=Set.range (a i) := by
    rw [Track.whole H pieces hp U q hi long,frame_range]
  have head := whole 0 (by omega)
  have tail := whole (L.m+1) le_rfl
  rw [L.head] at head
  rw [L.tail] at tail
  rcases u with ⟨p,r⟩|⟨m,p|r⟩
  · obtain ⟨x,hx,h1⟩ := hit 1 (by omega)
    exact (R.outside hg (head p ▸ hx) (tail r ▸ hx)).1 h1
  · obtain ⟨x,hx,hm⟩ := hit L.m (by omega)
    exact R.far 0 L.m m (by omega) ⟨x,head p ▸ hx,hm⟩
  · obtain ⟨x,hx,h1⟩ := hit 1 (by omega)
    exact R.far 1 (L.m+1) (by omega) (by omega) ⟨x,h1,tail r ▸ hx⟩

end TwentyTwo.Single
#print axioms TwentyTwo.Single.no_big
