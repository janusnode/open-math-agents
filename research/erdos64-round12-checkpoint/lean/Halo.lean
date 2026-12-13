import Any20Tree
/-!
# The neighboring faces of a 20-cycle

At a cubic vertex where every turn belongs to exactly one shortest
cycle, the three shortest cycles have three different missing edges.
Consequently every shortest cycle has exactly one other shortest cycle
across each of its edges. Two distinct cycles can meet only along a
single edge.
-/
open SimpleGraph Function Finset
open Fin.NatCast
open scoped Classical
namespace Twenty.Halo
open Any
variable {V : Type} {G : SimpleGraph V} {a b c : Ring V}

lemma rev_range (a : Ring V) : Set.range (rev a) = Set.range a := by
  ext x
  exact ⟨fun ⟨j,e⟩ => ⟨1-j,e⟩,fun ⟨j,e⟩ => ⟨1-j,by simpa [rev] using e⟩⟩

lemma stepPrev (h : Good G c) (i : Fin 20) : G.Adj (c i) (c (i-1)) := by
  simpa using (h.step (i-1)).symm

def edge (a : Ring V) (k : Fin 20) (t : Bool) : Ring V :=
  if t then rev (atIndex a k) else atIndex a k

lemma egood (h : Good G a) (k : Fin 20) (t : Bool) : Good G (edge a k t) := by
  unfold edge
  split
  · exact (h.atIndex k).rev
  · exact h.atIndex k

lemma erange (a : Ring V) (k : Fin 20) (t : Bool) :
    Set.range (edge a k t) = Set.range a := by
  unfold edge
  split <;> simp [rev_range,rot_range]

/-- One common edge at positions i and j, with reversed orientation when t is true. -/
structure Link (a b : Ring V) (i j : Fin 20) (t : Bool) : Prop where
  lo : a i = b (if t then j+1 else j)
  hi : a (i+1) = b (if t then j else j+1)

def Meets (a b : Ring V) := ∃ x, x ∈ Set.range a ∧ x ∈ Set.range b

lemma Meets.symm (h : Meets a b) : Meets b a := by
  obtain ⟨x,p,q⟩ := h
  exact ⟨x,q,p⟩

variable {i j : Fin 20} {t : Bool}
lemma Link.meets (h : Link a b i j t) : Meets a b :=
  ⟨_,⟨i,rfl⟩,⟨_,h.lo.symm⟩⟩

lemma Link.symm (h : Link a b i j t) : Link b a j i t := by
  cases t
  · exact ⟨h.lo.symm,h.hi.symm⟩
  · exact ⟨h.hi.symm,h.lo.symm⟩

variable [Fintype V] [DecidableRel G.Adj]
variable (S : Setup G)
include S

lemma agree (ha : Good G a) (hb : Good G b)
    (h0 : a 0=b 0) (h1 : a 1=b 1) (h9 : a 19=b 19) : a=b := by
  exact card_le_one.mp (S.uniq (b 0) (b 1) (b 19))
    a (mt.mpr ⟨ha,h0,h1,h9⟩) b (mt.mpr ⟨hb,rfl,rfl,rfl⟩)

lemma meet_edge (ha : Good G a) (hb : Good G b) (hm : Meets a b) :
    ∃ i j t, Link a b i j t := by
  obtain ⟨_,⟨i,rfl⟩,⟨j,hj⟩⟩ := hm
  have bP := hb.step j
  have bM := stepPrev hb j
  rw [hj] at bP bM
  have np := ha.inj.ne ((by decide : ∀ k : Fin 20, k+1 ≠ k-1) i)
  by_cases p : a (i+1) = b (j+1)
  · exact ⟨i,j,false,hj.symm,p⟩
  by_cases q : a (i-1) = b (j+1)
  · exact ⟨i-1,j,true,q,by simpa using hj.symm⟩
  rcases three S.hd (ha.step i) (stepPrev ha i) bP bM np p q with h|h|h
  · exact ⟨i,j-1,true,by simpa using hj.symm,h.symm⟩
  · exact ⟨i-1,j-1,false,h.symm,by simpa using hj.symm⟩
  · exact (hb.inj.ne ((by decide : ∀ k : Fin 20, k-1 ≠ k+1) j) h).elim

lemma only (ha : Good G a) (hb : Good G b) (hne : Set.range a ≠ Set.range b)
    (h : Link a b i j t) {k : Fin 20} (e : a k ∈ Set.range b) : k=i ∨ k=i+1 := by
  let A := atIndex a i
  let B := edge b j t
  have ga : Good G A := ha.atIndex i
  have gb : Good G B := egood hb j t
  have he : A ≠ B := by
    intro eq
    apply hne
    exact (rot_range a i).symm.trans ((congrArg Set.range eq).trans (erange b j t))
  have u : A 0=B 0 ∧ A 1=B 1 := by
    cases t <;> simpa [A,B,edge,rev,atIndex,add_comm] using And.intro h.lo h.hi
  have h9 : A 19≠B 19 := fun eq => he (agree S ga gb u.1 u.2 eq)
  have h2 : A 2≠B 2 := by
    intro eq
    have g : shift A=shift B := agree S ga.shift gb.shift u.2 eq u.1
    exact he (funext fun l => by simpa [shift] using congrFun g (l-1))
  have w : A (k-i) ∈ Set.range B := by
    rw [show Set.range B = Set.range b from erange b j t]
    simpa [A,atIndex] using e
  obtain ⟨l,hl⟩ := w
  rcases ga.separate gb S.hg u.1 u.2 h2 h9 (k-i) l hl.symm with p|p
  · exact Or.inl (sub_eq_zero.mp p)
  · exact Or.inr (sub_eq_iff_eq_add'.mp p)

lemma triple (ha : Good G a) (hb : Good G b) {x y z : Fin 20}
    (u : a x ∈ Set.range b) (v : a y ∈ Set.range b) (w : a z ∈ Set.range b)
    (e : x ≠ y) (f : x ≠ z) (g : y ≠ z) : Set.range a = Set.range b := by
  by_contra ne
  obtain ⟨i,j,t,h⟩ := meet_edge S ha hb ⟨_,⟨x,rfl⟩,u⟩
  have p := only S ha hb ne h u
  have q := only S ha hb ne h v
  have r := only S ha hb ne h w
  grind

omit S in
lemma third {x u v w z : V} (hd : ∀ x, G.degree x=3)
    (hu : G.Adj x u) (hv : G.Adj x v) (hw : G.Adj x w) (hz : G.Adj x z)
    (huv : u≠v) (huw : u≠w) (hvw : v≠w) (huz : u≠z) (hvz : v≠z) : w=z :=
  ((three hd hu hv hw hz huv huw hvw).resolve_left huz.symm).resolve_left hvz.symm |>.symm

end Twenty.Halo
