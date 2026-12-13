import G22Verified
import G22Split

/-!
# A missing self-inverse label
Deleting this label leaves precisely two incident edges at each
vertex. A single shortest circuit avoiding the label transports to
all vertices. Any two transported circuits that meet have the same
support, giving a spanning family of 22-cycles.
-/
namespace TwentyTwo.Labels
open SimpleGraph Function Finset
open Fin.NatCast
variable {V : Type} {G : SimpleGraph V}
variable {d : Bool} {f : Letter → V → V}
variable {l m : Line} {a b : Ring V} {p : Letter}

def Avoid (f : Letter → V → V) (p : Letter) (a : Ring V) :=
  ∀ i, a (i+1) ≠ f p (a i)

lemma Face.copy (A : Face G d f a l) :
    ∃ C : (cycleGraph 22).Copy G, ∀ i, C i = a i := by
  refine ⟨{ toHom := {toFun := a, map_rel' := ?_}, injective' := A.good.inj },fun _ => rfl⟩
  intro i j h
  rw [cycleGraph_adj] at h
  rcases h with h|h
  · rw [show i=j+1 from (sub_eq_iff_eq_add').mp h]
    exact (A.good.step j).symm
  · rw [show j=i+1 from (sub_eq_iff_eq_add').mp h]
    exact A.good.step i

lemma Face.avoid (A : Face G d f a l) (h : p ∉ letters l) :
    Avoid f p a := by
  intro i e
  apply h
  have hl : l i = p := A.U.inj _ ((A.step i).trans e)
  rw [← hl]
  have m : read (letters l) i = l i := read_till (l:=l) i 22 i.isLt
  rw [← m,read,List.getElem?_eq_getElem (show i.val < (letters l).length from i.isLt)]
  exact List.getElem_mem _

lemma Face.transport (A : Face G d f a l) (x : V) : ∃ b, Face G d f b l ∧ b 0=x := by
  obtain ⟨g,e,h⟩ := A.U.trans (a 0) x
  exact ⟨fun i => g (a i),⟨A.U,
    ⟨g.injective.comp A.good.inj,fun i => g.map_rel_iff.mpr (A.good.step i)⟩,
    fun i => (h _ _).symm.trans (congrArg g (A.step i))⟩,e⟩

variable [Fintype V] [DecidableRel G.Adj]

lemma Uniform.find (U : Uniform G d f) (hd : ∀ x, G.degree x = 3) {x y : V}
    (h : G.Adj x y) : ∃ i, f i x = y := by
  rcases three hd (U.adj _ 0) (U.adj _ 1) (U.adj _ 2) h
      ((U.inj _).ne (by decide)) ((U.inj _).ne (by decide)) ((U.inj _).ne (by decide))
    with e|e|e
  · exact ⟨0,e.symm⟩
  · exact ⟨1,e.symm⟩
  · exact ⟨2,e.symm⟩

lemma Uniform.face (U : Uniform G d f) (hd : ∀ x, G.degree x = 3) (ha : Good G a) :
    ∃ l, Face G d f a l := by
  choose l hl using fun i => U.find hd (ha.step i)
  exact ⟨l,U,ha,hl⟩

lemma Avoid.stay (U : Uniform G d f) (hp : back d p=p)
    (hd : ∀ x, G.degree x = 3) (B : (cycleGraph 22).Copy G) (hb : Avoid f p B)
    {x y : V} (hx : x ∈ Set.range B) (h : G.Adj x y) (hn : y ≠ f p x) :
    y ∈ Set.range B := by
  obtain ⟨i,rfl⟩ := hx
  have g := goodCopy B
  have e : i+21+1=i := (by decide : ∀ j : Index, j+21+1=j) i
  have rev := (g.step (i+21)).symm
  rw [e] at rev
  have n : B (i+21) ≠ f p (B i) := by
    intro t
    apply hb (i+21)
    rw [e,t]
    simpa only [hp] using (U.inv p (B i)).symm
  have ne : B (i+1) ≠ B (i+21) :=
    B.injective.ne ((by decide : ∀ j : Index, j+1 ≠ j+21) i)
  rcases three hd (U.adj _ p) (g.step i) rev h (hb i).symm n.symm ne with h|h|h
  · exact (hn h).elim
  · exact ⟨_,h.symm⟩
  · exact ⟨_,h.symm⟩

lemma Avoid.propagate (U : Uniform G d f) (hp : back d p=p)
    (hd : ∀ x, G.degree x = 3) (A B : (cycleGraph 22).Copy G)
    (ha : Avoid f p A) (hb : Avoid f p B) (x : V) (hx : x ∈ Set.range A)
    (hy : x ∈ Set.range B) : Set.range A ⊆ Set.range B := by
  obtain ⟨i,rfl⟩ := hx
  have all (n : ℕ) : A (i + (n : Index)) ∈ Set.range B := by
    induction n with
    | zero => simpa using hy
    | succ n ih =>
      rw [Nat.cast_succ,← add_assoc]
      exact hb.stay U hp hd B ih ((goodCopy A).step _) (ha _)
  rintro _ ⟨j,rfl⟩
  simpa using all (j-i).val

def Tiling (G : SimpleGraph V) :=
  ∃ (I : Type) (_ : Fintype I) (p : I → (cycleGraph 22).Copy G),
    ∀ x, ∃! i, x ∈ Set.range (p i)

theorem Face.tiling (A : Face G d f a l) (absent : ∃ r, back d r=r ∧ r ∉ letters l)
    (hd : ∀ x, G.degree x = 3) : Tiling G := by
  classical
  obtain ⟨r,hr,h⟩ := absent
  let I := { S : Set V // ∃ B : (cycleGraph 22).Copy G, Avoid f r B ∧ Set.range B = S }
  have existsB (i : I) : ∃ B : (cycleGraph 22).Copy G, Avoid f r B ∧ Set.range B = i.val :=
    i.property
  choose p ok range_p using existsB
  refine ⟨I,inferInstance,p,?_⟩
  intro y
  obtain ⟨b,B,e⟩ := A.transport y
  obtain ⟨C,t⟩ := B.copy
  have hc : Avoid f r C := by
    intro i
    rw [t,t]
    exact B.avoid h i
  let i : I := ⟨Set.range C,C,hc,rfl⟩
  have hi : y ∈ Set.range (p i) := by
    rw [range_p i]
    exact ⟨0,(t 0).trans e⟩
  refine ⟨i,hi,?_⟩
  intro j hj
  apply Subtype.ext
  rw [← range_p j,← range_p i]
  exact Set.Subset.antisymm
    (Avoid.propagate A.U hr hd _ _ (ok j) (ok i) y hj hi)
    (Avoid.propagate A.U hr hd _ _ (ok i) (ok j) y hi hj)

omit [Fintype V] [DecidableRel G.Adj]

theorem Face.closed (A : Face G d f a l) : Closed f (letters l) :=
  A.U.transport (a 0) (follows_face A.step)


end TwentyTwo.Labels

namespace TwentyTwo.Ports
open SimpleGraph Labels
open Fin.NatCast
variable {V : Type} {G : SimpleGraph V}

lemma Labelled.uniform (L : Labelled G) :
    ∃ d f, Uniform G d f := by
  obtain ⟨f,hf,adj,hs,hi⟩ := L
  obtain ⟨d,hinv⟩ : ∃ d : Bool, Inverts d f := by
    rcases hi with hi|⟨h0,h1,h2⟩
    · exact ⟨false,fun i z => hi z i⟩
    · refine ⟨true,fun i z => ?_⟩
      fin_cases i
      · exact h0 z
      · exact h2 z
      · exact h1 z
  exact ⟨d,f,hf,adj,hs,hinv⟩


end TwentyTwo.Ports
