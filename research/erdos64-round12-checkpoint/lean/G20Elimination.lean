import G20Tiling
import G20Check
import G20Split

/-!
# A finite reduction in the uniformly labelled case

Every cyclic 20-letter relation can be transported to one of the checked
representatives, or to a word avoiding a self-inverse letter. The latter
gives a partition into 20-cycles. Neither the reduction nor the partition
argument assumes every turn occurs on a shortest cycle.
-/

namespace Twenty.Labels
open SimpleGraph
open Fin.NatCast
variable {V : Type} {G : SimpleGraph V}

theorem Face.reduce {d : Bool} {f : Letter → V → V} {a : Ring V} {l : Line}
    (A : Face G d f a l) (hg : Girth G) (h32 : ¬cycleGraph 32 ⊑ G) :
    ∃ m f' b, Orbit d l m ∧ Face G d f' b m ∧
      (letters m = avoiding d ∨ letters m ∈ survivors d) := by
  obtain ⟨m,f',b,mo,B,z,h⟩ := A.representative hg h32 (Certificate.check_all d)
  exact ⟨m,f',b,mo,B,B.of_resolve hg h32 h⟩

end Twenty.Labels

namespace Twenty.Ports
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

variable [Fintype V] [DecidableRel G.Adj]

theorem labelled_cases (L : Labelled G) (hd : ∀ x, G.degree x=3)
    (hg : Girth G) (h32 : ¬cycleGraph 32 ⊑ G) (C : (cycleGraph 20).Copy G) :
    Tiling G ∨ ∃ d f w, Uniform G d f ∧ w ∈ survivors d ∧ Closed f w := by
  obtain ⟨d,f,U⟩ := L.uniform
  obtain ⟨l,A⟩ := U.face hd (goodCopy C)
  obtain ⟨m,g,b,_,B,h⟩ := A.reduce hg h32
  rcases h with h|h
  · exact .inl (B.tiling h hd)
  · exact .inr ⟨d,g,letters m,B.U,h,B.closed⟩

theorem labelled_reduction (L : Labelled G) (hd : ∀ x, G.degree x=3)
    (hg : Girth G) (h32 : ¬cycleGraph 32 ⊑ G) (C : (cycleGraph 20).Copy G)
    (h : ∀ d f, Uniform G d f → ∀ w ∈ survivors d, Closed f w → False) :
    Tiling G := by
  rcases labelled_cases L hd hg h32 C with t|⟨d,f,w,U,mem,cl⟩
  · exact t
  exact (h d f U w mem cl).elim

end Twenty.Ports
#print axioms Twenty.Labels.Face.reduce
#print axioms Twenty.Ports.cases
#print axioms Twenty.Ports.labelled_reduction
