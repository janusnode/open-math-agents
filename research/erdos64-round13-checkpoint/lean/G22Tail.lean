import G22Board3
import G22Board6
import G22Across
import Special22
import SpecialPair22
import TwentyTwoWheel

/-!
# The final short list
The cases left by single-seed star and product checks are handled by
stronger contact certificates, a spanning family of disjoint cycles, the
alternation argument, or a direct 64-cycle in the remaining exceptional word.
-/
open SimpleGraph
namespace TwentyTwo.Labels

def absent : Bool → Word
  | false => [0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1]
  | true => [1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]

def kept : Bool → List Word
  | false => absent false :: Rare.seed :: exceptional
  | true => [absent true, absent false, RarePair.seed]

def Covered (d : Bool) (w : Word) : Prop :=
  w ∈ kept d ∨ (∃ b, check3 d (read w) b = true) ∨ (∃ b, check6 d (read w) b = true)

abbrev Coverage := ∀ d, ∀ w ∈ survivors d, Covered d w

variable {V : Type} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
  {A : Ring V} {f : Letter → V → V} {l : Line} {d : Bool}

theorem Face.shortlist (H : Face G d f A l) (hd : ∀ x, G.degree x=3) (hg : Girth G)
    (odd : ∀ n : ℕ, 1 ≤ n → ¬cycleGraph (2*n+1) ⊑ G)
    (test : Coverage) (no : ¬Solved G) (mem : letters l ∈ survivors d) :
    letters l ∈ kept d := by
  have no32 : ¬cycleGraph 32 ⊑ G := fun h => no ⟨5,by decide,h⟩
  rcases test d _ mem with a|⟨b,h⟩|⟨b,h⟩
  · exact a
  · rw [read_letters] at h
    exact (no ⟨6,by decide,H.board3 hd hg odd no32 h⟩).elim
  · rw [read_letters] at h
    exact (no ⟨7,by decide,H.board6 hd hg odd no32 h⟩).elim

lemma Face.absent (H : Face G d f A l) (hd : ∀ x, G.degree x=3)
    (h : letters l = absent d) : Tiling G := by
  apply H.tiling _ hd
  rw [h]
  cases d <;> decide

theorem Face.finish (H : Face G d f A l) (hd : ∀ x, G.degree x=3) (hg : Girth G)
    (odd : ∀ n : ℕ, 1 ≤ n → ¬cycleGraph (2*n+1) ⊑ G)
    (all : Census d) (test : Coverage) : Solved G := by
  by_contra no
  have nt : ¬Tiling G := by
    rintro ⟨I,fo,p,part⟩
    exact no (Wheel22.partition22 (A 0) (fun x => (hd x).ge) p part hg odd)
  cases d
  · obtain ⟨m,g,B,_,M,h⟩ := H.filtered hd hg odd all no
    have e := M.shortlist hd hg odd test no h
    rw [kept,List.mem_cons,List.mem_cons] at e
    rcases e with e|e|e
    · exact nt (M.absent hd e)
    · rcases M.special e hg odd with h32|h64
      · exact no ⟨5,by decide,h32⟩
      · exact no ⟨6,by decide,h64⟩
    · exact M.no_exception hd hg odd all Cross.all no nt e
  · obtain ⟨m,g,B,M,h,ha⟩ := H.filtered_true hd hg odd all no
    have e := M.shortlist hd hg odd test no h
    simp only [kept,List.mem_cons,List.not_mem_nil,or_false] at e
    rcases e with e|e|e
    · exact nt (M.absent hd e)
    · apply ha
      rw [← read_letters m,e]
      decide
    · rcases M.specialPair e hg odd with h32|h64
      · exact no ⟨5,by decide,h32⟩
      · exact no ⟨6,by decide,h64⟩
end TwentyTwo.Labels

namespace TwentyTwo.Ports
open Labels
variable {V : Type} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]

theorem Labelled.of_census (L : Labelled G) (hd : ∀ x, G.degree x=3) (hg : Girth G)
    (odd : ∀ n : ℕ, 1 ≤ n → ¬cycleGraph (2*n+1) ⊑ G) (C : (cycleGraph 22).Copy G)
    (all : ∀ d, Census d) (test : Coverage) : ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ G := by
  obtain ⟨d,f,U⟩ := L.uniform
  obtain ⟨_,H⟩ := U.face hd (goodCopy C)
  exact H.finish hd hg odd (all d) test
end TwentyTwo.Ports
#print axioms TwentyTwo.Ports.Labelled.of_census
