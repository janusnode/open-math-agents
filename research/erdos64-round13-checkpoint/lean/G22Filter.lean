import G22Survivors
import G22Alternating
import Paired22

/-! Reduction to the explicit survivor lists. The transport lemma retains
the original graph labelling, allowing comparisons of different orbits. -/
open SimpleGraph
open Fin.NatCast
namespace TwentyTwo.Labels
variable {V : Type} {G : SimpleGraph V} {A : Ring V} {d : Bool}
  {f : Letter → V → V} {l m : Line}

lemma read_letters (l : Line) : read (letters l) = l := by
  funext i
  exact read_till (l:=l) i 22 i.isLt

lemma Orbit.lift (o : Orbit d l m) (F : Face G d f A l) :
    ∃ r : Fin 6, ∃ B, Face G d f B (fun i => perm d r (m i)) := by
  induction o with
  | start =>
    refine ⟨0,A,?_⟩
    have h : (fun i => perm d 0 (l i)) = l := by funext i; cases d <;> rfl
    rwa [h]
  | @move v _ z r ih =>
    obtain ⟨s,B,M⟩ := ih
    obtain ⟨C,N⟩ := M.rebase z
    obtain ⟨t,ht⟩ : ∃ t : Fin 6, ∀ i, perm d t (perm d r i)=perm d s i :=
      (by decide : ∀ d r s, ∃ t, ∀ i, perm d t (perm d r i)=perm d s i) d r s
    refine ⟨t,C,?_⟩
    have e : (fun i => perm d t (perm d r (orient d v z i))) =
        orient d (fun i => perm d s (v i)) z := by
      funext i
      rw [ht]
      by_cases hz : z < 22 <;> simp [orient,hz,perm_back]
    rwa [e]

abbrev Census (d : Bool) := ∀ i, Verified (resolve d) d 21 [i]
abbrev Solved (G : SimpleGraph V) := ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ G

variable [Fintype V] [DecidableRel G.Adj]
theorem Face.filtered (F : Face G d f A l) (hd : ∀ x, G.degree x=3) (hg : Girth G)
    (odd : ∀ n : ℕ, 1 ≤ n → ¬cycleGraph (2*n+1) ⊑ G) (all : Census d)
    (no : ¬Solved G) :
    ∃ m f' B, Orbit d l m ∧ Face G d f' B m ∧ letters m ∈ survivors d := by
  have no32 : ¬ cycleGraph 32 ⊑ G := fun h => no ⟨5,by decide,h⟩
  obtain ⟨m,g,B,o,M,z,h⟩ := F.representative hg no32 all
  unfold resolve at h
  split at h
  · exact (no_bad M.U.inj M.U.adj M.U.inv hg no32 (B 0) (M.closed.result M.U.inv _) h).elim
  split at h
  · rw [read_letters] at h
    exact (no ⟨6,by decide,M.starCode hg hd odd no32 h⟩).elim
  exact ⟨m,g,B,o,M,List.mem_of_getElem? (of_decide_eq_true h)⟩

theorem Face.filtered_true (F : Face G true f A l) (hd : ∀ x, G.degree x=3) (hg : Girth G)
    (odd : ∀ n : ℕ, 1 ≤ n → ¬cycleGraph (2*n+1) ⊑ G) (all : Census true)
    (no : ¬Solved G) :
    ∃ m f' B, Face G true f' B m ∧ letters m ∈ survivors true ∧ ¬Alternating m := by
  rcases F.U.alternative hd with alt|⟨a,v,V,hv⟩
  · exact (no (F.paired hd hg odd alt)).elim
  obtain ⟨m,g,B,o,M,h⟩ := V.filtered hd hg odd all no
  exact ⟨m,g,B,M,h,hv m o⟩

end TwentyTwo.Labels
#print axioms TwentyTwo.Labels.Face.filtered_true
