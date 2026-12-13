import MatchGaps
/-!
# Three shortest paths to the same antipode

A matching edge at the common start lies on exactly one arm. The other
two arms start with runs of nonmatching edges. Their individual lengths
and their sum would all be allowed run lengths. A sum at most four then
forces a run of length two or the coexistence of lengths three and four.
-/
open SimpleGraph Function
open Fin.NatCast
namespace Twenty.Ports.Run
variable {V : Type} {G : SimpleGraph V} {M : V → V}
variable {p q r : ℕ → V}

private def stitch (p q : ℕ → V) : Ring V := fun i =>
  if i.val ≤ 10 then p i.val else q (20-i.val)

private lemma paired (hg : Girth G) (hp : Path G p 10) (hq : Path G q 10)
    (s : p 0 = q 0) (e : p 10 = q 10) (d : p 1 ≠ q 1) :
    Good G (stitch p q) := by
  have hp' : Path G p 9 := ⟨fun i h => hp.step i (by omega),fun i h => hp.nb i (by omega)⟩
  have hq' : Path G q 9 := ⟨fun i h => hq.step i (by omega),fun i h => hq.nb i (by omega)⟩
  have step : ∀ i, G.Adj (stitch p q i) (stitch p q (i+1)) := by
    intro i
    fin_cases i
    · exact hp.step 0 (by decide)
    · exact hp.step 1 (by decide)
    · exact hp.step 2 (by decide)
    · exact hp.step 3 (by decide)
    · exact hp.step 4 (by decide)
    · exact hp.step 5 (by decide)
    · exact hp.step 6 (by decide)
    · exact hp.step 7 (by decide)
    · exact hp.step 8 (by decide)
    · exact hp.step 9 (by decide)
    · exact show G.Adj (p 10) (q 9) by rw [e];exact (hq.step 9 (by decide)).symm
    · exact (hq.step 8 (by decide)).symm
    · exact (hq.step 7 (by decide)).symm
    · exact (hq.step 6 (by decide)).symm
    · exact (hq.step 5 (by decide)).symm
    · exact (hq.step 4 (by decide)).symm
    · exact (hq.step 3 (by decide)).symm
    · exact (hq.step 2 (by decide)).symm
    · exact (hq.step 1 (by decide)).symm
    · exact show G.Adj (q 1) (p 0) by rw [s];exact (hq.step 0 (by decide)).symm
  have nb : ∀ i, stitch p q i ≠ stitch p q (i+2) := by
    intro i
    fin_cases i
    · exact hp.nb 0 (by decide)
    · exact hp.nb 1 (by decide)
    · exact hp.nb 2 (by decide)
    · exact hp.nb 3 (by decide)
    · exact hp.nb 4 (by decide)
    · exact hp.nb 5 (by decide)
    · exact hp.nb 6 (by decide)
    · exact hp.nb 7 (by decide)
    · exact hp.nb 8 (by decide)
    · exact hp'.fork hg hq' s d (by decide) (by decide) (by decide)
    · exact show p 10 ≠ q 8 by rw [e];exact (hq.nb 8 (by decide)).symm
    · exact (hq.nb 7 (by decide)).symm
    · exact (hq.nb 6 (by decide)).symm
    · exact (hq.nb 5 (by decide)).symm
    · exact (hq.nb 4 (by decide)).symm
    · exact (hq.nb 3 (by decide)).symm
    · exact (hq.nb 2 (by decide)).symm
    · exact (hq.nb 1 (by decide)).symm
    · exact show q 2 ≠ p 0 by rw [s];exact (hq.nb 0 (by decide)).symm
    · exact d.symm
  exact ⟨shortRing hg _ step nb (fun i j _ => .inl (j-i).isLt),step⟩

variable [Fintype V] [DecidableRel G.Adj]
variable (S : Setting G M) (H : Hits G M)
include S H

private lemma short_arm (hp : Path G p 10) (hq : Path G q 10) (hr : Path G r 10)
    (s1 : p 0=q 0) (s2 : p 0=r 0) (e1 : p 10=q 10) (e2 : p 10=r 10)
    (d1 : p 1 ≠ q 1) (_d2 : p 1 ≠ r 1) (d3 : q 1 ≠ r 1)
    (m : p 1=M (p 0)) (mr : r 2=M (r 1)) : False := by
  let a := atIndex (stitch q p) 19
  let b := atIndex (stitch q r) 18
  have aok : Good G a := (paired S.hg hq hp s1.symm e1.symm d1.symm).atIndex 19
  have bok : Good G b := (paired S.hg hq hr (s1.symm.trans s2) (e1.symm.trans e2) d3).atIndex 18
  have ma : Mark M a 0 := S.flip_match (show p 1=M (q 0) by rwa [← s1])
  have mb : Mark M b 0 := S.flip_match mr
  have n : ¬Mark M a 3 := by
    rcases possibilities S H aok ma with z|z|z
    · exact next_not S aok (i:=2) z.last
    · exact z.inside 3 (by decide) (by decide)
    exact z.inside 3 (by decide) (by decide)
  rcases possibilities S H bok mb with z|z|z
  · exact next_not S aok ma z.last
  · exact n z.last
  have ga : Gap M a 5 := by
    refine ⟨by decide,ma,?_,z.last⟩
    intro i lo hi
    have : i ≤ 3 := by omega
    interval_cases i
    · exact z.inside 2 (by decide) (by decide)
    · exact z.inside 3 (by decide) (by decide)
    · exact z.inside 4 (by decide) (by decide)
  exact separate S ⟨a,aok,ga⟩ ⟨b,bok,z⟩

private lemma marked_arm (hp : Path G p 10) (hq : Path G q 10) (hr : Path G r 10)
    (s1 : p 0=q 0) (s2 : p 0=r 0) (e1 : p 10=q 10) (e2 : p 10=r 10)
    (d1 : p 1 ≠ q 1) (d2 : p 1 ≠ r 1) (d3 : q 1 ≠ r 1)
    (m : p 1=M (p 0)) : False := by
  by_cases mr : r 2=M (r 1)
  · exact short_arm S H hp hq hr s1 s2 e1 e2 d1 d2 d3 m mr
  by_cases mq : q 2=M (q 1)
  · exact short_arm S H hp hr hq s2 s1 e2 e1 d2 d1 d3.symm m mq
  have aok := (paired S.hg hq hp s1.symm e1.symm d1.symm).atIndex 19
  have ma : Mark M (atIndex (stitch q p) 19) 0 :=
    S.flip_match (show p 1=M (q 0) by rwa [← s1])
  have n : q 3 ≠ M (q 2) := by
    rcases possibilities S H aok ma with z|z|z
    · exact (mq z.last).elim
    · exact z.inside 3 (by decide) (by decide)
    exact z.inside 3 (by decide) (by decide)
  have bok := (paired S.hg hq hr (s1.symm.trans s2) (e1.symm.trans e2) d3).atIndex 18
  apply noFive S H bok
  intro i hi
  interval_cases i
  · exact S.flip_non mr
  · exact S.flip_non (show r 1 ≠ M (q 0) by rw [← s1,← m];exact d2.symm)
  · exact next_not S aok ma
  · exact mq
  · exact n

theorem noTheta (hp : Path G p 10) (hq : Path G q 10) (hr : Path G r 10)
    (s1 : p 0=q 0) (s2 : p 0=r 0) (e1 : p 10=q 10) (e2 : p 10=r 10)
    (d1 : p 1 ≠ q 1) (d2 : p 1 ≠ r 1) (d3 : q 1 ≠ r 1) : False := by
  have q1 : G.Adj (p 0) (q 1) := s1.symm ▸ hq.step 0 (by decide)
  have r1 : G.Adj (p 0) (r 1) := s2.symm ▸ hr.step 0 (by decide)
  rcases three S.hd (hp.step 0 (by decide)) q1 r1 (S.ma _) d1 d2 d3 with h|h|h
  · exact marked_arm S H hp hq hr s1 s2 e1 e2 d1 d2 d3 h.symm
  · exact marked_arm S H hq hp hr s1.symm (s1.symm.trans s2) e1.symm (e1.symm.trans e2)
      d1.symm d3 d2 (h.symm.trans (congrArg M s1))
  exact marked_arm S H hr hp hq s2.symm (s2.symm.trans s1) e2.symm (e2.symm.trans e1)
    d2.symm d3.symm d1 (h.symm.trans (congrArg M s2))

end Twenty.Ports.Run
#print axioms Twenty.Ports.Run.noTheta
