import TwentyBase
open SimpleGraph
open Fin.NatCast
namespace Twenty

variable {V : Type} {G : SimpleGraph V}

/-- If two 20-cycles share a four-edge path and diverge at both ends, their
remaining arcs form a nonbacktracking closed 32-step walk. It is simple by
girth, since the shorter of the arcs between any two positions has at most
16 edges. -/
theorem Good.hover {c d : Ring V} (gc : Good G c) (gd : Good G d)
    (hg : Girth G) (h32 : ¬ cycleGraph 32 ⊑ G)
    (h0 : c 0 = d 0) (_h1 : c 1 = d 1) (_h2 : c 2 = d 2)
    (_h3 : c 3 = d 3) (h4 : c 4 = d 4) :
    c 5 = d 5 ∨ c 19 = d 19 := by
  by_contra! h
  apply h32
  let f : Fin 32 → V := ![c 4, c 5, c 6, c 7, c 8, c 9, c 10, c 11, c 12, c 13, c 14, c 15, c 16, c 17, c 18, c 19,
    d 0, d 19, d 18, d 17, d 16, d 15, d 14, d 13, d 12, d 11, d 10, d 9, d 8, d 7, d 6, d 5]
  have hs (i : Fin 32) : G.Adj (f i) (f (i+1)) := by
    fin_cases i
    · exact gc.step 4
    · exact gc.step 5
    · exact gc.step 6
    · exact gc.step 7
    · exact gc.step 8
    · exact gc.step 9
    · exact gc.step 10
    · exact gc.step 11
    · exact gc.step 12
    · exact gc.step 13
    · exact gc.step 14
    · exact gc.step 15
    · exact gc.step 16
    · exact gc.step 17
    · exact gc.step 18
    · change G.Adj (c 19) (d 0)
      rw [← h0]
      exact gc.step 19
    · exact (gd.step 19).symm
    · exact (gd.step 18).symm
    · exact (gd.step 17).symm
    · exact (gd.step 16).symm
    · exact (gd.step 15).symm
    · exact (gd.step 14).symm
    · exact (gd.step 13).symm
    · exact (gd.step 12).symm
    · exact (gd.step 11).symm
    · exact (gd.step 10).symm
    · exact (gd.step 9).symm
    · exact (gd.step 8).symm
    · exact (gd.step 7).symm
    · exact (gd.step 6).symm
    · exact (gd.step 5).symm
    · change G.Adj (d 5) (c 4)
      rw [h4]
      exact (gd.step 4).symm
  have ht (i : Fin 32) : f i ≠ f (i+2) := by
    fin_cases i
    · exact gc.inj.ne (by decide : (4 : Fin 20) ≠ 6)
    · exact gc.inj.ne (by decide : (5 : Fin 20) ≠ 7)
    · exact gc.inj.ne (by decide : (6 : Fin 20) ≠ 8)
    · exact gc.inj.ne (by decide : (7 : Fin 20) ≠ 9)
    · exact gc.inj.ne (by decide : (8 : Fin 20) ≠ 10)
    · exact gc.inj.ne (by decide : (9 : Fin 20) ≠ 11)
    · exact gc.inj.ne (by decide : (10 : Fin 20) ≠ 12)
    · exact gc.inj.ne (by decide : (11 : Fin 20) ≠ 13)
    · exact gc.inj.ne (by decide : (12 : Fin 20) ≠ 14)
    · exact gc.inj.ne (by decide : (13 : Fin 20) ≠ 15)
    · exact gc.inj.ne (by decide : (14 : Fin 20) ≠ 16)
    · exact gc.inj.ne (by decide : (15 : Fin 20) ≠ 17)
    · exact gc.inj.ne (by decide : (16 : Fin 20) ≠ 18)
    · exact gc.inj.ne (by decide : (17 : Fin 20) ≠ 19)
    · change c 18 ≠ d 0
      rw [← h0]
      exact gc.inj.ne (by decide)
    · exact h.2
    · exact gd.inj.ne (by decide : (0 : Fin 20) ≠ 18)
    · exact gd.inj.ne (by decide : (19 : Fin 20) ≠ 17)
    · exact gd.inj.ne (by decide : (18 : Fin 20) ≠ 16)
    · exact gd.inj.ne (by decide : (17 : Fin 20) ≠ 15)
    · exact gd.inj.ne (by decide : (16 : Fin 20) ≠ 14)
    · exact gd.inj.ne (by decide : (15 : Fin 20) ≠ 13)
    · exact gd.inj.ne (by decide : (14 : Fin 20) ≠ 12)
    · exact gd.inj.ne (by decide : (13 : Fin 20) ≠ 11)
    · exact gd.inj.ne (by decide : (12 : Fin 20) ≠ 10)
    · exact gd.inj.ne (by decide : (11 : Fin 20) ≠ 9)
    · exact gd.inj.ne (by decide : (10 : Fin 20) ≠ 8)
    · exact gd.inj.ne (by decide : (9 : Fin 20) ≠ 7)
    · exact gd.inj.ne (by decide : (8 : Fin 20) ≠ 6)
    · exact gd.inj.ne (by decide : (7 : Fin 20) ≠ 5)
    · change d 6 ≠ c 4
      rw [h4]
      exact gd.inj.ne (by decide)
    · exact h.1.symm
  have hi := shortRing hg f hs ht (by decide)
  exact makeCycle f hi hs

lemma goodCopy (C : (cycleGraph 20).Copy G) : Good G C :=
  ⟨C.injective,fun i => C.toHom.map_rel'
    ((by decide : ∀ i : Fin 20, (cycleGraph 20).Adj i (i+1)) i)⟩

theorem hover_of_no32 (hg : Girth G) (h32 : ¬ cycleGraph 32 ⊑ G)
    (c d : (cycleGraph 20).Copy G) (h0 : c 0 = d 0) (h1 : c 1 = d 1) (h2 : c 2 = d 2)
    (h3 : c 3 = d 3) (h4 : c 4 = d 4) :
    c 5 = d 5 ∨ c 19 = d 19 :=
  (goodCopy c).hover (goodCopy d) hg h32 h0 h1 h2 h3 h4

end Twenty
#print axioms Twenty.hover_of_no32
