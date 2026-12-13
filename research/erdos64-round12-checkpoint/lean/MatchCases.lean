import Offset
/-!
# Four local patterns for the independent action

Read M for a matching edge and N for another edge. The selected four
cycles have three common intervals with total length eight. The two
outside cycles use the choice-of-detours lemma whenever needed.
-/
open SimpleGraph
open Fin.NatCast
namespace Twenty.Ports.Run
variable {V : Type} {G : SimpleGraph V} {M : V → V}
variable {a : Ring V}
variable [Fintype V] [DecidableRel G.Adj]
variable (S : Setting G M) (H : Hits G M)
include S H

/-- MNNNMNM. Overlap lengths 1, 2 and 5. -/
theorem threeOne (ga : Good G a)
    (m0 : Mark M a 0)
    (m1 : ¬ Mark M a 1)
    (m2 : ¬ Mark M a 2)
    (m3 : ¬ Mark M a 3)
    (m4 : Mark M a 4)
    (_m5 : ¬ Mark M a 5)
    (m6 : Mark M a 6)
    : cycleGraph 64 ⊑ G := by
  have hg : Has G M 5 := by
    refine ⟨a,ga,by decide,m0,?_,m4⟩
    intro i hi hj
    have : i ≤ 3 := by omega
    interval_cases i
    · exact m1
    · exact m2
    · exact m3
  let b := atIndex a 4
  have gb : Good G b := ga.atIndex _
  let c := atIndex a 6
  have gc : Good G c := ga.atIndex _
  obtain ⟨g,mid⟩ := edge S gb gc m4 m6
  have left : Choice G (wing b) 2 := by
    apply suffixChoice S hg (by decide) (by decide) mid.ga.wing (by decide) (by decide)
    · intro i hi
      interval_cases i
      · exact ((turnMark S b 19 0).not.mpr m2)
      · exact ((turnMark S b 19 1).not.mpr m1)
    · exact ((turnMark S b 19 19).not.mpr m3)
    · exact ((turnMark S b 19 2).mpr m0)
  have right : Gap M (wing (g ∘ c)) 5 := by
    refine ⟨by decide,((turnMark S (g ∘ c) 19 0).mpr ((match_map S g (a:=c) 18).mpr m4)),?_,((turnMark S (g ∘ c) 19 4).mpr ((match_map S g (a:=c) 14).mpr m0))⟩
    intro i hi hj
    have : i ≤ 3 := by omega
    interval_cases i
    · exact ((turnMark S (g ∘ c) 19 1).not.mpr ((match_map S g (a:=c) 17).not.mpr m3))
    · exact ((turnMark S (g ∘ c) 19 2).not.mpr ((match_map S g (a:=c) 16).not.mpr m2))
    · exact ((turnMark S (g ∘ c) 19 3).not.mpr ((match_map S g (a:=c) 15).not.mpr m1))
  obtain ⟨_,rightHub⟩ := full S mid.gb.wing right
  exact narrow S H mid left rightHub (by decide) (by decide) (by decide) (by decide)

/-- MNNNMNNNM. Overlap lengths 2, 1 and 5. -/
theorem threeThree (ga : Good G a)
    (m0 : Mark M a 0)
    (m1 : ¬ Mark M a 1)
    (m2 : ¬ Mark M a 2)
    (m3 : ¬ Mark M a 3)
    (m4 : Mark M a 4)
    (m5 : ¬ Mark M a 5)
    (m6 : ¬ Mark M a 6)
    (m7 : ¬ Mark M a 7)
    (m8 : Mark M a 8)
    : cycleGraph 64 ⊑ G := by
  have hg : Has G M 5 := by
    refine ⟨a,ga,by decide,m0,?_,m4⟩
    intro i hi hj
    have : i ≤ 3 := by omega
    interval_cases i
    · exact m1
    · exact m2
    · exact m3
  let b := atIndex a 5
  have gb : Good G b := ga.atIndex _
  let c := atIndex a 6
  have gc : Good G c := ga.atIndex _
  have fb : Free M b 2 := by
    intro i hi
    interval_cases i
    · exact m5
    · exact m6
  have fc : Free M c 2 := by
    intro i hi
    interval_cases i
    · exact m6
    · exact m7
  obtain ⟨g,mid⟩ := offset S gb gc (by decide) fb fc
    (fun e => m5 (e.mp m4)) (fun e => m7 (e.mpr m8))
  have left : Choice G (wing b) 1 := by
    apply prefixChoice S hg (by decide) (by decide) mid.ga.wing (by decide) (by decide)
    · intro i hi
      interval_cases i
      · exact ((turnMark S b 19 0).not.mpr m3)
    · exact ((turnMark S b 19 19).mpr m4)
    · exact ((turnMark S b 19 1).not.mpr m2)
  have right : Gap M (wing (g ∘ c)) 5 := by
    refine ⟨by decide,((turnMark S (g ∘ c) 19 0).mpr ((match_map S g (a:=c) 18).mpr m4)),?_,((turnMark S (g ∘ c) 19 4).mpr ((match_map S g (a:=c) 14).mpr m0))⟩
    intro i hi hj
    have : i ≤ 3 := by omega
    interval_cases i
    · exact ((turnMark S (g ∘ c) 19 1).not.mpr ((match_map S g (a:=c) 17).not.mpr m3))
    · exact ((turnMark S (g ∘ c) 19 2).not.mpr ((match_map S g (a:=c) 16).not.mpr m2))
    · exact ((turnMark S (g ∘ c) 19 3).not.mpr ((match_map S g (a:=c) 15).not.mpr m1))
  obtain ⟨_,rightHub⟩ := full S mid.gb.wing right
  exact narrow S H mid left rightHub (by decide) (by decide) (by decide) (by decide)

/-- MNNNNMNMNM. Overlap lengths 2, 3 and 3. -/
theorem fourOneOne (ga : Good G a)
    (m0 : Mark M a 0)
    (m1 : ¬ Mark M a 1)
    (m2 : ¬ Mark M a 2)
    (m3 : ¬ Mark M a 3)
    (m4 : ¬ Mark M a 4)
    (m5 : Mark M a 5)
    (_m6 : ¬ Mark M a 6)
    (m7 : Mark M a 7)
    (m8 : ¬ Mark M a 8)
    (m9 : Mark M a 9)
    : cycleGraph 64 ⊑ G := by
  have hg : Has G M 6 := by
    refine ⟨a,ga,by decide,m0,?_,m5⟩
    intro i hi hj
    have : i ≤ 4 := by omega
    interval_cases i
    · exact m1
    · exact m2
    · exact m3
    · exact m4
  let b := atIndex a 5
  have gb : Good G b := ga.atIndex _
  let c := flip (atIndex a 6)
  have gc : Good G c := (ga.atIndex 6).flip
  obtain ⟨g,mid⟩ := first S gb gc m5 ((turnMark S a 6 0).mpr m5) m7 ((turnMark S a 6 2).not.mpr m3)
  have left : Choice G (wing b) 3 := by
    apply suffixChoice S hg (by decide) (by decide) mid.ga.wing (by decide) (by decide)
    · intro i hi
      interval_cases i
      · exact ((turnMark S b 19 0).not.mpr m3)
      · exact ((turnMark S b 19 1).not.mpr m2)
      · exact ((turnMark S b 19 2).not.mpr m1)
    · exact ((turnMark S b 19 19).not.mpr m4)
    · exact ((turnMark S b 19 3).mpr m0)
  have right : Gap M (wing (g ∘ c)) 3 := by
    refine ⟨by decide,((turnMark S (g ∘ c) 19 0).mpr ((match_map S g (a:=c) 18).mpr ((turnMark S a 6 18).mpr m7))),?_,((turnMark S (g ∘ c) 19 2).mpr ((match_map S g (a:=c) 16).mpr ((turnMark S a 6 16).mpr m9)))⟩
    intro i hi hj
    have : i ≤ 1 := by omega
    interval_cases i
    · exact ((turnMark S (g ∘ c) 19 1).not.mpr ((match_map S g (a:=c) 17).not.mpr ((turnMark S a 6 17).not.mpr m8)))
  obtain ⟨_,rightHub⟩ := full S mid.gb.wing right
  exact narrow S H mid left rightHub (by decide) (by decide) (by decide) (by decide)

/-- MNNNNMNNNNM. Overlap lengths 3, 2 and 3. -/
theorem fourFour (ga : Good G a)
    (m0 : Mark M a 0)
    (m1 : ¬ Mark M a 1)
    (m2 : ¬ Mark M a 2)
    (m3 : ¬ Mark M a 3)
    (m4 : ¬ Mark M a 4)
    (m5 : Mark M a 5)
    (m6 : ¬ Mark M a 6)
    (m7 : ¬ Mark M a 7)
    (m8 : ¬ Mark M a 8)
    (m9 : ¬ Mark M a 9)
    (m10 : Mark M a 10)
    : cycleGraph 64 ⊑ G := by
  have hg : Has G M 6 := by
    refine ⟨a,ga,by decide,m0,?_,m5⟩
    intro i hi hj
    have : i ≤ 4 := by omega
    interval_cases i
    · exact m1
    · exact m2
    · exact m3
    · exact m4
  let b := atIndex a 6
  have gb : Good G b := ga.atIndex _
  let c := atIndex a 7
  have gc : Good G c := ga.atIndex _
  have fb : Free M b 3 := by
    intro i hi
    interval_cases i
    · exact m6
    · exact m7
    · exact m8
  have fc : Free M c 3 := by
    intro i hi
    interval_cases i
    · exact m7
    · exact m8
    · exact m9
  obtain ⟨g,mid⟩ := offset S gb gc (by decide) fb fc
    (fun e => m6 (e.mp m5)) (fun e => m9 (e.mpr m10))
  have left : Choice G (wing b) 2 := by
    apply prefixChoice S hg (by decide) (by decide) mid.ga.wing (by decide) (by decide)
    · intro i hi
      interval_cases i
      · exact ((turnMark S b 19 0).not.mpr m4)
      · exact ((turnMark S b 19 1).not.mpr m3)
    · exact ((turnMark S b 19 19).mpr m5)
    · exact ((turnMark S b 19 2).not.mpr m2)
  have right : Choice G (wing2 (g ∘ c)) 3 := by
    apply prefixChoice S hg (by decide) (by decide) mid.gb.wing2 (by decide) (by decide)
    · intro i hi
      interval_cases i
      · exact ((turnMark S (g ∘ c) 18 0).not.mpr ((match_map S g (a:=c) 17).not.mpr m4))
      · exact ((turnMark S (g ∘ c) 18 1).not.mpr ((match_map S g (a:=c) 16).not.mpr m3))
      · exact ((turnMark S (g ∘ c) 18 2).not.mpr ((match_map S g (a:=c) 15).not.mpr m2))
    · exact ((turnMark S (g ∘ c) 18 19).mpr ((match_map S g (a:=c) 18).mpr m5))
    · exact ((turnMark S (g ∘ c) 18 3).not.mpr ((match_map S g (a:=c) 14).not.mpr m1))
  exact wide S H mid left right (by decide) (by decide) (by decide) (by decide)

end Twenty.Ports.Run
#print axioms Twenty.Ports.Run.fourFour
