import FullTurnCoverageBridge
import FullTurnWitnesses
import ThetaTwoCoverage

/-! The actual initial theta2 union together with the third neighbor at its
middle vertex.  All22 labels are injectively realized; label21 is proved
outside BOTH old cycles, rather than postulated fresh. -/

namespace FullTurnCertificate
open SimpleGraph Function
open Fin.NatCast

def initialAIndex (i : Fin 12) : Fin 22 := ⟨i.val,by omega⟩

def initialBIndex (i : Fin 12) : Fin 22 :=
  if i.val≤2 then ⟨i.val,by omega⟩ else ⟨i.val+9,by omega⟩

def initialThetaTwoEdges : List (ℕ×ℕ) :=
  (List.finRange 12).map (fun i => ((initialAIndex i).val,(initialAIndex (i+1)).val)) ++
  (List.finRange 12).map (fun i => ((initialBIndex i).val,(initialBIndex (i+1)).val)) ++
  [(1,21)]

def initialThetaTwoGraph : SimpleGraph (Fin 22) :=
  .fromRel (fun u v => (u.val,v.val)∈initialThetaTwoEdges)

instance : DecidableRel initialThetaTwoGraph.Adj := by
  unfold initialThetaTwoGraph
  infer_instance

private theorem initialA_inj : Injective initialAIndex := by
  intro i j h
  exact Fin.ext (congrArg (fun x : Fin 22 => x.val) h)

private theorem initialB_inj : Injective initialBIndex := by decide

private theorem initialA_adj : ∀ i : Fin 12,
    initialThetaTwoGraph.Adj (initialAIndex i) (initialAIndex (i+1)) := by decide

private theorem initialB_adj : ∀ i : Fin 12,
    initialThetaTwoGraph.Adj (initialBIndex i) (initialBIndex (i+1)) := by decide

def initialA : (cycleGraph 12).Copy initialThetaTwoGraph :=
  copyOfNext initialThetaTwoGraph initialAIndex initialA_inj initialA_adj

def initialB : (cycleGraph 12).Copy initialThetaTwoGraph :=
  copyOfNext initialThetaTwoGraph initialBIndex initialB_inj initialB_adj

private theorem third_neighbor_not_on_cycle {V : Type*} {G : SimpleGraph V}
    (hmin : ∀ v (q : G.Walk v v), q.IsCycle → 12≤q.length)
    (C : (cycleGraph 12).Copy G) {w : V}
    (hw : G.Adj (C 1) w) (h0 : w≠C 0) (h2 : w≠C 2) :
    w∉Set.range C := by
  rintro ⟨i,hi⟩
  have hadj : (cycleGraph 12).Adj 1 i :=
    (ThetaSixNoFourth.copy_adj_iff hmin C 1 i).mp (by simpa [hi] using hw)
  have hfinite : ∀ i : Fin 12, (cycleGraph 12).Adj 1 i → i=0 ∨ i=2 := by decide
  rcases hfinite i hadj with rfl | rfl
  · exact h0 hi.symm
  · exact h2 hi.symm

private theorem exists_middle_third_neighbor {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v=3) (A : (cycleGraph 12).Copy G) :
    ∃ w, G.Adj (A 1) w ∧ w≠A 0 ∧ w≠A 2 := by
  classical
  have h02 : A 0≠A 2 := fun h => (by decide : (0 : Fin 12)≠2) (A.injective h)
  by_contra hn
  have hsub : G.neighborFinset (A 1) ⊆ ({A 0,A 2} : Finset V) := by
    intro w hw
    have hw' : w=A 0 ∨ w=A 2 := by
      by_contra h
      have hh := not_or.mp h
      exact hn ⟨w,(G.mem_neighborFinset _ _).mp hw,hh.1,hh.2⟩
    simpa only [Finset.mem_insert,Finset.mem_singleton] using hw'
  have hle := Finset.card_le_card hsub
  have hc : (G.neighborFinset (A 1)).card=3 := hdeg (A 1)
  have hd : ({A 0,A 2} : Finset V).card=2 := by simp [h02]
  omega

private def initialRealize {V : Type*} {G : SimpleGraph V}
    (A B : (cycleGraph 12).Copy G) (w : V) (u : Fin 22) : V :=
  if h : u.val<12 then A ⟨u.val,h⟩
  else if h : u.val<21 then B ⟨u.val-9,by omega⟩ else w

private theorem initialRealize_A {V : Type*} {G : SimpleGraph V}
    (A B : (cycleGraph 12).Copy G) (w : V) (i : Fin 12) :
    initialRealize A B w (initialAIndex i)=A i := by
  simp [initialRealize,initialAIndex,i.isLt]

private theorem initialRealize_B {V : Type*} {G : SimpleGraph V}
    (A B : (cycleGraph 12).Copy G) (w : V)
    (heq : ∀ i : Fin 12, i.val≤2 → A i=B i) (i : Fin 12) :
    initialRealize A B w (initialBIndex i)=B i := by
  by_cases hi : i.val≤2
  · simpa only [initialBIndex,if_pos hi,initialAIndex] using
      (initialRealize_A A B w i).trans (heq i hi)
  · have hi12 : ¬ i.val+9<12 := by omega
    have hi21 : i.val+9<21 := by omega
    simp [initialBIndex,hi,initialRealize,hi12,hi21]

private theorem initialRealize_w {V : Type*} {G : SimpleGraph V}
    (A B : (cycleGraph 12).Copy G) (w : V) :
    initialRealize A B w 21=w := by simp [initialRealize]

private theorem initialRealize_cases {V : Type*} {G : SimpleGraph V}
    (A B : (cycleGraph 12).Copy G) (w : V)
    (heq : ∀ i : Fin 12, i.val≤2 → A i=B i) (u : Fin 22) :
    (∃ i : Fin 12, u=initialAIndex i ∧ initialRealize A B w u=A i) ∨
    (∃ i : Fin 12, 2 < i.val ∧ u=initialBIndex i ∧ initialRealize A B w u=B i) ∨
    (u=21 ∧ initialRealize A B w u=w) := by
  by_cases h12 : u.val<12
  · left
    refine ⟨⟨u.val,h12⟩,rfl,?_⟩
    exact initialRealize_A A B w ⟨u.val,h12⟩
  · by_cases h21 : u.val<21
    · right; left
      let i : Fin 12 := ⟨u.val-9,by omega⟩
      have hi : 2 < i.val := by dsimp [i]; omega
      have hu : u=initialBIndex i := by
        apply Fin.ext
        simp only [initialBIndex,if_neg (by omega : ¬ i.val≤2)]
        dsimp [i]
        omega
      exact ⟨i,hi,hu,hu ▸ initialRealize_B A B w heq i⟩
    · right; right
      have hu : u=21 := Fin.ext (by have := u.isLt; omega)
      exact ⟨hu,hu ▸ initialRealize_w A B w⟩

private theorem initialRealize_inj {V : Type*} {G : SimpleGraph V}
    (A B : (cycleGraph 12).Copy G) (w : V)
    (hmem : ∀ i : Fin 12, A i∈Set.range B ↔ i.val≤2)
    (heq : ∀ i : Fin 12, i.val≤2 → A i=B i)
    (hwA : w∉Set.range A) (hwB : w∉Set.range B) :
    Injective (initialRealize A B w) := by
  intro u v huv
  rcases initialRealize_cases A B w heq u with ⟨i,rfl,hi⟩ | ⟨i,hi2,rfl,hi⟩ | ⟨rfl,hi⟩
  · rcases initialRealize_cases A B w heq v with ⟨j,rfl,hj⟩ | ⟨j,hj2,rfl,hj⟩ | ⟨rfl,hj⟩
    · exact congrArg initialAIndex (A.injective (hi.symm.trans (huv.trans hj)))
    · have hij : A i=B j := hi.symm.trans (huv.trans hj)
      have hi2 := (hmem i).mp ⟨j,hij.symm⟩
      have he : i=j := B.injective ((heq i hi2).symm.trans hij)
      subst j
      omega
    · exact False.elim (hwA ⟨i,hi.symm.trans (huv.trans hj)⟩)
  · rcases initialRealize_cases A B w heq v with ⟨j,rfl,hj⟩ | ⟨j,hj2,rfl,hj⟩ | ⟨rfl,hj⟩
    · have hij : A j=B i := (hi.symm.trans (huv.trans hj)).symm
      have hj2 := (hmem j).mp ⟨i,hij.symm⟩
      have he : j=i := B.injective ((heq j hj2).symm.trans hij)
      subst j
      omega
    · exact congrArg initialBIndex (B.injective (hi.symm.trans (huv.trans hj)))
    · exact False.elim (hwB ⟨i,hi.symm.trans (huv.trans hj)⟩)
  · rcases initialRealize_cases A B w heq v with ⟨j,rfl,hj⟩ | ⟨j,hj2,rfl,hj⟩ | ⟨rfl,hj⟩
    · exact False.elim (hwA ⟨j,(hi.symm.trans (huv.trans hj)).symm⟩)
    · exact False.elim (hwB ⟨j,(hi.symm.trans (huv.trans hj)).symm⟩)
    · rfl

private theorem initialRealize_direct_edge {V : Type*} {G : SimpleGraph V}
    (A B : (cycleGraph 12).Copy G) (w : V)
    (heq : ∀ i : Fin 12, i.val≤2 → A i=B i) (hw : G.Adj (A 1) w)
    (u v : Fin 22) (h : (u.val,v.val)∈initialThetaTwoEdges) :
    G.Adj (initialRealize A B w u) (initialRealize A B w v) := by
  simp only [initialThetaTwoEdges,List.mem_append,List.mem_singleton] at h
  rcases h with (h | h) | h
  · obtain ⟨i,_,hi⟩ := List.mem_map.mp h
    have hu : u=initialAIndex i := Fin.ext (congrArg Prod.fst hi).symm
    have hv : v=initialAIndex (i+1) := Fin.ext (congrArg Prod.snd hi).symm
    rw [hu,hv,initialRealize_A,initialRealize_A]
    exact A.toHom.map_rel' (by decide +revert)
  · obtain ⟨i,_,hi⟩ := List.mem_map.mp h
    have hu : u=initialBIndex i := Fin.ext (congrArg Prod.fst hi).symm
    have hv : v=initialBIndex (i+1) := Fin.ext (congrArg Prod.snd hi).symm
    rw [hu,hv,initialRealize_B A B w heq,initialRealize_B A B w heq]
    exact B.toHom.map_rel' (by decide +revert)
  · have hu : u=1 := Fin.ext (congrArg Prod.fst h)
    have hv : v=21 := Fin.ext (congrArg Prod.snd h)
    subst u; subst v
    simpa only [show (1 : Fin 22)=initialAIndex 1 from rfl,
      initialRealize_A,initialRealize_w] using hw

/-- The theta union and its actual middle third neighbor form the displayed
22-vertex finite patch. Extra ambient edges are allowed. -/
theorem initialThetaTwo_copy {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v=3)
    (hmin : ∀ v (q : G.Walk v v), q.IsCycle → 12≤q.length)
    (htheta : DodecagonTheta.CleanTheta G 2) :
    Nonempty (initialThetaTwoGraph.Copy G) := by
  classical
  obtain ⟨A,B,hmem,heq⟩ := htheta
  obtain ⟨w,hw,hw0,hw2⟩ := exists_middle_third_neighbor G hdeg A
  have hwA : w∉Set.range A := third_neighbor_not_on_cycle hmin A hw hw0 hw2
  have hwB : w∉Set.range B := third_neighbor_not_on_cycle hmin B
    (by rw [←heq 1 (by decide)]; exact hw)
    (by rw [←heq 0 (by decide)]; exact hw0)
    (by rw [←heq 2 (by decide)]; exact hw2)
  refine ⟨{
    toHom := {
      toFun := initialRealize A B w
      map_rel' := ?_
    }
    injective' := initialRealize_inj A B w hmem heq hwA hwB
  }⟩
  intro u v huv
  rcases (show u≠v ∧ ((u.val,v.val)∈initialThetaTwoEdges ∨
    (v.val,u.val)∈initialThetaTwoEdges) from huv).2 with h | h
  · exact initialRealize_direct_edge A B w heq hw u v h
  · exact (initialRealize_direct_edge A B w heq hw v u h).symm

/-! The only symmetry used in the initial normalization swaps the two
nonshared arms and fixes every shared vertex and the pendant label. -/

def initialSwap (u : Fin 22) : Fin 22 :=
  if u.val≤2 then u
  else if h : u.val<12 then ⟨u.val+9,by omega⟩
  else if h : u.val<21 then ⟨u.val-9,by omega⟩ else u

private theorem initialSwap_inj : Injective initialSwap := by decide

private theorem initialSwap_adj : ∀ u v : Fin 22,
    initialThetaTwoGraph.Adj u v →
      initialThetaTwoGraph.Adj (initialSwap u) (initialSwap v) := by decide

def initialSwapCopy : initialThetaTwoGraph.Copy initialThetaTwoGraph where
  toHom := {
    toFun := initialSwap
    map_rel' := initialSwap_adj _ _
  }
  injective' := initialSwap_inj

/-- Full turn coverage supplies a first new dodecagon through0-1-21.
Swapping only the two initial arms lets its other neighbor at0 be label11.
No contact anywhere else is restricted or assumed fresh. -/
theorem initialThetaTwo_normalized {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v=3)
    (hmin : ∀ v (q : G.Walk v v), q.IsCycle → 12≤q.length)
    (htheta : DodecagonTheta.CleanTheta G 2)
    (hcover : FullTurnCoverage G) :
    ∃ f : initialThetaTwoGraph.Copy G, ∃ C : (cycleGraph 12).Copy G,
      C 0=f 0 ∧ C 1=f 1 ∧ C 2=f 21 ∧ C 11=f 11 := by
  classical
  obtain ⟨f⟩ := initialThetaTwo_copy G hdeg hmin htheta
  obtain ⟨C,h0,h1,h2⟩ := hcover (f 0) (f 1) (f 21)
    (f.toHom.map_rel' (by decide)) (f.toHom.map_rel' (by decide))
    (fun h => (by decide : (0 : Fin 22)≠21) (f.injective h))
  have hN : G.neighborFinset (f 0)={f 1,f 11,f 20} := by
    apply ThetaTwoCoverage.neighborFinset_of_three hdeg
    · exact f.toHom.map_rel' (by decide)
    · exact f.toHom.map_rel' (by decide)
    · exact f.toHom.map_rel' (by decide)
    · intro h; exact (by decide : (1 : Fin 22)≠11) (f.injective h)
    · intro h; exact (by decide : (1 : Fin 22)≠20) (f.injective h)
    · intro h; exact (by decide : (11 : Fin 22)≠20) (f.injective h)
  have hm : C 11∈G.neighborFinset (f 0) := by
    apply (G.mem_neighborFinset _ _).mpr
    rw [←h0]
    exact C.toHom.map_rel' (by decide)
  rw [hN] at hm
  simp only [Finset.mem_insert,Finset.mem_singleton] at hm
  rcases hm with hm | hm | hm
  · have he : (11 : Fin 12)=1 := C.injective (hm.trans h1.symm)
    exact False.elim ((by decide : (11 : Fin 12)≠1) he)
  · exact ⟨f,C,h0,h1,h2,hm⟩
  · refine ⟨f.comp initialSwapCopy,C,?_,?_,?_,?_⟩
    · change C 0=f (initialSwap 0)
      simpa [initialSwap] using h0
    · change C 1=f (initialSwap 1)
      simpa [initialSwap] using h1
    · change C 2=f (initialSwap 21)
      simpa [initialSwap] using h2
    · change C 11=f (initialSwap 11)
      simpa [initialSwap] using hm

theorem initial_named_faces_cover : ∀ u : Fin 22,
    (∃ i : Fin 12, initialA i=u) ∨ (∃ i : Fin 12, initialB i=u) ∨ u=21 := by
  decide

theorem initial_turn_missing_A :
    ¬ ((0 : Fin 22)∈Set.range initialA ∧ (1 : Fin 22)∈Set.range initialA ∧
      (21 : Fin 22)∈Set.range initialA) := by decide

theorem initial_turn_missing_B :
    ¬ ((0 : Fin 22)∈Set.range initialB ∧ (1 : Fin 22)∈Set.range initialB ∧
      (21 : Fin 22)∈Set.range initialB) := by decide

#print axioms initialThetaTwo_copy
#print axioms initialThetaTwo_normalized
#print axioms initial_named_faces_cover
end FullTurnCertificate
