import InitialThetaFiveCoordinates
import InitialRealizationCodes
import InitialPatchModelsStandalone

namespace InitialThetaFiveGeometry
open SimpleGraph Function ThetaFiveMissing.InitialPatches ThetaFiveMissing.InitialCodes
open Fin.NatCast

abbrev Code := Fin 3 × Fin 12

def readCode {V : Type*} {G : SimpleGraph V} (T : OrientedThird G) (x : Code) : V :=
  if x.1 = 0 then T.A x.2 else if x.1 = 1 then T.B x.2 else T.D x.2

def CodeEq (c : Fin 3) (x y : Code) : Prop :=
  if x.1 = 0 then
    if y.1 = 0 then x.2 = y.2
    else if y.1 = 1 then x.2 = y.2 ∧ x.2.val ≤ 5
    else (x.2.val ≤ commonLength c ∨ 12-outerLength c ≤ x.2.val) ∧ y.2 = 1-x.2
  else if x.1 = 1 then
    if y.1 = 0 then y.2 = x.2 ∧ y.2.val ≤ 5
    else if y.1 = 1 then x.2 = y.2
    else x.2.val ≤ commonLength c ∧ y.2 = 1-x.2
  else
    if y.1 = 0 then (y.2.val ≤ commonLength c ∨ 12-outerLength c ≤ y.2.val) ∧ x.2 = 1-y.2
    else if y.1 = 1 then y.2.val ≤ commonLength c ∧ x.2 = 1-y.2
    else x.2 = y.2

instance (c : Fin 3) (x y : Code) : Decidable (CodeEq c x y) := by
  unfold CodeEq
  infer_instance

theorem readCode_eq_iff {V : Type*} {G : SimpleGraph V}
    (hmin : ∀ v (r : G.Walk v v), r.IsCycle → 12 ≤ r.length)
    (T : OrientedThird G) (c : Fin 3)
    (hpat : PrefixPattern T (commonLength c) (outerLength c)) (x y : Code) :
    readCode T x = readCode T y ↔ CodeEq c x y := by
  rcases x with ⟨x,a⟩
  rcases y with ⟨y,b⟩
  fin_cases x <;> fin_cases y
  · change T.A a = T.A b ↔ a = b
    exact T.A.injective.eq_iff
  · change T.A a = T.B b ↔ a = b ∧ a.val ≤ 5
    exact overlap_AB_iff T a b
  · change T.A a = T.D b ↔ (a.val ≤ commonLength c ∨ 12-outerLength c ≤ a.val) ∧ b = 1-a
    exact overlap_A_iff hmin T c hpat a b
  · change T.B a = T.A b ↔ b = a ∧ b.val ≤ 5
    exact eq_comm.trans (overlap_AB_iff T b a)
  · change T.B a = T.B b ↔ a = b
    exact T.B.injective.eq_iff
  · change T.B a = T.D b ↔ a.val ≤ commonLength c ∧ b = 1-a
    exact overlap_B_iff hmin T c hpat a b
  · change T.D a = T.A b ↔ (b.val ≤ commonLength c ∨ 12-outerLength c ≤ b.val) ∧ a = 1-b
    exact eq_comm.trans (overlap_A_iff hmin T c hpat b a)
  · change T.D a = T.B b ↔ b.val ≤ commonLength c ∧ a = 1-b
    exact eq_comm.trans (overlap_B_iff hmin T c hpat b a)
  · change T.D a = T.D b ↔ a = b
    exact T.D.injective.eq_iff

def CodeEdge (c : Fin 3) (x y : Code) : Prop :=
  ∃ t : Fin 3, ∃ a b : Fin 12,
    CodeEq c x (t,a) ∧ CodeEq c y (t,b) ∧ (cycleGraph 12).Adj a b

instance (c : Fin 3) (x y : Code) : Decidable (CodeEdge c x y) := by
  unfold CodeEdge
  infer_instance

/-- A finite code table is checked only for its own local edges and distinct
labels; the geometry supplies its actual vertex identifications in G. -/
def copyOfCodes {V : Type*} {G : SimpleGraph V}
    (hmin : ∀ v (r : G.Walk v v), r.IsCycle → 12 ≤ r.length)
    (T : OrientedThird G) (c : Fin 3)
    (hpat : PrefixPattern T (commonLength c) (outerLength c))
    {n : ℕ} (H : SimpleGraph (Fin n)) (codes : Fin n → Code)
    (hinj : ∀ a b, CodeEq c (codes a) (codes b) → a = b)
    (hedges : ∀ a b, H.Adj a b → CodeEdge c (codes a) (codes b)) : H.Copy G where
  toHom := {
    toFun := fun a => readCode T (codes a)
    map_rel' := by
      intro x y hxy
      obtain ⟨t,a,b,hx,hy,hab⟩ := hedges x y hxy
      have hx' := (readCode_eq_iff hmin T c hpat (codes x) (t,a)).mpr hx
      have hy' := (readCode_eq_iff hmin T c hpat (codes y) (t,b)).mpr hy
      rw [hx',hy']
      fin_cases t
      · exact T.A.toHom.map_rel' hab
      · exact T.B.toHom.map_rel' hab
      · exact T.D.toHom.map_rel' hab
  }
  injective' := by
    intro a b he
    exact hinj a b ((readCode_eq_iff hmin T c hpat (codes a) (codes b)).mp he)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def copyPrefix12 {V : Type*} {G : SimpleGraph V}
    (hmin : ∀ v (r : G.Walk v v), r.IsCycle → 12 ≤ r.length)
    (T : OrientedThird G) (hpat : PrefixPattern T 1 2) : Prefix12.graph.Copy G :=
  copyOfCodes hmin T 0 hpat Prefix12.graph prefix12 (by decide) (by decide)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def copyPrefix14 {V : Type*} {G : SimpleGraph V}
    (hmin : ∀ v (r : G.Walk v v), r.IsCycle → 12 ≤ r.length)
    (T : OrientedThird G) (hpat : PrefixPattern T 1 4) : Prefix14.graph.Copy G :=
  copyOfCodes hmin T 1 hpat Prefix14.graph prefix14 (by decide) (by decide)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def copyPrefix32 {V : Type*} {G : SimpleGraph V}
    (hmin : ∀ v (r : G.Walk v v), r.IsCycle → 12 ≤ r.length)
    (T : OrientedThird G) (hpat : PrefixPattern T 3 2) : Prefix32.graph.Copy G :=
  copyOfCodes hmin T 2 hpat Prefix32.graph prefix32 (by decide) (by decide)

/-- Complete initial classification with every ambient assumption visible.
The original three-support premise is retained explicitly. -/
theorem initial_three_seed_copies {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v = 3)
    (hvt : ∀ x y, ∃ g : G ≃g G, g x = y)
    (hmin : ∀ v (q : G.Walk v v), q.IsCycle → 12 ≤ q.length)
    (hmissing : MissingCoverage G) (htheta : DodecagonTheta.CleanTheta G 5)
    (htriple : OriginalTriple G) :
    Nonempty (Prefix12.graph.Copy G) ∨ Nonempty (Prefix14.graph.Copy G) ∨ Nonempty (Prefix32.graph.Copy G) := by
  obtain ⟨T,h⟩ := initial_three_patterns G hdeg hvt hmin hmissing htheta htriple
  rcases h with h | h | h
  · exact Or.inl ⟨copyPrefix12 hmin T h⟩
  · exact Or.inr (Or.inl ⟨copyPrefix14 hmin T h⟩)
  · exact Or.inr (Or.inr ⟨copyPrefix32 hmin T h⟩)

#print axioms readCode_eq_iff
#print axioms copyOfCodes
#print axioms copyPrefix12
#print axioms copyPrefix14
#print axioms copyPrefix32
#print axioms initial_three_seed_copies
end InitialThetaFiveGeometry
