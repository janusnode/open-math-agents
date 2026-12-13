import G22Action
/-!
# Invariant directed edge labels from a trivial local action

Transport a labeling at one vertex by arbitrary automorphisms. The
stabilizer assumption makes the labels independent of the choice of
transport. Reversal gives an involution on the three labels.
-/
open SimpleGraph Function Finset
open Fin.NatCast
open scoped Classical
/- Adapted from the matching-action lemmas for girth fourteen. -/
namespace TwentyTwo.Ports
variable {V : Type} {G : SimpleGraph V}

def InverseType (f : Fin 3 → V → V) :=
  (∀ x i, f i (f i x) = x) ∨
    ((∀ x, f 0 (f 0 x) = x) ∧ (∀ x, f 1 (f 2 x) = x) ∧ ∀ x, f 2 (f 1 x) = x)

def Labelled (G : SimpleGraph V) :=
  ∃ f : Fin 3 → V → V,
    (∀ x, Injective (fun i => f i x)) ∧
    (∀ x i, G.Adj x (f i x)) ∧
    (∀ x y, ∃ g : G ≃g G, g x = y ∧ ∀ i z, g (f i z) = f i (g z)) ∧
    InverseType f

lemma reorder (s : Fin 3 → Fin 3) (h : Involutive s) :
    (∀ i, s i=i) ∨ ∃ p : Fin 3 → Fin 3, Injective p ∧
      s (p 0) = p 0 ∧ s (p 1) = p 2 ∧ s (p 2) = p 1 := by
  by_cases hh : ∀ i, s i=i
  · exact Or.inl hh
  push Not at hh
  obtain ⟨i,hi⟩ := hh
  have third : ∀ i j : Fin 3, j ≠ i → ∃ k : Fin 3, k ≠ i ∧ k ≠ j := by decide
  obtain ⟨k,hki,hkj⟩ := third i (s i) hi
  have hk : s k=k := by
    have tr : ∀ k i j t : Fin 3, k ≠ i → k ≠ j → j ≠ i →
        t ≠ i → t ≠ j → t=k := by decide
    exact tr k i (s i) (s k) hki hkj hi (fun he => hkj (by rw [← he,h k]))
      (h.injective.ne hki)
  have inj : ∀ a b c : Fin 3, a ≠ b → a ≠ c → c ≠ b → Injective ![a,b,c] := by decide
  exact Or.inr ⟨![k,i,s i],inj k i (s i) hki hkj hi,hk,rfl,h i⟩

variable [Fintype V] [DecidableRel G.Adj]

lemma enumerate (hd : ∀ x, G.degree x=3) (x : V) :
    ∃ f : Fin 3 → V, Injective f ∧ ∀ y, G.Adj x y ↔ ∃ i, f i = y := by
  let e : (G.neighborFinset x) ≃ Fin 3 := Fintype.equivFinOfCardEq (by
    rw [Fintype.card_coe,G.card_neighborFinset_eq_degree,hd])
  refine ⟨fun i => (e.symm i).val,fun i j h => e.symm.injective (Subtype.ext h),?_⟩
  intro y
  rw [← G.mem_neighborFinset]
  constructor
  · intro h
    exact ⟨e ⟨y,h⟩,by simp⟩
  · rintro ⟨i,rfl⟩
    exact (e.symm i).property

def Fixed (G : SimpleGraph V) :=
  ∀ x y, G.Adj x y → ∀ g : G ≃g G, g x=x → g y=y

def ArcTrans (G : SimpleGraph V) :=
  ∀ x u y v, G.Adj x u → G.Adj y v → ∃ g : G ≃g G, g x=y ∧ g u=v

theorem labelled (hd : ∀ x, G.degree x=3)
    (ht : ∀ x y, ∃ g : G ≃g G, g x=y) (x : V) (hfix : Fixed G) : Labelled G := by
  obtain ⟨l,hl,hne⟩ := enumerate hd x
  choose g hg using ht x
  let f := fun i z => g z (l i)
  have hf (z : V) : Injective (fun i => f i z) := (g z).injective.comp hl
  have adj (z w : V) : G.Adj z w ↔ ∃ i, f i z = w := by
    have hr : G.Adj x ((g z).symm w) ↔ G.Adj z w := by
      rw [← (g z).map_rel_iff]
      simp [hg]
    rw [← hr,hne]
    constructor
    · rintro ⟨i,he⟩
      exact ⟨i,by simp [f,he]⟩
    · rintro ⟨i,rfl⟩
      exact ⟨i,by simp [f]⟩
  have ha (z : V) (i : Fin 3) : G.Adj z (f i z) := (adj _ _).mpr ⟨i,rfl⟩
  have comm (a : G ≃g G) (i : Fin 3) (z : V) : a (f i z) = f i (a z) := by
    let b := ((g z).trans a).trans (g (a z)).symm
    have hb : b x=x := by
      change (g (a z)).symm (a (g z x))=x
      rw [hg]
      exact (g (a z)).injective (by simp [hg])
    have he := hfix x (l i) ((hne _).mpr ⟨i,rfl⟩) b hb
    change (g (a z)).symm (a (g z (l i))) = l i at he
    simpa [f] using congrArg (g (a z)) he
  have inv (i : Fin 3) : ∃ j, ∀ z, f j (f i z) = z := by
    obtain ⟨j,hj⟩ := (adj (f i x) x).mp (ha x i).symm
    refine ⟨j,?_⟩
    intro z
    have he := congrArg (g z) hj
    rw [comm,comm,hg] at he
    exact he
  choose s hs using inv
  have hss : Involutive s := by
    intro i
    apply hf x
    have he := hs (s i) (f i x)
    rw [hs i x] at he
    exact he
  have equivariant (p : Fin 3 → Fin 3) (z w : V) :
      ∃ a : G ≃g G, a z=w ∧ ∀ i t, a (f (p i) t)=f (p i) (a t) := by
    obtain ⟨a,ha'⟩ := ht z w
    exact ⟨a,ha',fun i => comm a (p i)⟩
  rcases reorder s hss with hid|⟨p,hp,h0,h1,h2⟩
  · refine ⟨f,hf,ha,equivariant id,Or.inl ?_⟩
    intro z i
    simpa only [hid] using hs i z
  · refine ⟨fun i => f (p i),fun z => (hf z).comp hp,fun z i => ha z (p i),equivariant p,
      Or.inr ⟨?_,?_,?_⟩⟩
    · intro z
      simpa only [h0] using hs (p 0) z
    · intro z
      simpa only [h2] using hs (p 2) z
    · intro z
      simpa only [h1] using hs (p 1) z

end TwentyTwo.Ports
