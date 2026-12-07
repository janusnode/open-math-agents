import Mathlib

/-! Exact finite unions of an embedded patch and one actual dodecagon.
Every old contact is recorded, and only unassigned cycle positions are fresh.
The extension embeds in the ambient graph without any fresh-neighbor premise. -/

namespace FullTurnCertificate
open SimpleGraph Function

def ExactContacts {U V : Type*} (f : U → V) (E : Fin 12 → V)
    (contact : Fin 12 → Option U) : Prop :=
  ∀ i u, contact i = some u ↔ E i = f u

/-- Every injectively labelled old patch gives a unique finite contact record. -/
theorem exists_exactContacts {U V : Type*} {f : U → V}
    (hf : Injective f) (E : Fin 12 → V) :
    ∃ contact : Fin 12 → Option U, ExactContacts f E contact := by
  classical
  let contact : Fin 12 → Option U := fun i =>
    if h : E i ∈ Set.range f then some (Classical.choose h) else none
  refine ⟨contact, ?_⟩
  intro i u
  by_cases h : E i ∈ Set.range f
  · simp only [contact, dif_pos h, Option.some.injEq]
    constructor
    · rintro rfl
      exact (Classical.choose_spec h).symm
    · intro he
      exact hf ((Classical.choose_spec h).trans he)
  · constructor
    · intro he
      simp only [contact, dif_neg h] at he
      cases he
    · intro he
      exact False.elim (h ⟨u, he.symm⟩)

abbrev ExtensionVertex {U : Type*} (contact : Fin 12 → Option U) :=
  U ⊕ {i : Fin 12 // contact i = none}

/-- An old contact uses its old label; every other position has its own fresh label. -/
def encode {U : Type*} (contact : Fin 12 → Option U) (i : Fin 12) :
    ExtensionVertex contact :=
  match h : contact i with
  | none => .inr ⟨i, h⟩
  | some u => .inl u

def realize {U V : Type*} {contact : Fin 12 → Option U}
    (f : U → V) (E : Fin 12 → V) : ExtensionVertex contact → V
  | .inl u => f u
  | .inr i => E i.val

theorem realize_encode {U V : Type*} {f : U → V} {E : Fin 12 → V}
    {contact : Fin 12 → Option U} (hc : ExactContacts f E contact) (i : Fin 12) :
    realize f E (encode contact i) = E i := by
  unfold encode
  split
  · rfl
  · rename_i u h
    exact ((hc i u).mp h).symm

/-- Exact contacts make the old/fresh union injective.  In particular, no old
contact can be silently replaced by a fresh vertex. -/
theorem realize_injective {U V : Type*} {f : U → V} {E : Fin 12 → V}
    {contact : Fin 12 → Option U} (hf : Injective f) (hE : Injective E)
    (hc : ExactContacts f E contact) : Injective (@realize U V contact f E) := by
  intro a b hab
  cases a with
  | inl u =>
    cases b with
    | inl v => exact congrArg Sum.inl (hf hab)
    | inr i =>
      have hs := (hc i.val u).mpr hab.symm
      rw [i.property] at hs
      cases hs
  | inr i =>
    cases b with
    | inl u =>
      have hs := (hc i.val u).mpr hab
      rw [i.property] at hs
      cases hs
    | inr j =>
      exact congrArg Sum.inr (Subtype.ext (hE hab))

theorem encode_injective {U V : Type*} {f : U → V} {E : Fin 12 → V}
    {contact : Fin 12 → Option U} (hE : Injective E)
    (hc : ExactContacts f E contact) : Injective (encode contact) := by
  intro i j hij
  apply hE
  rw [← realize_encode hc i, ← realize_encode hc j, hij]

/-- The finite union contains exactly the displayed old edges and the new
dodecagon edges.  Any extra ambient edges are harmless for subgraph witnesses. -/
def extensionGraph {U : Type*} (H : SimpleGraph U) (contact : Fin 12 → Option U) :
    SimpleGraph (ExtensionVertex contact) where
  Adj a b := a ≠ b ∧
    ((∃ u v, a = .inl u ∧ b = .inl v ∧ H.Adj u v) ∨
      ∃ i j, a = encode contact i ∧ b = encode contact j ∧ (cycleGraph 12).Adj i j)
  symm := ⟨by
    intro a b h
    refine ⟨h.1.symm, ?_⟩
    rcases h.2 with ⟨u,v,rfl,rfl,huv⟩ | ⟨i,j,rfl,rfl,hij⟩
    · exact Or.inl ⟨v,u,rfl,rfl,huv.symm⟩
    · exact Or.inr ⟨j,i,rfl,rfl,hij.symm⟩⟩
  loopless := ⟨by intro a h; exact h.1 rfl⟩

instance {U : Type*} [Fintype U] [DecidableEq U] (H : SimpleGraph U)
    [DecidableRel H.Adj] (contact : Fin 12 → Option U) :
    DecidableRel (extensionGraph H contact).Adj := by
  unfold extensionGraph
  infer_instance

/-- An exact finite extension is an actual subgraph of the ambient graph. -/
def realizationCopy {U V : Type*} {H : SimpleGraph U} {G : SimpleGraph V}
    (f : H.Copy G) (E : (cycleGraph 12).Copy G) {contact : Fin 12 → Option U}
    (hc : ExactContacts f E contact) : (extensionGraph H contact).Copy G where
  toHom := {
    toFun := realize f E
    map_rel' := by
      intro a b h
      rcases h.2 with ⟨u,v,rfl,rfl,huv⟩ | ⟨i,j,rfl,rfl,hij⟩
      · exact f.toHom.map_rel' huv
      · rw [realize_encode hc, realize_encode hc]
        exact E.toHom.map_rel' hij
  }
  injective' := realize_injective f.injective E.injective hc

/-- Universal-to-finite bridge.  Every actual new dodecagon has one exact
contact record and an injectively realized finite union.  No restriction is
placed on which old vertices it contacts. -/
theorem extend_copy {U V : Type*} {H : SimpleGraph U} {G : SimpleGraph V}
    (f : H.Copy G) (E : (cycleGraph 12).Copy G) :
    ∃ contact : Fin 12 → Option U, ExactContacts f E contact ∧
      ∃ F : (extensionGraph H contact).Copy G,
        (∀ u, F (.inl u) = f u) ∧ (∀ i, F (encode contact i) = E i) := by
  obtain ⟨contact,hc⟩ := exists_exactContacts f.injective E
  refine ⟨contact,hc,realizationCopy f E hc,?_,?_⟩
  · intro u; rfl
  · intro i; exact realize_encode hc i

/-- Exact contacts with a displayed old cycle, expressed entirely in finite
labels.  Every old cycle is constrained, including cycles away from the turn. -/
theorem mem_old_cycle_iff {U V : Type*} {H : SimpleGraph U} {G : SimpleGraph V}
    (f : H.Copy G) (E : (cycleGraph 12).Copy G) {contact : Fin 12 → Option U}
    (hc : ExactContacts f E contact) (A : (cycleGraph 12).Copy H) (i : Fin 12) :
    E i ∈ Set.range (f.comp A) ↔ ∃ j, contact i = some (A j) := by
  constructor
  · rintro ⟨j,hj⟩
    exact ⟨j,(hc i (A j)).mpr hj.symm⟩
  · rintro ⟨j,hj⟩
    exact ⟨j,((hc i (A j)).mp hj).symm⟩

#print axioms exists_exactContacts
#print axioms realize_injective
#print axioms extend_copy
#print axioms mem_old_cycle_iff
end FullTurnCertificate
