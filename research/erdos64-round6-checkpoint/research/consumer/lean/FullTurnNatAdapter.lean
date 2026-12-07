import FullTurnPatchBridge

/-! Nat labels for compact finite edge-list certificates.  Old vertices have
labels below n and fresh cycle positions have labels n+i.  The realization is
injective on active labels; no claim is made about padding or inactive labels. -/

namespace FullTurnCertificate
open SimpleGraph Function

def vertexLabel {n : ℕ} {contact : Fin 12 → Option (Fin n)} :
    ExtensionVertex contact → ℕ
  | .inl u => u.val
  | .inr i => n+i.val.val

theorem vertexLabel_injective {n : ℕ} {contact : Fin 12 → Option (Fin n)} :
    Injective (@vertexLabel n contact) := by
  intro a b hab
  cases a with
  | inl u =>
    cases b with
    | inl v => exact congrArg Sum.inl (Fin.ext hab)
    | inr i =>
      change u.val=n+i.val.val at hab
      have hu := u.isLt
      omega
  | inr i =>
    cases b with
    | inl u =>
      change n+i.val.val=u.val at hab
      have hu := u.isLt
      omega
    | inr j =>
      change n+i.val.val=n+j.val.val at hab
      exact congrArg Sum.inr (Subtype.ext (Fin.ext (by omega)))

noncomputable def natRealization {n : ℕ} {V : Type*}
    (contact : Fin 12 → Option (Fin n)) (f : Fin n → V) (E : Fin 12 → V) (z : ℕ) : V :=
  if h : z∈Set.range (@vertexLabel n contact) then
    realize f E (Classical.choose h) else E 0

theorem natRealization_label {n : ℕ} {V : Type*}
    {contact : Fin 12 → Option (Fin n)} (f : Fin n → V) (E : Fin 12 → V)
    (a : ExtensionVertex contact) :
    natRealization contact f E (vertexLabel a)=realize f E a := by
  classical
  have h : vertexLabel a∈Set.range (@vertexLabel n contact) := ⟨a,rfl⟩
  have ha : Classical.choose h=a := vertexLabel_injective (Classical.choose_spec h)
  simp only [natRealization,dif_pos h,ha]

/-- Active Nat labels realize injectively.  A certificate only needs its edge
endpoints to belong to this active set. -/
theorem natRealization_injOn {n : ℕ} {V : Type*}
    {contact : Fin 12 → Option (Fin n)} {f : Fin n → V} {E : Fin 12 → V}
    (hf : Injective f) (hE : Injective E) (hc : ExactContacts f E contact) :
    Set.InjOn (natRealization contact f E) (Set.range (@vertexLabel n contact)) := by
  rintro x ⟨a,rfl⟩ y ⟨b,rfl⟩ hab
  rw [natRealization_label,natRealization_label] at hab
  exact congrArg vertexLabel (realize_injective hf hE hc hab)

def cycleLabel {n : ℕ} (contact : Fin 12 → Option (Fin n)) (i : Fin 12) : ℕ :=
  match contact i with
  | none => n+i.val
  | some u => u.val

theorem vertexLabel_encode {n : ℕ} (contact : Fin 12 → Option (Fin n)) (i : Fin 12) :
    vertexLabel (encode contact i)=cycleLabel contact i := by
  unfold encode cycleLabel
  split <;> simp_all [vertexLabel]

theorem natRealization_old {n : ℕ} {V : Type*}
    {contact : Fin 12 → Option (Fin n)} (f : Fin n → V) (E : Fin 12 → V) (u : Fin n) :
    @natRealization n V contact f E u.val=f u :=
  natRealization_label f E (.inl u)

theorem natRealization_new {n : ℕ} {V : Type*}
    {contact : Fin 12 → Option (Fin n)} {f : Fin n → V} {E : Fin 12 → V}
    (hc : ExactContacts f E contact) (i : Fin 12) :
    natRealization contact f E (cycleLabel contact i)=E i := by
  rw [←vertexLabel_encode contact i,natRealization_label]
  exact realize_encode hc i

theorem old_label_active {n : ℕ} {contact : Fin 12 → Option (Fin n)} (u : Fin n) :
    u.val∈Set.range (@vertexLabel n contact) := ⟨.inl u,rfl⟩

theorem cycle_label_active {n : ℕ} (contact : Fin 12 → Option (Fin n)) (i : Fin 12) :
    cycleLabel contact i∈Set.range (@vertexLabel n contact) :=
  ⟨encode contact i,vertexLabel_encode contact i⟩

/-- The adapter supplies exactly the realization API used by finite edge-list
witness semantics: actual old/new edges and injectivity on every active code. -/
theorem nat_extension_realization {n : ℕ} {V : Type*}
    {H : SimpleGraph (Fin n)} {G : SimpleGraph V}
    (f : H.Copy G) (E : (cycleGraph 12).Copy G)
    {contact : Fin 12 → Option (Fin n)} (hc : ExactContacts f E contact) :
    ∃ F : ℕ → V,
      Set.InjOn F (Set.range (@vertexLabel n contact)) ∧
      (∀ u : Fin n, F u.val=f u) ∧
      (∀ i : Fin 12, F (cycleLabel contact i)=E i) ∧
      (∀ u v : Fin n, H.Adj u v → G.Adj (F u.val) (F v.val)) ∧
      (∀ i j : Fin 12, (cycleGraph 12).Adj i j →
        G.Adj (F (cycleLabel contact i)) (F (cycleLabel contact j))) := by
  refine ⟨natRealization contact f E,natRealization_injOn f.injective E.injective hc,
    natRealization_old f E,natRealization_new hc,?_,?_⟩
  · intro u v huv
    rw [natRealization_old,natRealization_old]
    exact f.toHom.map_rel' huv
  · intro i j hij
    rw [natRealization_new hc,natRealization_new hc]
    exact E.toHom.map_rel' hij

#print axioms natRealization_injOn
#print axioms nat_extension_realization
end FullTurnCertificate
