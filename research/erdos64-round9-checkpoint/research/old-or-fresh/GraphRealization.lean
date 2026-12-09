import OddLeafEvidence

/-! Bounded graph realization reused from the checked Janus R8 PatchData.
Only labels occurring on listed edges need to be injected. -/
namespace OldOrFresh
open SimpleGraph Function OddContact

theorem vertex_bound_of_edges {es : List (ℕ × ℕ)} {n z : ℕ}
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) (hz : z ∈ Vertices es) : z < n := by
  rcases hz with ⟨⟨u,v⟩,he,hz⟩
  obtain ⟨hu,hv,_⟩ := hb (u,v) he
  rcases hz with rfl | rfl
  · exact hu
  · exact hv

def boundedLabels (n : ℕ) (hn : 0 < n) (z : ℕ) : Fin n := ⟨z%n,Nat.mod_lt z hn⟩

def boundedEdgeRealization {n : ℕ} (hn : 0 < n) (es : List (ℕ × ℕ))
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    EdgeRealization es (natEdgeGraph n es) where
  labels := boundedLabels n hn
  injective := by
    intro x hx y hy hxy
    have hx' := vertex_bound_of_edges hb hx
    have hy' := vertex_bound_of_edges hb hy
    have he := congrArg Fin.val hxy
    change x%n = y%n at he
    simpa only [Nat.mod_eq_of_lt hx',Nat.mod_eq_of_lt hy'] using he
  adjacent := by
    intro u v huv
    obtain ⟨hu,hv,hne⟩ := hb (u,v) huv
    change boundedLabels n hn u ≠ boundedLabels n hn v ∧
      (((boundedLabels n hn u).val,(boundedLabels n hn v).val) ∈ es ∨
       ((boundedLabels n hn v).val,(boundedLabels n hn u).val) ∈ es)
    refine ⟨?_,Or.inl ?_⟩
    · intro he
      apply hne
      have he' := congrArg Fin.val he
      simpa only [boundedLabels,Nat.mod_eq_of_lt hu,Nat.mod_eq_of_lt hv] using he'
    · simpa only [boundedLabels,Nat.mod_eq_of_lt hu,Nat.mod_eq_of_lt hv] using huv

def mapRealization {U V : Type*} {H : SimpleGraph U} {G : SimpleGraph V}
    {es : List (ℕ × ℕ)} (R : EdgeRealization es H) (f : H.Copy G) : EdgeRealization es G where
  labels u := f (R.labels u)
  injective := by
    intro u hu v hv he
    exact R.injective hu hv (f.injective he)
  adjacent u v huv := f.toHom.map_rel' (R.adjacent u v huv)

def realizationOfCopy {n : ℕ} {V : Type*} {G : SimpleGraph V}
    (hn : 0 < n) (es : List (ℕ × ℕ))
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2)
    (f : (natEdgeGraph n es).Copy G) : EdgeRealization es G :=
  mapRealization (boundedEdgeRealization hn es hb) f

#print axioms realizationOfCopy
end OldOrFresh
