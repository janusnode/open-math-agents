import Mathlib

namespace CleanDodecagonChain
open SimpleGraph Function

abbrev Region := Fin 12 ⊕ (Fin 10 ⊕ Fin 10)

def inner (i : Fin 10) : Fin 12 := ⟨i.val + 2, by omega⟩
lemma inner_injective : Injective inner := by decide
lemma inner_ne_attachment : ∀ i, inner i ≠ 0 ∧ inner i ≠ 1 := by decide

def vertex {V : Type*} {G : SimpleGraph V}
    (c a b : (cycleGraph 12).Copy G) : Region → V
  | .inl i => c i
  | .inr (.inl i) => a (inner i)
  | .inr (.inr i) => b (inner i)

lemma vertex_injective {V : Type*} {G : SimpleGraph V}
    (c a b : (cycleGraph 12).Copy G)
    (hac : ∀ i j, a i = c j → i = 0 ∨ i = 1)
    (hbc : ∀ i j, b i = c j → i = 0 ∨ i = 1)
    (hab : ∀ i j, a i ≠ b j) : Injective (vertex c a b) := by
  intro r s h
  cases r with
  | inl i =>
    cases s with
    | inl j => exact congrArg Sum.inl (c.injective h)
    | inr s =>
      cases s with
      | inl j =>
        exfalso
        rcases hac _ _ h.symm with hj | hj
        · exact (inner_ne_attachment j).1 hj
        · exact (inner_ne_attachment j).2 hj
      | inr j =>
        exfalso
        rcases hbc _ _ h.symm with hj | hj
        · exact (inner_ne_attachment j).1 hj
        · exact (inner_ne_attachment j).2 hj
  | inr r =>
    cases r with
    | inl i =>
      cases s with
      | inl j =>
        exfalso
        rcases hac _ _ h with hi | hi
        · exact (inner_ne_attachment i).1 hi
        · exact (inner_ne_attachment i).2 hi
      | inr s =>
        cases s with
        | inl j =>
          exact congrArg (fun k => Sum.inr (Sum.inl k))
            (inner_injective (a.injective h))
        | inr j => exact False.elim (hab _ _ h)
    | inr i =>
      cases s with
      | inl j =>
        exfalso
        rcases hbc _ _ h with hi | hi
        · exact (inner_ne_attachment i).1 hi
        · exact (inner_ne_attachment i).2 hi
      | inr s =>
        cases s with
        | inl j => exact False.elim (hab _ _ h.symm)
        | inr j =>
          exact congrArg (fun k => Sum.inr (Sum.inr k))
            (inner_injective (b.injective h))

-- Central cycle vertices 0,1 are the first shared edge, and 2,3 the second.
-- The outside faces are traversed in reverse along their other eleven edges.
def order : Fin 32 → Region :=
  ![.inl 0, .inr (.inl 9), .inr (.inl 8), .inr (.inl 7), .inr (.inl 6),
    .inr (.inl 5), .inr (.inl 4), .inr (.inl 3), .inr (.inl 2), .inr (.inl 1),
    .inr (.inl 0), .inl 1, .inl 2, .inr (.inr 9), .inr (.inr 8), .inr (.inr 7),
    .inr (.inr 6), .inr (.inr 5), .inr (.inr 4), .inr (.inr 3), .inr (.inr 2),
    .inr (.inr 1), .inr (.inr 0), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7,
    .inl 8, .inl 9, .inl 10, .inl 11]

set_option maxRecDepth 100000 in
lemma order_injective : Injective order := by decide

/-- Three dodecagons forming a clean chain give a C32. No girth, transitivity,
or coloring hypothesis is needed once these exact intersection data are known. -/
theorem cycle32_of_clean_chain {V : Type*} {G : SimpleGraph V}
    (c a b : (cycleGraph 12).Copy G)
    (ha0 : a 0 = c 0) (ha1 : a 1 = c 1)
    (hb0 : b 0 = c 2) (hb1 : b 1 = c 3)
    (hac : ∀ i j, a i = c j → i = 0 ∨ i = 1)
    (hbc : ∀ i j, b i = c j → i = 0 ∨ i = 1)
    (hab : ∀ i j, a i ≠ b j) : cycleGraph 32 ⊑ G := by
  let f : Fin 32 → V := fun i => vertex c a b (order i)
  have hinj : Injective f := (vertex_injective c a b hac hbc hab).comp order_injective
  have hadj : ∀ i : Fin 32, G.Adj (f i) (f (i + 1)) := by
    intro i
    fin_cases i
    · simpa [f, order, vertex, inner, ha0, ha1, hb0, hb1] using
        a.toHom.map_rel' (by decide : (cycleGraph 12).Adj (0 : Fin 12) 11)
    · simpa [f, order, vertex, inner, ha0, ha1, hb0, hb1] using
        a.toHom.map_rel' (by decide : (cycleGraph 12).Adj (11 : Fin 12) 10)
    · simpa [f, order, vertex, inner, ha0, ha1, hb0, hb1] using
        a.toHom.map_rel' (by decide : (cycleGraph 12).Adj (10 : Fin 12) 9)
    · simpa [f, order, vertex, inner, ha0, ha1, hb0, hb1] using
        a.toHom.map_rel' (by decide : (cycleGraph 12).Adj (9 : Fin 12) 8)
    · simpa [f, order, vertex, inner, ha0, ha1, hb0, hb1] using
        a.toHom.map_rel' (by decide : (cycleGraph 12).Adj (8 : Fin 12) 7)
    · simpa [f, order, vertex, inner, ha0, ha1, hb0, hb1] using
        a.toHom.map_rel' (by decide : (cycleGraph 12).Adj (7 : Fin 12) 6)
    · simpa [f, order, vertex, inner, ha0, ha1, hb0, hb1] using
        a.toHom.map_rel' (by decide : (cycleGraph 12).Adj (6 : Fin 12) 5)
    · simpa [f, order, vertex, inner, ha0, ha1, hb0, hb1] using
        a.toHom.map_rel' (by decide : (cycleGraph 12).Adj (5 : Fin 12) 4)
    · simpa [f, order, vertex, inner, ha0, ha1, hb0, hb1] using
        a.toHom.map_rel' (by decide : (cycleGraph 12).Adj (4 : Fin 12) 3)
    · simpa [f, order, vertex, inner, ha0, ha1, hb0, hb1] using
        a.toHom.map_rel' (by decide : (cycleGraph 12).Adj (3 : Fin 12) 2)
    · simpa [f, order, vertex, inner, ha0, ha1, hb0, hb1] using
        a.toHom.map_rel' (by decide : (cycleGraph 12).Adj (2 : Fin 12) 1)
    · simpa [f, order, vertex, inner, ha0, ha1, hb0, hb1] using
        c.toHom.map_rel' (by decide : (cycleGraph 12).Adj (1 : Fin 12) 2)
    · simpa [f, order, vertex, inner, ha0, ha1, hb0, hb1] using
        b.toHom.map_rel' (by decide : (cycleGraph 12).Adj (0 : Fin 12) 11)
    · simpa [f, order, vertex, inner, ha0, ha1, hb0, hb1] using
        b.toHom.map_rel' (by decide : (cycleGraph 12).Adj (11 : Fin 12) 10)
    · simpa [f, order, vertex, inner, ha0, ha1, hb0, hb1] using
        b.toHom.map_rel' (by decide : (cycleGraph 12).Adj (10 : Fin 12) 9)
    · simpa [f, order, vertex, inner, ha0, ha1, hb0, hb1] using
        b.toHom.map_rel' (by decide : (cycleGraph 12).Adj (9 : Fin 12) 8)
    · simpa [f, order, vertex, inner, ha0, ha1, hb0, hb1] using
        b.toHom.map_rel' (by decide : (cycleGraph 12).Adj (8 : Fin 12) 7)
    · simpa [f, order, vertex, inner, ha0, ha1, hb0, hb1] using
        b.toHom.map_rel' (by decide : (cycleGraph 12).Adj (7 : Fin 12) 6)
    · simpa [f, order, vertex, inner, ha0, ha1, hb0, hb1] using
        b.toHom.map_rel' (by decide : (cycleGraph 12).Adj (6 : Fin 12) 5)
    · simpa [f, order, vertex, inner, ha0, ha1, hb0, hb1] using
        b.toHom.map_rel' (by decide : (cycleGraph 12).Adj (5 : Fin 12) 4)
    · simpa [f, order, vertex, inner, ha0, ha1, hb0, hb1] using
        b.toHom.map_rel' (by decide : (cycleGraph 12).Adj (4 : Fin 12) 3)
    · simpa [f, order, vertex, inner, ha0, ha1, hb0, hb1] using
        b.toHom.map_rel' (by decide : (cycleGraph 12).Adj (3 : Fin 12) 2)
    · simpa [f, order, vertex, inner, ha0, ha1, hb0, hb1] using
        b.toHom.map_rel' (by decide : (cycleGraph 12).Adj (2 : Fin 12) 1)
    · simpa [f, order, vertex, inner, ha0, ha1, hb0, hb1] using
        c.toHom.map_rel' (by decide : (cycleGraph 12).Adj (3 : Fin 12) 4)
    · simpa [f, order, vertex, inner, ha0, ha1, hb0, hb1] using
        c.toHom.map_rel' (by decide : (cycleGraph 12).Adj (4 : Fin 12) 5)
    · simpa [f, order, vertex, inner, ha0, ha1, hb0, hb1] using
        c.toHom.map_rel' (by decide : (cycleGraph 12).Adj (5 : Fin 12) 6)
    · simpa [f, order, vertex, inner, ha0, ha1, hb0, hb1] using
        c.toHom.map_rel' (by decide : (cycleGraph 12).Adj (6 : Fin 12) 7)
    · simpa [f, order, vertex, inner, ha0, ha1, hb0, hb1] using
        c.toHom.map_rel' (by decide : (cycleGraph 12).Adj (7 : Fin 12) 8)
    · simpa [f, order, vertex, inner, ha0, ha1, hb0, hb1] using
        c.toHom.map_rel' (by decide : (cycleGraph 12).Adj (8 : Fin 12) 9)
    · simpa [f, order, vertex, inner, ha0, ha1, hb0, hb1] using
        c.toHom.map_rel' (by decide : (cycleGraph 12).Adj (9 : Fin 12) 10)
    · simpa [f, order, vertex, inner, ha0, ha1, hb0, hb1] using
        c.toHom.map_rel' (by decide : (cycleGraph 12).Adj (10 : Fin 12) 11)
    · simpa [f, order, vertex, inner, ha0, ha1, hb0, hb1] using
        c.toHom.map_rel' (by decide : (cycleGraph 12).Adj (11 : Fin 12) 0)
  refine ⟨{
    toHom := { toFun := f, map_rel' := ?_ }
    injective' := hinj
  }⟩
  intro i j hij
  rw [cycleGraph_adj] at hij
  rcases hij with hij | hij
  · have heq : i = j + 1 := (sub_eq_iff_eq_add').mp hij
    rw [heq]
    exact (hadj j).symm
  · have heq : j = i + 1 := (sub_eq_iff_eq_add').mp hij
    rw [heq]
    exact hadj i

#print axioms cycle32_of_clean_chain
end CleanDodecagonChain
