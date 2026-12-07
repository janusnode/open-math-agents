import Mathlib

namespace DodecagonSupport
open SimpleGraph

/-- A closed dodecagon walk gives a graph copy with exactly the same support. -/
theorem exists_copy_of_cycle12 {V : Type*} {G : SimpleGraph V} {x : V}
    (p : G.Walk x x) (hp : p.IsCycle) (hlen : p.length = 12) :
    ∃ c : (cycleGraph 12).Copy G, Set.range c = {v | v ∈ p.support} := by
  let f : Fin 12 → V := fun i => p.getVert i.val
  have hinj : Function.Injective f := by
    intro i j hij
    apply Fin.ext
    exact hp.getVert_injOn' (by simp only [Set.mem_ofPred_eq]; omega)
      (by simp only [Set.mem_ofPred_eq]; omega) hij
  have hadj : ∀ i : Fin 12, G.Adj (f i) (f (i + 1)) := by
    intro i
    dsimp [f]
    by_cases hsmall : i.val + 1 < 12
    · rw [Fin.val_add_one_of_lt' hsmall]
      exact p.adj_getVert_succ (by omega)
    · have hlast : i.val = 11 := by omega
      have hzero : (i + 1).val = 0 := by
        rw [Fin.val_add, Fin.val_one, hlast]
      rw [hzero]
      have he := p.adj_getVert_succ (by omega : i.val < p.length)
      have hend : p.getVert (i.val + 1) = p.getVert 0 := by
        rw [show i.val + 1 = p.length by omega, Walk.getVert_length, Walk.getVert_zero]
      rwa [hend] at he
  let c : (cycleGraph 12).Copy G := {
    toHom := {
      toFun := f
      map_rel' := by
        intro i j hij
        rw [cycleGraph_adj] at hij
        rcases hij with hij | hij
        · have heq : i = j + 1 := (sub_eq_iff_eq_add').mp hij
          rw [heq]
          exact (hadj j).symm
        · have heq : j = i + 1 := (sub_eq_iff_eq_add').mp hij
          rw [heq]
          exact hadj i
    }
    injective' := hinj
  }
  refine ⟨c, ?_⟩
  ext v
  constructor
  · rintro ⟨i, rfl⟩
    exact p.getVert_mem_support i.val
  · intro hv
    obtain ⟨i, hi, hile⟩ := Walk.mem_support_iff_exists_getVert.mp hv
    by_cases hilast : i = 12
    · refine ⟨0, ?_⟩
      change p.getVert 0 = v
      rw [hilast, ← hlen, Walk.getVert_length] at hi
      simpa only [Walk.getVert_zero] using hi
    · exact ⟨⟨i, by omega⟩, hi⟩

#print axioms exists_copy_of_cycle12
end DodecagonSupport
