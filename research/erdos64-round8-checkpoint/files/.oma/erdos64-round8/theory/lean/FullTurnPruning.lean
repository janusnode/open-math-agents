import FullTurnPatternMerge
namespace FullTurnCertificate
open SimpleGraph Function
open Fin.NatCast
theorem old_path_agrees_with_cycle_path {U V : Type*}
    {H : SimpleGraph U} {G : SimpleGraph V}
    (hmin : ∀ v (r : G.Walk v v), r.IsCycle → 12≤r.length)
    (f : H.Copy G) (E : (cycleGraph 12).Copy G)
    {u v : U} {i j : Fin 12} (p : H.Walk u v) (q : (cycleGraph 12).Walk i j)
    (hp : p.IsPath) (hq : q.IsPath) (hi : E i=f u) (hj : E j=f v)
    (hsmall : p.length+q.length<12) :
    p.length=q.length ∧ ∀ k : ℕ, f (p.getVert k)=E (q.getVert k) := by
  let P := (p.map f.toHom).copy hi.symm hj.symm
  let Q := q.map E.toHom
  have hP : P.IsPath := by
    simpa only [P, Walk.isPath_copy] using
      (Walk.isPath_map_iff_of_injective f.injective).mpr hp
  have hQ : Q.IsPath :=
    (Walk.isPath_map_iff_of_injective E.injective).mpr hq
  have heq : P=Q := CubicDodecagonIntersection.paths_eq_of_add_lt_girth hmin hP hQ
    (by simpa [P,Q] using hsmall)
  constructor
  · have hh := congrArg Walk.length heq
    simpa [P,Q] using hh
  · intro k
    have hh := congrArg (fun r : G.Walk (E i) (E j) => r.getVert k) heq
    change f.toHom (p.getVert k)=E.toHom (q.getVert k)
    simpa only [P,Q,Walk.getVert_copy,Walk.getVert_map] using hh
def forwardArc (s : Fin 12) : (d : ℕ) → (cycleGraph 12).Walk s (s+(d : Fin 12))
  | 0 => Walk.nil.copy rfl (by simp)
  | d+1 => (forwardArc s d).concat (by
      simpa only [Nat.cast_add,Nat.cast_one,add_assoc] using
        DodecagonTheta.step_adj (s+(d : Fin 12)))
@[simp] theorem forwardArc_length (s : Fin 12) (d : ℕ) : (forwardArc s d).length=d := by
  induction d with
  | zero => simp [forwardArc]
  | succ d ih => simp [forwardArc,ih]
set_option maxRecDepth 100000 in
theorem forwardArc_isPath : ∀ s : Fin 12, ∀ d : Fin 7, (forwardArc s d.val).IsPath := by
  intro s d
  rw [Walk.isPath_def]
  have hfinite : ∀ s : Fin 12, ∀ d : Fin 7, (forwardArc s d.val).support.Nodup := by decide
  exact hfinite s d
set_option maxRecDepth 100000 in
theorem forwardArc_getVert : ∀ s : Fin 12, ∀ d k : Fin 7, k.val≤d.val →
    (forwardArc s d.val).getVert k.val=s+(k.val : Fin 12) := by decide
theorem short_arc_metric_constraint {U V : Type*}
    {H : SimpleGraph U} {G : SimpleGraph V}
    (hmin : ∀ v (r : G.Walk v v), r.IsCycle → 12≤r.length)
    (f : H.Copy G) (E : (cycleGraph 12).Copy G)
    {u v : U} (i : Fin 12) (d : Fin 7) (p : H.Walk u v) (hp : p.IsPath)
    (hi : E i=f u) (hj : E (i+(d.val : Fin 12))=f v)
    (hsmall : p.length+d.val<12) :
    p.length=d.val ∧ ∀ k : Fin 7, k.val≤d.val →
      f (p.getVert k.val)=E (i+(k.val : Fin 12)) := by
  have hh := old_path_agrees_with_cycle_path hmin f E p (forwardArc i d.val) hp
    (forwardArc_isPath i d) hi hj (by simpa using hsmall)
  refine ⟨by simpa using hh.1,?_⟩
  intro k hk
  simpa only [forwardArc_getVert i d k hk] using hh.2 k.val
end FullTurnCertificate
