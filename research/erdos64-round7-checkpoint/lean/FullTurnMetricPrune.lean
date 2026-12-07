import FullTurnExecutablePrune

/-! A fast Boolean metric filter whose necessary-condition proof is explicit.
Every old path used by the filter is covered by the verified OracleValid
premise.  Unknown new-cycle positions are checked only when already assigned. -/

namespace FullTurnCertificate
open SimpleGraph Function
open Fin.NatCast

section Metric
variable {U : Type*} [DecidableEq U]

def metricPairBool (oracle : U → U → Option (List U)) (m : Fin 12 → Option U)
    (i j : Fin 12) : Bool :=
  match m i,m j with
  | some u,some v =>
    let d := (j-i).val
    if d≤6 then
      match oracle u v with
      | none => true
      | some p => if p.length-1+d<12 then
          decide (p.length-1=d) && (List.finRange 7).all (fun k =>
            if k.val≤d then
              match m (i+(k.val : Fin 12)) with
              | none => true
              | some w => decide (p.getD k.val v=w)
            else true)
        else true
    else true
  | _,_ => true

def metricPruneBool (oracle : U → U → Option (List U)) (m : Fin 12 → Option U) : Bool :=
  (List.finRange 12).all (fun i => (List.finRange 12).all (fun j => metricPairBool oracle m i j))

theorem metricPairBool_sound {V : Type*}
    {H : SimpleGraph U} {G : SimpleGraph V}
    (hmin : ∀ v (r : G.Walk v v), r.IsCycle → 12≤r.length)
    (oracle : U → U → Option (List U)) (horacle : OracleValid H oracle)
    (f : H.Copy G) (E : (cycleGraph 12).Copy G) {contact m : Fin 12 → Option U}
    (hc : ExactContacts f E contact) {S : Finset U} (hm : Fits contact S m) (i j : Fin 12) :
    metricPairBool oracle m i j=true := by
  cases hi : m i with
  | none => simp [metricPairBool,hi]
  | some u =>
    cases hj : m j with
    | none => simp [metricPairBool,hj]
    | some v =>
      by_cases hd : (j-i).val≤6
      · cases ho : oracle u v with
        | none => simp [metricPairBool,hi,hj,hd,ho]
        | some p =>
          by_cases hs : p.length-1+(j-i).val<12
          · have hp := valid_of_oracle horacle ho
            let q := oldPathFromValid H u v p hp
            let d : Fin 7 := ⟨(j-i).val,by omega⟩
            have hEi : E i=f u := (hc i u).mp (hm.forced hi)
            have hEj : E (i+(d.val : Fin 12))=f v := by
              have hcancel : ∀ i j : Fin 12, i+((j-i).val : Fin 12)=j := by decide
              rw [show i+(d.val : Fin 12)=j from hcancel i j]
              exact (hc j v).mp (hm.forced hj)
            have hsmall : q.length+d.val<12 := by
              simpa only [q,oldPathFromValid_length,d] using hs
            have hmetric := short_arc_metric_constraint hmin f E i d q
              (oldPathFromValid_isPath H u v p hp) hEi hEj hsmall
            have hlength : p.length-1=(j-i).val := by
              simpa only [q,oldPathFromValid_length,d] using hmetric.1
            simp only [metricPairBool,hi,hj,hd,ho,hs,↓reduceIte,Bool.and_eq_true,decide_eq_true_eq]
            refine ⟨hlength,?_⟩
            apply List.all_eq_true.mpr
            intro k _
            by_cases hk : k.val≤(j-i).val
            · cases hw : m (i+(k.val : Fin 12)) with
              | none => simp [hk]
              | some w =>
                simp only [hk,↓reduceIte,decide_eq_true_eq]
                have hpoint := hmetric.2 k hk
                dsimp only [q] at hpoint
                rw [oldPathFromValid_getVert] at hpoint
                have hEk := (hc (i+(k.val : Fin 12)) w).mp (hm.forced hw)
                exact f.injective (hpoint.trans hEk)
            · simp [hk]
          · simp [metricPairBool,hi,hj,hd,ho,hs]
      · simp [metricPairBool,hi,hj,hd]

theorem metricPruneBool_sound {V : Type*}
    {H : SimpleGraph U} {G : SimpleGraph V}
    (hmin : ∀ v (r : G.Walk v v), r.IsCycle → 12≤r.length)
    (oracle : U → U → Option (List U)) (horacle : OracleValid H oracle)
    (f : H.Copy G) (E : (cycleGraph 12).Copy G) {contact m : Fin 12 → Option U}
    (hc : ExactContacts f E contact) {S : Finset U} (hm : Fits contact S m) :
    metricPruneBool oracle m=true := by
  apply List.all_eq_true.mpr
  intro i _
  apply List.all_eq_true.mpr
  intro j _
  exact metricPairBool_sound hmin oracle horacle f E hc hm i j

def extensionPruneBool (neighbors : U → Finset U) (oracle : U → U → Option (List U))
    (state : Finset U × (Fin 12 → Option U)) : Bool :=
  degreePruneBool neighbors state.2 && metricPruneBool oracle state.2

theorem extensionPruneBool_sound {V : Type*} [Fintype V]
    {H : SimpleGraph U} {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v≤3)
    (hmin : ∀ v (r : G.Walk v v), r.IsCycle → 12≤r.length)
    (neighbors : U → Finset U) (hneighbors : ∀ u v, v∈neighbors u → H.Adj u v)
    (oracle : U → U → Option (List U)) (horacle : OracleValid H oracle)
    (f : H.Copy G) (E : (cycleGraph 12).Copy G) {contact : Fin 12 → Option U}
    (hc : ExactContacts f E contact) (S : Finset U) (m : Fin 12 → Option U)
    (hm : Fits contact S m) : extensionPruneBool neighbors oracle (S,m)=true := by
  simp only [extensionPruneBool,Bool.and_eq_true]
  exact ⟨degreePruneBool_sound hdeg neighbors hneighbors f E hc hm,
    metricPruneBool_sound hmin oracle horacle f E hc hm⟩

#print axioms metricPruneBool_sound
#print axioms extensionPruneBool_sound
end Metric
end FullTurnCertificate
