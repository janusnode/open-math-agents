import OddNecessaryPrunes
/-! Necessary positive-old-path length filter. Proof mechanism is copied from
checked Janus round8 path pruning, using only the single R6 geometry family.
No shortest-distance or missing-entry claim is assumed. -/
namespace OddContact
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

set_option maxRecDepth 100000 in
theorem forwardArc_isPath : ∀ s : Fin 12, ∀ d : Fin 7, (forwardArc s d.val).IsPath := by
  intro s d
  rw [Walk.isPath_def]
  have hfinite : ∀ s : Fin 12, ∀ d : Fin 7, (forwardArc s d.val).support.Nodup := by decide
  exact hfinite s d

def lengthPairBool {U : Type*} [DecidableEq U]
    (lengths : U → U → Option ℕ) (m : Fin 12 → Option U) (i j : Fin 12) : Bool :=
  match m i,m j with
  | some u,some v =>
      let d := (j-i).val
      if d≤6 then
        match lengths u v with
        | none => true
        | some length => if length+d<12 then decide (length=d) else true
      else true
  | _,_ => true
def lengthPruneBool {U : Type*} [DecidableEq U]
    (lengths : U → U → Option ℕ) (m : Fin 12 → Option U) : Bool :=
  (List.finRange 12).all (fun i => (List.finRange 12).all (lengthPairBool lengths m i))

theorem lengthPairBool_sound {U V : Type*} [DecidableEq U]
    {H : SimpleGraph U} {G : SimpleGraph V}
    (hmin : ∀ v (q : G.Walk v v), q.IsCycle → 12 ≤ q.length)
    (oracle : U → U → Option (List U)) (ho : OracleValid H oracle)
    (lengths : U → U → Option ℕ) (hl : LengthSummaryValid oracle lengths)
    (f : H.Copy G) (E : (cycleGraph 12).Copy G) {contact : Fin 12 → Option U}
    (hc : ExactContacts f E contact) (S : Finset U) (m : Fin 12 → Option U)
    (hm : Fits contact S m) (i j : Fin 12) : lengthPairBool lengths m i j=true := by
  cases hi : m i with
  | none => simp [lengthPairBool,hi]
  | some u =>
    cases hj : m j with
    | none => simp [lengthPairBool,hi,hj]
    | some v =>
      by_cases hd : (j-i).val≤6
      · cases hs : lengths u v with
        | none => simp [lengthPairBool,hi,hj,hd,hs]
        | some d =>
          by_cases hshort : d+(j-i).val<12
          · obtain ⟨p,hp,hlen⟩ := hl u v d hs
            have hv := valid_of_oracle ho hp
            have hEi := (hc i u).mp (hm.forced hi)
            have hEj := (hc j v).mp (hm.forced hj)
            have hcancel : i+((j-i).val : Fin 12)=j := by simp
            have hEnd : E (i+((j-i).val : Fin 12))=f v := by rw [hcancel]; exact hEj
            have hh := old_path_agrees_with_cycle_path hmin f E
              (oldPathFromValid H u v p hv) (forwardArc i (j-i).val)
              (oldPathFromValid_isPath H u v p hv)
              (forwardArc_isPath i ⟨(j-i).val,by omega⟩) hEi hEnd (by
                simp only [oldPathFromValid_length,forwardArc_length,hlen]
                exact hshort)
            have heq : d=(j-i).val := by
              simpa only [oldPathFromValid_length,forwardArc_length,hlen] using hh.1
            simp only [lengthPairBool,hi,hj,hd,hs,hshort,↓reduceIte,decide_eq_true_eq]
            exact heq
          · simp [lengthPairBool,hi,hj,hd,hs,hshort]
      · simp [lengthPairBool,hi,hj,hd]

def shortLengthPrune {U : Type*} [DecidableEq U]
    (lengths : U → U → Option ℕ) (state : PartialState U) : Bool :=
  lengthPruneBool lengths state.2

theorem shortLengthPrune_sound {U V : Type*} [DecidableEq U]
    {H : SimpleGraph U} {G : SimpleGraph V}
    (hmin : ∀ v (q : G.Walk v v), q.IsCycle → 12 ≤ q.length)
    (oracle : U → U → Option (List U)) (ho : OracleValid H oracle)
    (lengths : U → U → Option ℕ) (hl : LengthSummaryValid oracle lengths)
    (f : H.Copy G) (E : (cycleGraph 12).Copy G) {contact : Fin 12 → Option U}
    (hc : ExactContacts f E contact) (S : Finset U) (m : Fin 12 → Option U)
    (hm : Fits contact S m) : shortLengthPrune lengths (S,m)=true := by
  apply List.all_eq_true.mpr
  intro i _
  apply List.all_eq_true.mpr
  intro j _
  exact lengthPairBool_sound hmin oracle ho lengths hl f E hc S m hm i j

#print axioms shortLengthPrune_sound
end OddContact
