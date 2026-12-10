import OddGraphEnumeration
/-! Positive old-path and degree filters copied under OddContact from checked
Janus round8 generic pruning. No R8 geometry bundle is imported. -/
namespace OddContact
open SimpleGraph Function
open Fin.NatCast
section Degree
variable {U : Type*} [DecidableEq U]
def optionSet : Option U → Finset U
  | none => ∅
  | some u => {u}
omit [DecidableEq U] in
theorem mem_optionSet (u : U) (o : Option U) : u∈optionSet o ↔ o=some u := by
  cases o <;> simp [optionSet,eq_comm]
def localNeighbors (neighbors : U → Finset U) (m : Fin 12 → Option U)
    (i : Fin 12) (u : U) : Finset U :=
  neighbors u ∪ optionSet (m (i+11)) ∪ optionSet (m (i+1))
def degreePruneBool (neighbors : U → Finset U) (m : Fin 12 → Option U) : Bool :=
  (List.finRange 12).all (fun i => match m i with
    | none => true
    | some u => decide ((localNeighbors neighbors m i u).card≤3))
theorem degreePruneBool_sound {V : Type*} [Fintype V]
    {H : SimpleGraph U} {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v≤3)
    (neighbors : U → Finset U) (hneighbors : ∀ u v, v∈neighbors u → H.Adj u v)
    (f : H.Copy G) (E : (cycleGraph 12).Copy G) {contact m : Fin 12 → Option U}
    (hc : ExactContacts f E contact) {S : Finset U} (hm : Fits contact S m) :
    degreePruneBool neighbors m=true := by
  apply List.all_eq_true.mpr
  intro i _
  cases hi : m i with
  | none => rfl
  | some u =>
    simp only [decide_eq_true_eq]
    have hEi : E i=f u := (hc i u).mp (hm.forced hi)
    have hadj (v : U) (hv : v∈localNeighbors neighbors m i u) : G.Adj (f u) (f v) := by
      rcases Finset.mem_union.mp hv with hv | hv
      · rcases Finset.mem_union.mp hv with hv | hv
        · exact f.toHom.map_rel' (hneighbors u v hv)
        · have hprev := (mem_optionSet v _).mp hv
          have hEp := (hc (i+11) v).mp (hm.forced hprev)
          have ha : ∀ i : Fin 12, (cycleGraph 12).Adj i (i+11) := by decide
          have hh := E.toHom.map_rel' (ha i)
          change G.Adj (E i) (E (i+11)) at hh
          rwa [hEi,hEp] at hh
      · have hnext := (mem_optionSet v _).mp hv
        have hEn := (hc (i+1) v).mp (hm.forced hnext)
        have ha : ∀ i : Fin 12, (cycleGraph 12).Adj i (i+1) := by decide
        have hh := E.toHom.map_rel' (ha i)
        change G.Adj (E i) (E (i+1)) at hh
        rwa [hEi,hEn] at hh
    let e : U ↪ V := ⟨f,f.injective⟩
    have hsub : (localNeighbors neighbors m i u).map e ⊆ G.neighborFinset (f u) := by
      intro z hz
      obtain ⟨v,hv,rfl⟩ := Finset.mem_map.mp hz
      exact (G.mem_neighborFinset _ _).mpr (hadj v hv)
    have hcard : (localNeighbors neighbors m i u).card≤G.degree (f u) := by
      change _≤(G.neighborFinset (f u)).card
      simpa only [Finset.card_map] using Finset.card_le_card hsub
    exact hcard.trans (hdeg (f u))
end Degree
section Paths
variable {U : Type*}
def OldPathValid (H : SimpleGraph U) (u v : U) (p : List U) : Prop :=
  p.head?=some u ∧ p.getLast?=some v ∧ p.Nodup ∧ p.IsChain H.Adj
instance [DecidableEq U] (H : SimpleGraph U) [DecidableRel H.Adj] (u v : U) (p : List U) :
    Decidable (OldPathValid H u v p) := by
  unfold OldPathValid
  infer_instance
def oldPathFromValid (H : SimpleGraph U) (u v : U) (p : List U)
    (hp : OldPathValid H u v p) : H.Walk u v := by
  have hne : p≠[] := by intro he; simp [OldPathValid,he] at hp
  have hhead : p.head hne=u := (List.head_eq_iff_head?_eq_some hne).mpr hp.1
  have hlast : p.getLast hne=v := (List.getLast_eq_iff_getLast?_eq_some hne).mpr hp.2.1
  exact (Walk.ofSupport p hne hp.2.2.2).copy hhead hlast
theorem oldPathFromValid_support (H : SimpleGraph U) (u v : U) (p : List U)
    (hp : OldPathValid H u v p) : (oldPathFromValid H u v p hp).support=p := by
  simp [oldPathFromValid]
theorem oldPathFromValid_length (H : SimpleGraph U) (u v : U) (p : List U)
    (hp : OldPathValid H u v p) : (oldPathFromValid H u v p hp).length=p.length-1 := by
  simp [oldPathFromValid]
theorem oldPathFromValid_isPath (H : SimpleGraph U) (u v : U) (p : List U)
    (hp : OldPathValid H u v p) : (oldPathFromValid H u v p hp).IsPath := by
  apply Walk.IsPath.mk'
  rw [oldPathFromValid_support]
  exact hp.2.2.1
theorem oldPathFromValid_getVert (H : SimpleGraph U) (u v : U) (p : List U)
    (hp : OldPathValid H u v p) (k : ℕ) :
    (oldPathFromValid H u v p hp).getVert k=p.getD k v := by
  rw [Walk.getVert_eq_getD_support,oldPathFromValid_support]
def OracleEntryValid (H : SimpleGraph U) (u v : U) : Option (List U) → Prop
  | none => True
  | some p => OldPathValid H u v p
instance [DecidableEq U] (H : SimpleGraph U) [DecidableRel H.Adj] (u v : U) (p : Option (List U)) :
    Decidable (OracleEntryValid H u v p) := by
  cases p <;> unfold OracleEntryValid <;> infer_instance
def OracleValid (H : SimpleGraph U) (oracle : U → U → Option (List U)) : Prop :=
  ∀ u v, OracleEntryValid H u v (oracle u v)
instance [Fintype U] [DecidableEq U] (H : SimpleGraph U) [DecidableRel H.Adj]
    (oracle : U → U → Option (List U)) : Decidable (OracleValid H oracle) := by
  unfold OracleValid
  infer_instance
theorem valid_of_oracle {H : SimpleGraph U} {oracle : U → U → Option (List U)}
    (h : OracleValid H oracle) {u v : U} {p : List U} (hp : oracle u v=some p) :
    OldPathValid H u v p := by
  have hh := h u v
  simpa only [hp,OracleEntryValid] using hh
def traceOldPath [DecidableEq U] (hop : U → U → Option U) (target : U) : ℕ → U → Option (List U)
  | fuel,u => if u=target then some [u] else
      match fuel with
      | 0 => none
      | fuel+1 => do
          let w ← hop u target
          let tail ← traceOldPath hop target fuel w
          pure (u::tail)
def hintOracle [DecidableEq U] (hop : U → U → Option U) (u v : U) : Option (List U) :=
  traceOldPath hop v 11 u
end Paths
def LengthSummaryValid {U : Type*}
    (oracle : U → U → Option (List U)) (lengths : U → U → Option ℕ) : Prop :=
  ∀u v d, lengths u v=some d → ∃p, oracle u v=some p ∧ p.length-1=d

private theorem cycle_step : ∀ i : Fin 12, (cycleGraph 12).Adj i (i+1) := by decide

def forwardArc (s : Fin 12) : (d : ℕ) → (cycleGraph 12).Walk s (s+(d : Fin 12))
  | 0 => Walk.nil.copy rfl (by simp)
  | d+1 => (forwardArc s d).concat (by
      simpa only [Nat.cast_add,Nat.cast_one,add_assoc] using cycle_step (s+(d : Fin 12)))
@[simp] theorem forwardArc_length (s : Fin 12) (d : ℕ) : (forwardArc s d).length=d := by
  induction d with
  | zero => simp [forwardArc]
  | succ d ih => simp [forwardArc,ih]

def parityPrune {U : Type*} (anchor : U) (lengths : U → U → Option ℕ)
    (state : PartialState U) : Bool :=
  (List.finRange 12).all (fun i => match state.2 i with
    | none => true
    | some u => match lengths anchor u with
      | none => true
      | some d => decide ((d+i.val)%2=1))

theorem parityPrune_sound {U V : Type*} [DecidableEq U]
    {H : SimpleGraph U} {G : SimpleGraph V} (hbip : G.IsBipartite)
    (oracle : U → U → Option (List U)) (ho : OracleValid H oracle)
    (lengths : U → U → Option ℕ) (hl : LengthSummaryValid oracle lengths)
    (anchor : U) (f : H.Copy G) (E : (cycleGraph 12).Copy G)
    (h1 : E 1=f anchor) {contact : Fin 12 → Option U}
    (hc : ExactContacts f E contact) (S : Finset U) (m : Fin 12 → Option U)
    (hm : Fits contact S m) : parityPrune anchor lengths (S,m)=true := by
  have hcancel : ∀ i : Fin 12, 1+((i-1).val : Fin 12)=i := by decide
  have hparity : ∀ i : Fin 12, ((i-1).val+i.val)%2=1 := by decide
  unfold parityPrune
  dsimp only
  apply List.all_eq_true.mpr
  intro i _
  cases hi : m i with
  | none => rfl
  | some u =>
    dsimp only
    cases hr : lengths anchor u with
    | none => rfl
    | some d =>
      simp only [decide_eq_true_eq]
      obtain ⟨p,hp,hlen⟩ := hl anchor u d hr
      have hv : OldPathValid H anchor u p := valid_of_oracle ho hp
      have hEi : E i=f u := (hc i u).mp (hm.forced hi)
      have hEnd : E (1+((i-1).val : Fin 12))=f u := by rw [hcancel i]; exact hEi
      let P : G.Walk (f anchor) (f u) := (oldPathFromValid H anchor u p hv).map f.toHom
      let Q : G.Walk (f anchor) (f u) :=
        ((forwardArc 1 (i-1).val).map E.toHom).copy h1 hEnd
      have hP : P.length=d := by
        simp only [P,Walk.length_map,oldPathFromValid_length,hlen]
      have hQ : Q.length=(i-1).val := by simp [Q]
      have heven := two_colorable_iff_forall_loop_even.mp hbip (f anchor) (P.append Q.reverse)
      have hd : Even (d+(i-1).val) := by
        simpa only [Walk.length_append,Walk.length_reverse,hP,hQ] using heven
      obtain ⟨k,hk⟩ := hd
      have hiParity := hparity i
      omega

#print axioms degreePruneBool_sound
#print axioms parityPrune_sound
end OddContact
