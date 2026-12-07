import FullTurnNextParser

/-! Positive input data for finite extension certificates. Faces are genuine
cycle copies, their labels cover the finite patch, and the selected turn is
absent from every displayed face. Hint strings have no assumed correctness. -/

namespace FullTurnCertificate
open SimpleGraph Function
open Fin.NatCast

def decodePairs : List ℕ → List (ℕ × ℕ)
  | u::v::rest => (u,v)::decodePairs rest
  | _ => []

def decodeEdges (text : String) : List (ℕ × ℕ) :=
  decodePairs (text.toList.filterMap decodeDigit)

def decodeFaces (words : List String) : List (List ℕ) :=
  words.map (fun text => text.toList.filterMap decodeDigit)

structure RawPatchData where
  target : NextTarget
  faces : List (List ℕ)
  turn : ℕ × ℕ × ℕ
  nextHop : String
  neighbors : String

def mkRawPatch (n : ℕ) (edges : String) (faces : List String)
    (turn : ℕ × ℕ × ℕ) (nextHop neighbors : String) : RawPatchData :=
  ⟨⟨n,decodeEdges edges⟩,decodeFaces faces,turn,nextHop,neighbors⟩

def neighborLabels (es : List (ℕ × ℕ)) (v : ℕ) : List ℕ :=
  es.flatMap (fun e => if e.1=v then [e.2] else if e.2=v then [e.1] else [])

def PatchPositive (p : RawPatchData) : Prop :=
  let n := p.target.vertexCount
  let es := p.target.edges
  let (x,v,y) := p.turn
  0<n ∧
  (∀ e ∈ es, e.1<n ∧ e.2<n ∧ e.1≠e.2) ∧
  (∀ c ∈ p.faces, CycleValid es 9 c) ∧
  (∀ i : Fin n, ∃ c ∈ p.faces, i.val∈c) ∧
  (x<n ∧ v<n ∧ y<n ∧ x≠v ∧ v≠y ∧ x≠y ∧ Edge es x v ∧ Edge es v y) ∧
  (neighborLabels es v).toFinset.card=3 ∧
  (∀ c ∈ p.faces, ¬ (x∈c ∧ v∈c ∧ y∈c))

instance (p : RawPatchData) : Decidable (PatchPositive p) := by
  unfold PatchPositive
  infer_instance

def keyCycleLabel (n : ℕ) (key : List Char) (i : Fin 12) : ℕ :=
  match decodeDigit (key.getD i.val '.') with
  | none => n+i.val
  | some u => u

def cycleEdges12 (labels : Fin 12 → ℕ) : List (ℕ × ℕ) :=
  List.ofFn (fun i => (labels i,labels (i+1)))

def extensionEdges (es : List (ℕ × ℕ)) (labels : Fin 12 → ℕ) : List (ℕ × ℕ) :=
  es ++ cycleEdges12 labels

def patchExtensionEdges (p : RawPatchData) (key : List Char) : List (ℕ × ℕ) :=
  extensionEdges p.target.edges (keyCycleLabel p.target.vertexCount key)

theorem vertex_bound_of_edges {es : List (ℕ × ℕ)} {n z : ℕ}
    (hb : ∀ e ∈ es, e.1<n ∧ e.2<n ∧ e.1≠e.2) (hz : z∈Vertices es) : z<n := by
  rcases hz with ⟨⟨u,v⟩,he,hz⟩
  obtain ⟨hu,hv,_⟩ := hb (u,v) he
  rcases hz with rfl | rfl
  · exact hu
  · exact hv

def boundedLabels (n : ℕ) (hn : 0<n) (z : ℕ) : Fin n :=
  ⟨z%n,Nat.mod_lt z hn⟩

def boundedEdgeRealization {n : ℕ} (hn : 0<n) (es : List (ℕ × ℕ))
    (hb : ∀ e ∈ es, e.1<n ∧ e.2<n ∧ e.1≠e.2) :
    EdgeRealization es (natEdgeGraph n es) where
  labels := boundedLabels n hn
  injective := by
    intro x hx y hy hxy
    have hx' := vertex_bound_of_edges hb hx
    have hy' := vertex_bound_of_edges hb hy
    have he := congrArg Fin.val hxy
    change x%n=y%n at he
    simpa only [Nat.mod_eq_of_lt hx',Nat.mod_eq_of_lt hy'] using he
  adjacent := by
    intro u v huv
    obtain ⟨hu,hv,hne⟩ := hb (u,v) huv
    change boundedLabels n hn u ≠ boundedLabels n hn v ∧
      (((boundedLabels n hn u).val,(boundedLabels n hn v).val)∈es ∨
       ((boundedLabels n hn v).val,(boundedLabels n hn u).val)∈es)
    refine ⟨?_,Or.inl ?_⟩
    · intro he
      apply hne
      have he' := congrArg Fin.val he
      simpa only [boundedLabels,Nat.mod_eq_of_lt hu,Nat.mod_eq_of_lt hv] using he'
    · simpa only [boundedLabels,Nat.mod_eq_of_lt hu,Nat.mod_eq_of_lt hv] using huv

def patchFaceCopy (p : RawPatchData) (hp : PatchPositive p)
    (c : List ℕ) (hc : c∈p.faces) :
    (cycleGraph 12).Copy (natEdgeGraph p.target.vertexCount p.target.edges) :=
  let R := boundedEdgeRealization hp.1 p.target.edges hp.2.1
  cycleCopy R.labels R.injective R.adjacent (hp.2.2.1 c hc)

theorem patchFaces_cover (p : RawPatchData) (hp : PatchPositive p)
    (u : Fin p.target.vertexCount) :
    ∃ c, ∃ hc : c∈p.faces, ∃ i : Fin 12, patchFaceCopy p hp c hc i=u := by
  obtain ⟨c,hc,hu⟩ := hp.2.2.2.1 u
  obtain ⟨j,hj⟩ := List.mem_iff_get.mp hu
  have hlen : c.length=12 := (hp.2.2.1 c hc).1
  let i : Fin 12 := ⟨j.val,by omega⟩
  have hcode : codeAt c i=u.val := by
    have he : codeAt c i=c.get j := List.getD_eq_get c 0 j
    exact he.trans hj
  refine ⟨c,hc,i,?_⟩
  change boundedLabels p.target.vertexCount hp.1 (codeAt c i)=u
  apply Fin.ext
  change codeAt c i % p.target.vertexCount=u.val
  rw [hcode,Nat.mod_eq_of_lt u.isLt]

theorem patchFace_mem_iff (p : RawPatchData) (hp : PatchPositive p)
    (c : List ℕ) (hc : c∈p.faces) {z : ℕ} (hz : z<p.target.vertexCount) :
    boundedLabels p.target.vertexCount hp.1 z ∈ Set.range (patchFaceCopy p hp c hc) ↔
      z∈c := by
  have hface := hp.2.2.1 c hc
  constructor
  · rintro ⟨i,hi⟩
    change boundedLabels p.target.vertexCount hp.1 (codeAt c i)=
      boundedLabels p.target.vertexCount hp.1 z at hi
    have hb := vertex_bound_of_edges hp.2.1 (cycle_code_mem hface i)
    have he := congrArg Fin.val hi
    change codeAt c i % p.target.vertexCount = z % p.target.vertexCount at he
    have hcode : codeAt c i=z := by
      simpa only [Nat.mod_eq_of_lt hb,Nat.mod_eq_of_lt hz] using he
    have hlen : c.length=12 := hface.1
    have hi' : i.val<c.length := by omega
    have hget : c.get ⟨i.val,hi'⟩=codeAt c i := (List.getD_eq_get c 0 ⟨i.val,hi'⟩).symm
    exact List.mem_iff_get.mpr ⟨⟨i.val,hi'⟩,hget.trans hcode⟩
  · intro hmem
    obtain ⟨j,hj⟩ := List.mem_iff_get.mp hmem
    have hlen : c.length=12 := hface.1
    let i : Fin 12 := ⟨j.val,by omega⟩
    have hcode : codeAt c i=z := (List.getD_eq_get c 0 j).trans hj
    refine ⟨i,?_⟩
    change boundedLabels p.target.vertexCount hp.1 (codeAt c i)=
      boundedLabels p.target.vertexCount hp.1 z
    rw [hcode]

theorem patchFace_missing_support (p : RawPatchData) (hp : PatchPositive p)
    (c : List ℕ) (hc : c∈p.faces) :
    ¬ (boundedLabels p.target.vertexCount hp.1 p.turn.1 ∈ Set.range (patchFaceCopy p hp c hc) ∧
       boundedLabels p.target.vertexCount hp.1 p.turn.2.1 ∈ Set.range (patchFaceCopy p hp c hc) ∧
       boundedLabels p.target.vertexCount hp.1 p.turn.2.2 ∈ Set.range (patchFaceCopy p hp c hc)) := by
  intro ⟨hx,hv,hy⟩
  have ht := hp.2.2.2.2.1
  apply hp.2.2.2.2.2.2 c hc
  exact ⟨(patchFace_mem_iff p hp c hc ht.1).mp hx,
    (patchFace_mem_iff p hp c hc ht.2.1).mp hv,
    (patchFace_mem_iff p hp c hc ht.2.2.1).mp hy⟩

theorem patchTurn_adjacent (p : RawPatchData) (hp : PatchPositive p) :
    let H := natEdgeGraph p.target.vertexCount p.target.edges
    let F := boundedLabels p.target.vertexCount hp.1
    H.Adj (F p.turn.1) (F p.turn.2.1) ∧ H.Adj (F p.turn.2.1) (F p.turn.2.2) ∧
      F p.turn.1≠F p.turn.2.2 := by
  let R := boundedEdgeRealization hp.1 p.target.edges hp.2.1
  obtain ⟨_,_,_,_,_,hxy,hxv,hvy⟩ := hp.2.2.2.2.1
  refine ⟨edge_map R.labels R.adjacent hxv,edge_map R.labels R.adjacent hvy,?_⟩
  intro he
  exact hxy (R.injective (edge_left_mem hxv) (edge_right_mem hvy) he)

#print axioms boundedEdgeRealization
#print axioms patchFaceCopy
#print axioms patchFaces_cover
#print axioms patchFace_missing_support
#print axioms patchTurn_adjacent
end FullTurnCertificate
