import ThetaThreeCore
set_option maxHeartbeats 2000000
/-!
Generic first/last-contact certificate engine adapted from Cameron-Lyons,
https://github.com/lefttosolve2/open-math-agents/pull/228811,
source SHA256 ead6c11f2fa984da0000e0daf663c69e37be253d09db364b33a789827ad50c68.
All statements and proof bodies in this new module are independently compiled.
The weaker GoodG excludes no clean theta and requires no ordered-turn coverage.
Each ModelSpec explicitly enables its theta3/theta5 certificate tags; the resolver
requires the corresponding graph exclusion only when the tag is enabled.
No original H2 proof or unverified external theorem is imported.
-/
namespace ThetaThreeCore
open SimpleGraph Function Fin.NatCast
open scoped Classical
section CertEngine

def hasEdge (edges : List (ℕ × ℕ)) (u v : ℕ) : Bool :=
  edges.any (fun p => (p.1 == u && p.2 == v) || (p.1 == v && p.2 == u))

def nodupNat : List ℕ → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && nodupNat xs

def checkChain (edges : List (ℕ × ℕ)) : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => hasEdge edges a b && checkChain edges (b :: rest)

def checkPath (edges : List (ℕ × ℕ)) (N u v : ℕ) (P : List ℕ) : Bool :=
  match P with
  | [] => false
  | x :: _ =>
    (x == u) && (P.getLast? == some v) &&
    P.all (· < N) && nodupNat P && checkChain edges P

def checkCycle (edges : List (ℕ × ℕ)) (N : ℕ) (L : List ℕ) : Bool :=
  match L with
  | [] => false
  | x :: _ =>
    (3 ≤ L.length) && L.all (· < N) && nodupNat L &&
    checkChain edges L &&
    match L.getLast? with
    | some y => hasEdge edges y x
    | none => false

def checkCleanThetaLists (C1 C2 : List ℕ) (l : ℕ) : Bool :=
  (C1.length == 12) && (C2.length == 12) &&
  (List.range 12).all (fun i =>
    let a := C1.getD i 0
    let b := C2.getD i 0
    (C2.contains a == (i ≤ l)) && (if i ≤ l then a == b else true))

def addArcEdgesAux (u : ℕ) (startV : ℕ) : ℕ → ℕ → List (ℕ × ℕ)
  | 0, v => [(u, v)]
  | t + 1, v => (u, startV) :: addArcEdgesAux startV (startV + 1) t v

def addArcEdges (edges : List (ℕ × ℕ)) (startV u v len : ℕ) : List (ℕ × ℕ) :=
  edges ++ addArcEdgesAux u startV (len - 1) v

inductive PairCert
  | short (P : List ℕ)
  | badCycle (C : List ℕ)
  | c32 (C : List ℕ)
  | theta3 (C1 C2 : List ℕ)
  | theta5 (C1 C2 : List ℕ)

structure ModelSpec where
  N : ℕ
  edges : List (ℕ × ℕ)
  par : List Bool
  base0 : ℕ
  base1 : ℕ
  base2 : ℕ
  prevExt : ℕ
  nextA : ℕ
  forbidden : List ℕ
  targets : List ℕ
  shortBase : List (ℕ × ℕ × List ℕ)
  fwd0 : List (ℕ × ℕ × List ℕ)
  fwd1 : List (ℕ × ℕ × List ℕ)
  bwd0 : List (ℕ × ℕ × List ℕ)
  bwd1 : List (ℕ × ℕ × List ℕ)
  nohit00 : Option (List ℕ)
  nohit01 : Option (List ℕ)
  nohit10 : Option (List ℕ)
  nohit11 : Option (List ℕ)
  pairs00 : List (ℕ × ℕ × ℕ × ℕ × PairCert)
  pairs01 : List (ℕ × ℕ × ℕ × ℕ × PairCert)
  pairs10 : List (ℕ × ℕ × ℕ × ℕ × PairCert)
  pairs11 : List (ℕ × ℕ × ℕ × ℕ × PairCert)
  rejectTheta3 : Bool := false
  rejectTheta5 : Bool := false

def getBase (M : ModelSpec) : ℕ → ℕ
  | 0 => M.base0
  | 1 => M.base1
  | _ => M.base2

def dK : ℕ → ℕ → ℕ
  | 0, k => min k (12 - k)
  | 1, k => min (k - 1) (13 - k)
  | _, k => min (k - 2) (14 - k)

def getFwd (M : ModelSpec) (usePrev : Bool) : List (ℕ × ℕ × List ℕ) :=
  if usePrev then M.fwd1 else M.fwd0

def getBwd (M : ModelSpec) (useNext : Bool) : List (ℕ × ℕ × List ℕ) :=
  if useNext then M.bwd1 else M.bwd0

def getNohit (M : ModelSpec) (usePrev useNext : Bool) : Option (List ℕ) :=
  match usePrev, useNext with
  | false, false => M.nohit00
  | false, true => M.nohit01
  | true, false => M.nohit10
  | true, true => M.nohit11

def getPairs (M : ModelSpec) (usePrev useNext : Bool) :
    List (ℕ × ℕ × ℕ × ℕ × PairCert) :=
  match usePrev, useNext with
  | false, false => M.pairs00
  | false, true => M.pairs01
  | true, false => M.pairs10
  | true, true => M.pairs11

def isGoodClen (c : ℕ) : Bool :=
  (3 ≤ c) && (c < 12 || c % 2 == 1 || c == 16 || c == 32)

def isBaseKilled (M : ModelSpec) (v k : ℕ) : Bool :=
  (M.par.getD v false != xor (M.par.getD M.base0 false) (k % 2 == 1)) ||
  M.shortBase.any (fun t => t.2.1 == v && (t.2.2.length - 1) + dK t.1 k ≤ 11)

def isFwdKilled (M : ModelSpec) (usePrev : Bool) (v k : ℕ) : Bool :=
  isBaseKilled M v k || (getFwd M usePrev).any (fun t => t.1 == v && t.2.1 == k)

def isBwdKilled (M : ModelSpec) (useNext : Bool) (v k : ℕ) : Bool :=
  isBaseKilled M v k || (getBwd M useNext).any (fun t => t.1 == v && t.2.1 == k)

def checkPairCert (M : ModelSpec) (uF offF uB endB v1 k1 v2 k2 : ℕ)
    (cert : PairCert) : Bool :=
  let L1 := k1 - offF
  let L2 := endB - k2
  let edges1 := addArcEdges M.edges M.N uF v1 L1
  let edges2 := addArcEdges edges1 (M.N + (L1 - 1)) v2 uB L2
  let N2 := M.N + (L1 - 1) + (L2 - 1)
  match cert with
  | .short P =>
    checkPath M.edges M.N v1 v2 P &&
    (P.length - 1 != k2 - k1) && ((P.length - 1) + (k2 - k1) ≤ 11)
  | .badCycle C =>
    checkCycle edges2 N2 C && (C.length < 12 || C.length % 2 == 1 || C.length == 16)
  | .c32 C =>
    checkCycle edges2 N2 C && (C.length == 32)
  | .theta3 C1 C2 =>
    M.rejectTheta3 && checkCycle edges2 N2 C1 && checkCycle edges2 N2 C2 && checkCleanThetaLists C1 C2 3
  | .theta5 C1 C2 =>
    M.rejectTheta5 && checkCycle edges2 N2 C1 && checkCycle edges2 N2 C2 && checkCleanThetaLists C1 C2 5

def checkBranch (M : ModelSpec) (usePrev useNext : Bool) : Bool :=
  let uF := if usePrev then M.prevExt else M.base2
  let offF := if usePrev then 3 else 2
  let uB := if useNext then M.nextA else M.base0
  let endB := if useNext then 11 else 12
  let okNohit :=
    match getNohit M usePrev useNext with
    | none => true
    | some C =>
      let L := endB - offF
      let e1 := addArcEdges M.edges M.N uF uB L
      checkCycle e1 (M.N + (L - 1)) C && (C.length == 32)
  let okFwdTbl :=
    (getFwd M usePrev).all (fun t =>
      let v := t.1; let k := t.2.1; let P := t.2.2
      (offF < k) && (k < 12) &&
      checkPath M.edges M.N uF v P && isGoodClen ((P.length - 1) + (k - offF)))
  let okBwdTbl :=
    (getBwd M useNext).all (fun t =>
      let v := t.1; let k := t.2.1; let P := t.2.2
      (2 < k) && (k < endB) &&
      checkPath M.edges M.N uB v P && isGoodClen ((P.length - 1) + (endB - k)))
  let ks := (List.range 12).filter (fun k => offF < k && k < endB)
  let okSurvMargin :=
    M.targets.all (fun v =>
      ks.all (fun k =>
        (isFwdKilled M usePrev v k || (offF + 1 < k)) &&
        (isBwdKilled M useNext v k || (k < endB - 1))))
  let okPairs :=
    M.targets.all (fun v1 =>
      ks.all (fun k1 =>
        if isFwdKilled M usePrev v1 k1 then true
        else
          M.targets.all (fun v2 =>
            ks.all (fun k2 =>
              if k1 < k2 && !isBwdKilled M useNext v2 k2 then
                (getPairs M usePrev useNext).any (fun t =>
                  t.1 == v1 && t.2.1 == k1 && t.2.2.1 == v2 && t.2.2.2.1 == k2 &&
                  checkPairCert M uF offF uB endB v1 k1 v2 k2 t.2.2.2.2)
              else true))))
  okNohit && okFwdTbl && okBwdTbl && okSurvMargin && okPairs

def verifyModel (M : ModelSpec) : Bool :=
  (0 < M.N) && (M.par.length == M.N) &&
  (M.base0 < M.N) && (M.base1 < M.N) && (M.base2 < M.N) &&
  (M.prevExt < M.N) && (M.nextA < M.N) &&
  M.edges.all (fun e => e.1 < M.N && e.2 < M.N) &&
  M.targets.all (fun v =>
    (v < M.N) &&
    (List.range M.N).any (fun w1 =>
      (List.range M.N).any (fun w2 =>
        (w1 != w2) && hasEdge M.edges v w1 && hasEdge M.edges v w2)) &&
    M.shortBase.any (fun t =>
      t.1 == 0 && t.2.1 == v &&
      ((t.2.2.length - 1) % 2 == (if M.par.getD v false != M.par.getD M.base0 false then 1 else 0)))) &&
  M.shortBase.all (fun t =>
    (t.1 < 3) && checkPath M.edges M.N (getBase M t.1) t.2.1 t.2.2 &&
    t.2.2.any (fun z => M.forbidden.contains z)) &&
  checkBranch M false false &&
  checkBranch M false true &&
  checkBranch M true false &&
  checkBranch M true true

-- Soundness of certificate engine
section Soundness

variable {V : Type} {G : SimpleGraph V}

lemma nodup_of_nodupNat : ∀ {L : List ℕ}, nodupNat L = true → L.Nodup
  | [], _ => List.nodup_nil
  | x :: xs, h => by
    simp only [nodupNat, Bool.and_eq_true, Bool.not_eq_true'] at h
    have hnot : x ∉ xs := by
      intro hm
      have hc : xs.contains x = true := List.contains_iff_mem.mpr hm
      rw [hc] at h
      exact Bool.false_ne_true h.1.symm
    exact List.nodup_cons.mpr ⟨hnot, nodup_of_nodupNat h.2⟩

lemma adj_of_hasEdge {N : ℕ} {edges : List (ℕ × ℕ)} {φ : Fin N → V}
    (hφ : ∀ e ∈ edges, ∀ (hu : e.1 < N) (hv : e.2 < N), G.Adj (φ ⟨e.1, hu⟩) (φ ⟨e.2, hv⟩))
    {u v : ℕ} (hu : u < N) (hv : v < N) (he : hasEdge edges u v = true) :
    G.Adj (φ ⟨u, hu⟩) (φ ⟨v, hv⟩) := by
  simp only [hasEdge, List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at he
  rcases he with ⟨⟨a, b⟩, hmem, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · exact hφ (a, b) hmem hu hv
  · exact (hφ (a, b) hmem hv hu).symm

lemma chain_getElem {edges : List (ℕ × ℕ)} :
    ∀ {L : List ℕ}, checkChain edges L = true →
      ∀ (i : ℕ) (hi : i + 1 < L.length), hasEdge edges (L[i]'(by omega)) (L[i + 1]'hi) = true
  | [], _, _, hi => by simp at hi
  | [_], _, _, hi => by simp at hi
  | a :: b :: rest, h, i, hi => by
    simp only [checkChain, Bool.and_eq_true] at h
    cases i with
    | zero => exact h.1
    | succ j => exact chain_getElem h.2 j (by simpa using hi)

lemma map_fin_nodup {N : ℕ} {φ : Fin N → V} (hφ_inj : Function.Injective φ)
    {L : List ℕ} (hnd : L.Nodup) (hlt : ∀ x ∈ L, x < N) :
    (L.attach.map (fun x => φ ⟨x.1, hlt x.1 x.2⟩)).Nodup := by
  rw [List.nodup_map_iff_inj_on (List.nodup_attach.mpr hnd)]
  intro ⟨a, ha⟩ _ ⟨b, hb⟩ _ heq
  have h1 := hφ_inj heq
  have h2 : a = b := congrArg Fin.val h1
  exact Subtype.ext h2

lemma walk_of_checkPath {N : ℕ} {edges : List (ℕ × ℕ)} {φ : Fin N → V}
    (hφ_inj : Function.Injective φ)
    (hφ_adj : ∀ e ∈ edges, ∀ (hu : e.1 < N) (hv : e.2 < N), G.Adj (φ ⟨e.1, hu⟩) (φ ⟨e.2, hv⟩))
    {u v : ℕ} (hu : u < N) (hv : v < N) {P : List ℕ}
    (hP : checkPath edges N u v P = true) :
    ∃ p : G.Walk (φ ⟨u, hu⟩) (φ ⟨v, hv⟩),
      p.IsPath ∧ p.length = P.length - 1 ∧
      (∀ z ∈ P, ∃ hz : z < N, φ ⟨z, hz⟩ ∈ p.support) ∧
      (∀ x ∈ p.support, ∃ z ∈ P, ∃ hz : z < N, x = φ ⟨z, hz⟩) := by
  cases hPeq : P with
  | nil => simp [checkPath, hPeq] at hP
  | cons a rest =>
    subst hPeq
    simp only [checkPath, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at hP
    rcases hP with ⟨⟨⟨⟨rfl, hlast⟩, hall⟩, hnd⟩, hch⟩
    have hnd' : (a :: rest).Nodup := nodup_of_nodupNat hnd
    let LV : List V := (a :: rest).attach.map (fun x => φ ⟨x.1, hall x.1 x.2⟩)
    have hLV_ne : LV ≠ [] := by simp [LV]
    have hLV_len : LV.length = (a :: rest).length := by simp [LV]
    have hLV_nd : LV.Nodup := map_fin_nodup hφ_inj hnd' hall
    have hLV_adj : ∀ (i : ℕ) (hi : i + 1 < LV.length),
        G.Adj (LV[i]'(by omega)) (LV[i + 1]'hi) := by
      intro i hi
      have hi' : i + 1 < (a :: rest).length := by omega
      have he := chain_getElem hch i hi'
      have hadj := adj_of_hasEdge hφ_adj (hall _ (List.getElem_mem (by omega : i < (a :: rest).length)))
        (hall _ (List.getElem_mem hi')) he
      simp only [LV, List.getElem_map, List.getElem_attach]
      exact hadj
    obtain ⟨p0, hp0_path, hp0_len, hp0_sup⟩ := walk_of_list_V LV hLV_ne hLV_nd hLV_adj
    have hhead : LV.head hLV_ne = φ ⟨a, hu⟩ := by simp [LV]
    have hlastV : LV.getLast hLV_ne = φ ⟨v, hv⟩ := by
      have hl : (a :: rest).getLast (List.cons_ne_nil _ _) = v := by
        rw [List.getLast?_eq_some_getLast (List.cons_ne_nil _ _)] at hlast
        exact Option.some.inj hlast
      have hget : LV.getLast hLV_ne = φ ⟨(a :: rest)[(a :: rest).length - 1]'(by simp),
          hall _ (List.getElem_mem (by simp))⟩ := by
        rw [List.getLast_eq_getElem]
        simp only [LV, List.getElem_map, List.getElem_attach, List.length_map, List.length_attach]
      rw [hget]
      congr 1
      apply Fin.ext
      dsimp only
      rw [← List.getLast_eq_getElem (List.cons_ne_nil a rest)]
      exact hl
    refine ⟨p0.copy hhead hlastV, ?_, ?_, ?_, ?_⟩
    · simpa using hp0_path
    · simp [hp0_len, hLV_len]
    · intro z hz
      refine ⟨hall z hz, ?_⟩
      rw [Walk.support_copy, hp0_sup]
      simp only [LV, List.mem_map, List.mem_attach, true_and, Subtype.exists]
      exact ⟨z, hz, rfl⟩
    · intro x hx
      rw [Walk.support_copy, hp0_sup] at hx
      simp only [LV, List.mem_map, List.mem_attach, true_and, Subtype.exists] at hx
      rcases hx with ⟨z, hz, rfl⟩
      exact ⟨z, hz, hall z hz, rfl⟩

lemma copy_of_checkCycle {N : ℕ} {edges : List (ℕ × ℕ)} {φ : Fin N → V}
    (hφ_inj : Function.Injective φ)
    (hφ_adj : ∀ e ∈ edges, ∀ (hu : e.1 < N) (hv : e.2 < N), G.Adj (φ ⟨e.1, hu⟩) (φ ⟨e.2, hv⟩))
    {L : List ℕ} (hL : checkCycle edges N L = true) :
    ∃ (hlt : ∀ x ∈ L, x < N) (c : (cycleGraph L.length).Copy G),
      ∀ i : Fin L.length, c i = φ ⟨L[i.val]'i.isLt, hlt _ (List.getElem_mem i.isLt)⟩ := by
  cases hLeq : L with
  | nil => simp [checkCycle, hLeq] at hL
  | cons a rest =>
    subst hLeq
    simp only [checkCycle, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hL
    rcases hL with ⟨⟨⟨⟨h3, hall⟩, hnd⟩, hch⟩, hwrap⟩
    rw [List.getLast?_eq_some_getLast (List.cons_ne_nil _ _)] at hwrap
    dsimp only at hwrap
    have hnd' : (a :: rest).Nodup := nodup_of_nodupNat hnd
    let f : Fin (a :: rest).length → V := fun i =>
      φ ⟨(a :: rest)[i.val]'i.isLt, hall _ (List.getElem_mem i.isLt)⟩
    have hf_inj : Function.Injective f := by
      intro i j hij
      have hval := congrArg Fin.val (hφ_inj hij)
      dsimp only at hval
      exact Fin.ext ((List.Nodup.getElem_inj_iff hnd').mp hval)
    have hf_adj : ∀ i : Fin (a :: rest).length,
        G.Adj (f i) (f ⟨(i.val + 1) % (a :: rest).length, Nat.mod_lt _ (by omega)⟩) := by
      intro i
      by_cases hlast : i.val + 1 < (a :: rest).length
      · have hmod : (i.val + 1) % (a :: rest).length = i.val + 1 := Nat.mod_eq_of_lt hlast
        have he := chain_getElem hch i.val hlast
        have hadj := adj_of_hasEdge hφ_adj (hall _ (List.getElem_mem i.isLt))
          (hall _ (List.getElem_mem hlast)) he
        have h2 : f ⟨(i.val + 1) % (a :: rest).length, Nat.mod_lt _ (by omega)⟩ =
            φ ⟨(a :: rest)[i.val + 1]'hlast, hall _ (List.getElem_mem hlast)⟩ := by
          dsimp only [f]; congr 1; apply Fin.ext; dsimp only; congr 1
        rw [h2]; exact hadj
      · have hi_eq : i.val = (a :: rest).length - 1 := by omega
        have hmod : (i.val + 1) % (a :: rest).length = 0 := by
          have : i.val + 1 = (a :: rest).length := by omega
          rw [this, Nat.mod_self]
        have hget_last : (a :: rest)[i.val]'i.isLt = (a :: rest).getLast (List.cons_ne_nil _ _) := by
          rw [List.getLast_eq_getElem]
          congr 1
        have he : hasEdge edges ((a :: rest)[i.val]'i.isLt) ((a :: rest)[0]'(by omega)) = true := by
          rw [hget_last]; simpa using hwrap
        have hadj := adj_of_hasEdge hφ_adj (hall _ (List.getElem_mem i.isLt))
          (hall _ (List.getElem_mem (by omega : 0 < (a :: rest).length))) he
        have h2 : f ⟨(i.val + 1) % (a :: rest).length, Nat.mod_lt _ (by omega)⟩ =
            φ ⟨(a :: rest)[0]'(by omega), hall _ (List.getElem_mem (by omega : 0 < (a :: rest).length))⟩ := by
          dsimp only [f]; congr 1; apply Fin.ext; dsimp only; congr 1
        rw [h2]; exact hadj
    exact ⟨hall, cycleCopyOfFun h3 f hf_inj hf_adj, fun _ => rfl⟩

lemma false_of_badCycle [Fintype V] [DecidableRel G.Adj] (hG : GoodG G)
    {N : ℕ} {edges : List (ℕ × ℕ)} {φ : Fin N → V}
    (hφ_inj : Function.Injective φ)
    (hφ_adj : ∀ e ∈ edges, ∀ (hu : e.1 < N) (hv : e.2 < N), G.Adj (φ ⟨e.1, hu⟩) (φ ⟨e.2, hv⟩))
    {L : List ℕ} (hL : checkCycle edges N L = true)
    (hbad : L.length < 12 ∨ L.length % 2 = 1 ∨ L.length = 16) : False := by
  have h3 : 3 ≤ L.length := by
    cases L with
    | nil => simp [checkCycle] at hL
    | cons _ _ =>
      simp only [checkCycle, Bool.and_eq_true, decide_eq_true_eq] at hL
      exact hL.1.1.1.1
  obtain ⟨_, c, _⟩ := copy_of_checkCycle hφ_inj hφ_adj hL
  exact hG.no_cycle_copy h3 hbad c

lemma c32_of_checkC32 {N : ℕ} {edges : List (ℕ × ℕ)} {φ : Fin N → V}
    (hφ_inj : Function.Injective φ)
    (hφ_adj : ∀ e ∈ edges, ∀ (hu : e.1 < N) (hv : e.2 < N), G.Adj (φ ⟨e.1, hu⟩) (φ ⟨e.2, hv⟩))
    {L : List ℕ} (hL : checkCycle edges N L = true) (h32 : L.length = 32) :
    cycleGraph 32 ⊑ G := by
  obtain ⟨_, c, _⟩ := copy_of_checkCycle hφ_inj hφ_adj hL
  rw [h32] at c
  exact ⟨c⟩

lemma cleanTheta_of_checkLists {N : ℕ} {edges : List (ℕ × ℕ)} {φ : Fin N → V}
    (hφ_inj : Function.Injective φ)
    (hφ_adj : ∀ e ∈ edges, ∀ (hu : e.1 < N) (hv : e.2 < N), G.Adj (φ ⟨e.1, hu⟩) (φ ⟨e.2, hv⟩))
    {C1 C2 : List ℕ} {l : ℕ}
    (h1 : checkCycle edges N C1 = true) (h2 : checkCycle edges N C2 = true)
    (hth : checkCleanThetaLists C1 C2 l = true) : CleanTheta G l := by
  simp only [checkCleanThetaLists, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
    List.mem_range] at hth
  rcases hth with ⟨⟨hlen1, hlen2⟩, hall⟩
  obtain ⟨hlt1, c1, hc1⟩ := copy_of_checkCycle hφ_inj hφ_adj h1
  obtain ⟨hlt2, c2, hc2⟩ := copy_of_checkCycle hφ_inj hφ_adj h2
  have hcast : ∀ {n : ℕ} (hn : n = 12) (c : (cycleGraph n).Copy G)
      (L : List ℕ) (hLlen : L.length = n) (hlt : ∀ x ∈ L, x < N)
      (hc : ∀ i : Fin n, c i = φ ⟨L[i.val]'(by omega), hlt _ (List.getElem_mem _)⟩),
      ∃ A : (cycleGraph 12).Copy G,
        ∀ i : Fin 12, A i = φ ⟨L[i.val]'(by omega), hlt _ (List.getElem_mem _)⟩ := by
    intro n hn c L hLlen hlt hc
    subst hn
    exact ⟨c, hc⟩
  obtain ⟨A, hA_eq⟩ := hcast hlen1 c1 C1 rfl hlt1 hc1
  obtain ⟨B, hB_eq⟩ := hcast hlen2 c2 C2 rfl hlt2 hc2
  refine ⟨A, B, ?_, ?_⟩
  · intro i
    have hi := hall i.val i.isLt
    have hget1 : C1.getD i.val 0 = C1[i.val]'(by omega) := by
      change (C1[i.val]?).getD 0 = C1[i.val]'(by omega)
      rw [List.getElem?_eq_getElem (by omega : i.val < C1.length)]
      rfl
    rw [hget1] at hi
    have hmem_iff : (C1[i.val]'(by omega) ∈ C2) ↔ i.val ≤ l := by
      have := hi.1
      simpa [List.contains_iff_mem] using this
    rw [← hmem_iff, hA_eq i]
    constructor
    · rintro ⟨j, hj⟩
      rw [hB_eq j] at hj
      have heq := congrArg Fin.val (hφ_inj hj)
      dsimp only at heq
      rw [← heq]
      exact List.getElem_mem _
    · intro hmem
      obtain ⟨j, hjlt, hjEq⟩ := List.mem_iff_getElem.mp hmem
      refine ⟨⟨j, by omega⟩, ?_⟩
      rw [hB_eq ⟨j, by omega⟩]
      congr 1
      exact Fin.ext hjEq
  · intro i hil
    have hi := hall i.val i.isLt
    have hget1 : C1.getD i.val 0 = C1[i.val]'(by omega) := by
      change (C1[i.val]?).getD 0 = C1[i.val]'(by omega)
      rw [List.getElem?_eq_getElem (by omega : i.val < C1.length)]
      rfl
    have hget2 : C2.getD i.val 0 = C2[i.val]'(by omega) := by
      change (C2[i.val]?).getD 0 = C2[i.val]'(by omega)
      rw [List.getElem?_eq_getElem (by omega : i.val < C2.length)]
      rfl
    have heq : C1[i.val]'(by omega) = C2[i.val]'(by omega) := by
      have := hi.2
      rw [if_pos hil, beq_iff_eq, hget1, hget2] at this
      exact this
    rw [hA_eq i, hB_eq i]
    congr 1
    exact Fin.ext heq

/-- Helper lemma: adjacency preservation for `addArcEdgesAux`. -/
lemma addArcEdgesAux_adj {M : ℕ} {ψ : Fin M → V} {K : (cycleGraph 12).Copy G}
    {u v : ℕ} (hu : u < M) (hv : v < M) :
    ∀ (t startV baseIdx : ℕ) (_hbound : startV + t ≤ M)
      (_hstart_eq : ψ ⟨u, hu⟩ = K (baseIdx : Fin 12))
      (_hend_eq : ψ ⟨v, hv⟩ = K ((baseIdx + t + 1 : ℕ) : Fin 12))
      (_hmid : ∀ (j : ℕ) (_hj : j < t) (hM : startV + j < M),
        ψ ⟨startV + j, hM⟩ = K ((baseIdx + j + 1 : ℕ) : Fin 12)),
      ∀ e ∈ addArcEdgesAux u startV t v,
        ∀ (h1 : e.1 < M) (h2 : e.2 < M), G.Adj (ψ ⟨e.1, h1⟩) (ψ ⟨e.2, h2⟩)
  | 0, startV, baseIdx, _, hstart_eq, hend_eq, _, e, he, h1, h2 => by
    simp only [addArcEdgesAux, List.mem_singleton] at he
    subst he
    have hu' : (⟨u, h1⟩ : Fin M) = ⟨u, hu⟩ := rfl
    have hv' : (⟨v, h2⟩ : Fin M) = ⟨v, hv⟩ := rfl
    rw [hu', hv', hstart_eq, hend_eq]
    simpa [Nat.cast_add, add_assoc] using cycle12_adj_step K (baseIdx : Fin 12)
  | t + 1, startV, baseIdx, hbound, hstart_eq, hend_eq, hmid, e, he, h1, h2 => by
    simp only [addArcEdgesAux, List.mem_cons] at he
    rcases he with rfl | he'
    · have hu' : (⟨u, h1⟩ : Fin M) = ⟨u, hu⟩ := rfl
      have hmid0 := hmid 0 (Nat.zero_lt_succ t) h2
      rw [hu', hstart_eq]
      have hs0 : (⟨startV, h2⟩ : Fin M) = ⟨startV + 0, by simpa using h2⟩ := by
        apply Fin.ext; simp
      rw [hs0, hmid0]
      simpa [Nat.cast_add, add_assoc] using cycle12_adj_step K (baseIdx : Fin 12)
    · have hstM : startV < M := by omega
      exact addArcEdgesAux_adj hstM hv t (startV + 1) (baseIdx + 1) (by omega)
        (by
          have hs0 : (⟨startV, hstM⟩ : Fin M) = ⟨startV + 0, by omega⟩ := by
            apply Fin.ext; dsimp only; omega
          rw [hs0]
          simpa using hmid 0 (Nat.zero_lt_succ t) (by omega))
        (by
          rw [hend_eq]
          congr 1; exact congrArg (fun n : ℕ => (n : Fin 12)) (by omega))
        (fun j hj hM' => by
          have := hmid (j + 1) (by omega) (by omega)
          have heq : (⟨startV + 1 + j, hM'⟩ : Fin M) = ⟨startV + (j + 1), by omega⟩ := by
            apply Fin.ext; dsimp only; omega
          rw [heq, this]
          congr 1; exact congrArg (fun n : ℕ => (n : Fin 12)) (by omega))
        e he' h1 h2

/-- Single-arc embedding extension for `nohit`. -/
lemma extend_one_arc {N : ℕ} {edges : List (ℕ × ℕ)} {φ : Fin N → V}
    (hφ_inj : Function.Injective φ)
    (h_elt : ∀ e ∈ edges, e.1 < N ∧ e.2 < N)
    (hφ_adj : ∀ e ∈ edges, ∀ (hu : e.1 < N) (hv : e.2 < N), G.Adj (φ ⟨e.1, hu⟩) (φ ⟨e.2, hv⟩))
    (K : (cycleGraph 12).Copy G) {uF uB offF endB : ℕ}
    (huF : uF < N) (huB : uB < N) (hoff : offF < endB) (hend : endB ≤ 12)
    (hKF : K (offF : Fin 12) = φ ⟨uF, huF⟩)
    (hKB : K (endB : Fin 12) = φ ⟨uB, huB⟩)
    (hdisj : ∀ j : ℕ, offF < j → j < endB → K (j : Fin 12) ∉ Set.range φ) :
    ∃ ψ : Fin (N + (endB - offF - 1)) → V,
      Function.Injective ψ ∧
      (∀ e ∈ addArcEdges edges N uF uB (endB - offF),
        ∀ (h1 : e.1 < N + (endB - offF - 1)) (h2 : e.2 < N + (endB - offF - 1)),
        G.Adj (ψ ⟨e.1, h1⟩) (ψ ⟨e.2, h2⟩)) ∧
      (∀ (i : ℕ) (hi : i < N), ψ ⟨i, by omega⟩ = φ ⟨i, hi⟩) ∧
      (∀ (t : ℕ) (ht : t < endB - offF - 1), ψ ⟨N + t, by omega⟩ = K ((offF + t + 1 : ℕ) : Fin 12)) := by
  let L := endB - offF
  let M := N + (L - 1)
  let ψ : Fin M → V := fun i =>
    if h : i.val < N then φ ⟨i.val, h⟩
    else K ((offF + (i.val - N) + 1 : ℕ) : Fin 12)
  have hψ_old : ∀ (i : ℕ) (hi : i < N), ψ ⟨i, by omega⟩ = φ ⟨i, hi⟩ := fun i hi => by
    simp [ψ, hi]
  have hψ_new : ∀ (t : ℕ) (ht : t < L - 1), ψ ⟨N + t, by omega⟩ = K ((offF + t + 1 : ℕ) : Fin 12) := by
    intro t ht
    have hge : ¬ (N + t < N) := by omega
    simp only [ψ, hge, dite_false]
    congr 1
    have : N + t - N = t := by omega
    rw [this]
  have hψ_inj : Function.Injective ψ := by
    intro a b hab
    by_cases ha : a.val < N <;> by_cases hb : b.val < N
    · simp only [ψ, ha, hb, dite_true] at hab
      have hval := congrArg Fin.val (hφ_inj hab)
      exact Fin.ext hval
    · simp only [ψ, ha, hb, dite_true, dite_false] at hab
      have hj1 : offF < offF + (b.val - N) + 1 := by omega
      have hj2 : offF + (b.val - N) + 1 < endB := by omega
      exact absurd ⟨⟨a.val, ha⟩, hab⟩ (hdisj _ hj1 hj2)
    · simp only [ψ, ha, hb, dite_true, dite_false] at hab
      have hj1 : offF < offF + (a.val - N) + 1 := by omega
      have hj2 : offF + (a.val - N) + 1 < endB := by omega
      exact absurd ⟨⟨b.val, hb⟩, hab.symm⟩ (hdisj _ hj1 hj2)
    · simp only [ψ, ha, hb, dite_false] at hab
      have hfin := K.injective hab
      have hval := congrArg Fin.val hfin
      have ha12 : offF + (a.val - N) + 1 < 12 := by omega
      have hb12 : offF + (b.val - N) + 1 < 12 := by omega
      simp only [Fin.val_natCast, Nat.mod_eq_of_lt ha12, Nat.mod_eq_of_lt hb12] at hval
      exact Fin.ext (by omega)
  refine ⟨ψ, hψ_inj, ?_, hψ_old, hψ_new⟩
  intro e he h1 h2
  simp only [addArcEdges, List.mem_append] at he
  rcases he with he1 | he2
  · obtain ⟨hu, hv⟩ := h_elt e he1
    rw [hψ_old e.1 hu, hψ_old e.2 hv]
    exact hφ_adj e he1 hu hv
  · exact addArcEdgesAux_adj (by omega : uF < M) (by omega : uB < M) (L - 1) N offF (by omega)
      (by rw [hψ_old uF huF, hKF])
      (by
        rw [hψ_old uB huB, ← hKB]
        congr 1
        have : offF + (L - 1) + 1 = endB := by omega
        rw [this])
      (fun j hj _ => hψ_new j hj)
      e he2 h1 h2

/-- Two-arc embedding extension for pair certificates (`offF < k1 < k2 < endB`). -/
lemma extend_two_arcs {N : ℕ} {edges : List (ℕ × ℕ)} {φ : Fin N → V}
    (hφ_inj : Function.Injective φ)
    (h_elt : ∀ e ∈ edges, e.1 < N ∧ e.2 < N)
    (hφ_adj : ∀ e ∈ edges, ∀ (hu : e.1 < N) (hv : e.2 < N), G.Adj (φ ⟨e.1, hu⟩) (φ ⟨e.2, hv⟩))
    (K : (cycleGraph 12).Copy G) {uF uB v1 v2 offF k1 k2 endB : ℕ}
    (huF : uF < N) (huB : uB < N) (hv1 : v1 < N) (hv2 : v2 < N)
    (hk1 : offF < k1) (hk12 : k1 < k2) (hk2 : k2 < endB) (hend : endB ≤ 12)
    (hKF : K (offF : Fin 12) = φ ⟨uF, huF⟩)
    (hK1 : K (k1 : Fin 12) = φ ⟨v1, hv1⟩)
    (hK2 : K (k2 : Fin 12) = φ ⟨v2, hv2⟩)
    (hKB : K (endB : Fin 12) = φ ⟨uB, huB⟩)
    (hdisj1 : ∀ j : ℕ, offF < j → j < k1 → K (j : Fin 12) ∉ Set.range φ)
    (hdisj2 : ∀ j : ℕ, k2 < j → j < endB → K (j : Fin 12) ∉ Set.range φ) :
    let L1 := k1 - offF
    let L2 := endB - k2
    let M := N + (L1 - 1) + (L2 - 1)
    let edges2 := addArcEdges (addArcEdges edges N uF v1 L1) (N + (L1 - 1)) v2 uB L2
    ∃ ψ : Fin M → V,
      Function.Injective ψ ∧
      (∀ e ∈ edges2, ∀ (h1 : e.1 < M) (h2 : e.2 < M), G.Adj (ψ ⟨e.1, h1⟩) (ψ ⟨e.2, h2⟩)) := by
  intro L1 L2 M edges2
  let N1 := N + (L1 - 1)
  let ψ : Fin M → V := fun i =>
    if h1 : i.val < N then φ ⟨i.val, h1⟩
    else if h2 : i.val < N1 then K ((offF + (i.val - N) + 1 : ℕ) : Fin 12)
    else K ((k2 + (i.val - N1) + 1 : ℕ) : Fin 12)
  have hψ_old : ∀ (i : ℕ) (hi : i < N), ψ ⟨i, by omega⟩ = φ ⟨i, hi⟩ := fun i hi => by
    simp [ψ, hi]
  have hψ_a1 : ∀ (t : ℕ) (ht : t < L1 - 1), ψ ⟨N + t, by omega⟩ = K ((offF + t + 1 : ℕ) : Fin 12) := by
    intro t ht
    have h1 : ¬ (N + t < N) := by omega
    have h2 : N + t < N1 := by omega
    simp only [ψ, h1, h2, dite_false, dite_true]
    have : N + t - N = t := by omega
    rw [this]
  have hψ_a2 : ∀ (t : ℕ) (ht : t < L2 - 1), ψ ⟨N1 + t, by omega⟩ = K ((k2 + t + 1 : ℕ) : Fin 12) := by
    intro t ht
    have h1 : ¬ (N1 + t < N) := by omega
    have h2 : ¬ (N1 + t < N1) := by omega
    simp only [ψ, h1, h2, dite_false]
    have : N1 + t - N1 = t := by omega
    rw [this]
  have hψ_inj : Function.Injective ψ := by
    intro a b hab
    by_cases ha1 : a.val < N <;> by_cases hb1 : b.val < N
    · simp only [ψ, ha1, hb1, dite_true] at hab
      have hval := congrArg Fin.val (hφ_inj hab)
      exact Fin.ext hval
    · by_cases hb2 : b.val < N1
      · simp only [ψ, ha1, hb1, hb2, dite_true, dite_false] at hab
        exact absurd ⟨⟨a.val, ha1⟩, hab⟩ (hdisj1 _ (by omega) (by omega))
      · simp only [ψ, ha1, hb1, hb2, dite_true, dite_false] at hab
        exact absurd ⟨⟨a.val, ha1⟩, hab⟩ (hdisj2 _ (by omega) (by omega))
    · by_cases ha2 : a.val < N1
      · simp only [ψ, ha1, ha2, hb1, dite_true, dite_false] at hab
        exact absurd ⟨⟨b.val, hb1⟩, hab.symm⟩ (hdisj1 _ (by omega) (by omega))
      · simp only [ψ, ha1, ha2, hb1, dite_true, dite_false] at hab
        exact absurd ⟨⟨b.val, hb1⟩, hab.symm⟩ (hdisj2 _ (by omega) (by omega))
    · by_cases ha2 : a.val < N1 <;> by_cases hb2 : b.val < N1
      · simp only [ψ, ha1, ha2, hb1, hb2, dite_false, dite_true] at hab
        have hval := congrArg Fin.val (K.injective hab)
        have h12a : offF + (a.val - N) + 1 < 12 := by omega
        have h12b : offF + (b.val - N) + 1 < 12 := by omega
        simp only [Fin.val_natCast, Nat.mod_eq_of_lt h12a, Nat.mod_eq_of_lt h12b] at hval
        exact Fin.ext (by omega)
      · simp only [ψ, ha1, ha2, hb1, hb2, dite_false, dite_true] at hab
        have hval := congrArg Fin.val (K.injective hab)
        have h12a : offF + (a.val - N) + 1 < 12 := by omega
        have h12b : k2 + (b.val - N1) + 1 < 12 := by omega
        simp only [Fin.val_natCast, Nat.mod_eq_of_lt h12a, Nat.mod_eq_of_lt h12b] at hval
        omega
      · simp only [ψ, ha1, ha2, hb1, hb2, dite_false, dite_true] at hab
        have hval := congrArg Fin.val (K.injective hab)
        have h12a : k2 + (a.val - N1) + 1 < 12 := by omega
        have h12b : offF + (b.val - N) + 1 < 12 := by omega
        simp only [Fin.val_natCast, Nat.mod_eq_of_lt h12a, Nat.mod_eq_of_lt h12b] at hval
        omega
      · simp only [ψ, ha1, ha2, hb1, hb2, dite_false] at hab
        have hval := congrArg Fin.val (K.injective hab)
        have h12a : k2 + (a.val - N1) + 1 < 12 := by omega
        have h12b : k2 + (b.val - N1) + 1 < 12 := by omega
        simp only [Fin.val_natCast, Nat.mod_eq_of_lt h12a, Nat.mod_eq_of_lt h12b] at hval
        exact Fin.ext (by omega)
  refine ⟨ψ, hψ_inj, ?_⟩
  intro e he h1 h2
  simp only [edges2, addArcEdges, List.mem_append] at he
  rcases he with (he0 | he1) | he2
  · obtain ⟨hu, hv⟩ := h_elt e he0
    rw [hψ_old e.1 hu, hψ_old e.2 hv]
    exact hφ_adj e he0 hu hv
  · exact addArcEdgesAux_adj (by omega : uF < M) (by omega : v1 < M) (L1 - 1) N offF (by omega)
      (by rw [hψ_old uF huF, hKF])
      (by
        rw [hψ_old v1 hv1, ← hK1]
        have : offF + (L1 - 1) + 1 = k1 := by omega
        rw [this])
      (fun j hj _ => hψ_a1 j hj)
      e he1 h1 h2
  · exact addArcEdgesAux_adj (by omega : v2 < M) (by omega : uB < M) (L2 - 1) N1 k2 (by omega)
      (by rw [hψ_old v2 hv2, hK2])
      (by
        rw [hψ_old uB huB, ← hKB]
        have : k2 + (L2 - 1) + 1 = endB := by omega
        rw [this])
      (fun j hj _ => hψ_a2 j hj)
      e he2 h1 h2

/-- Combine a simple path `p` inside `Set.range φ` from `φ u` to `φ v` with a fresh arc of `K` between `s` and `t` (`s < t ≤ 12`). -/
lemma single_hit_cycle_walk [Fintype V] [DecidableRel G.Adj] (hG : GoodG G)
    {N : ℕ} {φ : Fin N → V} (K : (cycleGraph 12).Copy G) {u v s t : ℕ}
    (hu : u < N) (hv : v < N) (hst : s < t) (ht12 : t ≤ 12)
    (p : G.Walk (φ ⟨u, hu⟩) (φ ⟨v, hv⟩)) (hp_path : p.IsPath)
    (hp_sup : ∀ x ∈ p.support, x ∈ Set.range φ)
    (hKs : K (s : Fin 12) = φ ⟨u, hu⟩)
    (hKt : K (t : Fin 12) = φ ⟨v, hv⟩)
    (hdisj : ∀ j : ℕ, s < j → j < t → K (j : Fin 12) ∉ Set.range φ)
    (hgood : isGoodClen (p.length + (t - s)) = true) :
    cycleGraph 32 ⊑ G := by
  let arcL : List V := (List.range (t - s - 1)).map (fun j => K ((t - 1 - j : ℕ) : Fin 12))
  let cycL : List V := p.support ++ arcL
  have hlen : cycL.length = p.length + (t - s) := by
    simp only [cycL, arcL, List.length_append, List.length_map, List.length_range, Walk.length_support]
    omega
  have hnd : cycL.Nodup := by
    rw [List.nodup_append]
    refine ⟨hp_path.support_nodup, ?_, ?_⟩
    · rw [List.nodup_map_iff_inj_on List.nodup_range]
      intro a ha b hb heq
      rw [List.mem_range] at ha hb
      have hval := congrArg Fin.val (K.injective heq)
      have ha12 : t - 1 - a < 12 := by omega
      have hb12 : t - 1 - b < 12 := by omega
      simp only [Fin.val_natCast, Nat.mod_eq_of_lt ha12, Nat.mod_eq_of_lt hb12] at hval
      omega
    · intro x hx1 y hy2 rfl
      have hxR := hp_sup x hx1
      rw [List.mem_map] at hy2
      rcases hy2 with ⟨j, hj, hjEq⟩
      rw [List.mem_range] at hj
      exact hdisj (t - 1 - j) (by omega) (by omega) (hjEq.symm ▸ hxR)
  have hgood' := hgood
  simp only [isGoodClen, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hgood'
  have h3 : 3 ≤ cycL.length := by omega
  have hp_ne : p.support ≠ [] := Walk.support_ne_nil p
  have hclen_split : cycL.length = p.support.length + (t - s - 1) := by
    simp [cycL, arcL]
  have hps_pos : 1 ≤ p.support.length := by rw [Walk.length_support]; omega
  have hadj : ∀ (i : ℕ) (hi : i < cycL.length),
      G.Adj (cycL[i]'hi) (cycL[(i + 1) % cycL.length]'(Nat.mod_lt _ (by omega))) := by
    intro i hi
    by_cases hi1 : i + 1 < p.support.length
    · have hmod : (i + 1) % cycL.length = i + 1 := Nat.mod_eq_of_lt (by omega)
      simp only [cycL, hmod, List.getElem_append_left (by omega : i < p.support.length),
        List.getElem_append_left hi1]
      exact walk_adj_getElem_succ p i hi1
    · by_cases hi2 : i < p.support.length
      · have hi_eq : i = p.support.length - 1 := by omega
        have hlast : p.support[i]'hi2 = φ ⟨v, hv⟩ := by
          have := Walk.getLast_support p
          rw [List.getLast_eq_getElem] at this
          simpa only [hi_eq] using this
        by_cases harc0 : t - s - 1 = 0
        · have hmod : (i + 1) % cycL.length = 0 := by
            have : i + 1 = cycL.length := by omega
            rw [this, Nat.mod_self]
          have h0 : p.support[0]'(by omega) = φ ⟨u, hu⟩ := by
            have := Walk.head_support p
            rw [List.head_eq_getElem] at this
            exact this
          simp only [cycL, hmod, List.getElem_append_left hi2,
            List.getElem_append_left (by omega : 0 < p.support.length), hlast, h0, ← hKt, ← hKs]
          have ht_eq : (t : Fin 12) = (s : Fin 12) + 1 := by
            apply Fin.ext; simp [Fin.val_add, Fin.val_natCast]; omega
          rw [ht_eq]
          exact (cycle12_adj_step K (s : Fin 12)).symm
        · have hmod : (i + 1) % cycL.length = p.support.length := by
            have h1 : i + 1 = p.support.length := by omega
            have h2 : p.support.length < cycL.length := by omega
            rw [h1, Nat.mod_eq_of_lt h2]
          simp only [cycL, hmod, List.getElem_append_left hi2,
            List.getElem_append_right (le_refl p.support.length), Nat.sub_self, hlast, ← hKt]
          simp only [arcL, List.getElem_map, List.getElem_range, Nat.sub_zero]
          have hstep : ((t - 1 : ℕ) : Fin 12) + 1 = (t : Fin 12) := by
            apply Fin.ext; simp [Fin.val_add, Fin.val_natCast]; omega
          rw [← hstep]
          exact (cycle12_adj_step K ((t - 1 : ℕ) : Fin 12)).symm
      · let j := i - p.support.length
        have hjlt : j < t - s - 1 := by omega
        by_cases hjlast : j + 1 < t - s - 1
        · have hmod : (i + 1) % cycL.length = i + 1 := Nat.mod_eq_of_lt (by omega)
          simp only [cycL, hmod, List.getElem_append_right (le_of_not_gt hi2),
            List.getElem_append_right (by omega : p.support.length ≤ i + 1),
            arcL, List.getElem_map, List.getElem_range]
          have hidx : i + 1 - p.support.length = j + 1 := by omega
          rw [hidx]
          have hstep : ((t - 1 - (j + 1) : ℕ) : Fin 12) + 1 = ((t - 1 - j : ℕ) : Fin 12) := by
            apply Fin.ext; simp [Fin.val_add, Fin.val_natCast]; omega
          rw [← hstep]
          exact (cycle12_adj_step K ((t - 1 - (j + 1) : ℕ) : Fin 12)).symm
        · have hmod : (i + 1) % cycL.length = 0 := by
            have : i + 1 = cycL.length := by omega
            rw [this, Nat.mod_self]
          have h0 : p.support[0]'(by omega) = φ ⟨u, hu⟩ := by
            have := Walk.head_support p
            rw [List.head_eq_getElem] at this
            exact this
          simp only [cycL, hmod, List.getElem_append_right (le_of_not_gt hi2),
            List.getElem_append_left (by omega : 0 < p.support.length),
            arcL, List.getElem_map, List.getElem_range, h0, ← hKs]
          have hjeq : t - 1 - (i - p.support.length) = s + 1 := by omega
          rw [hjeq]
          simpa [Nat.cast_add] using (cycle12_adj_step K (s : Fin 12)).symm
  obtain ⟨c, _⟩ := copy_of_list_V cycL h3 hnd hadj
  rcases hgood'.2 with ((h12 | hodd) | h16) | h32
  · exact absurd (hG.no_cycle_copy h3 (Or.inl (by omega)) c) id
  · exact absurd (hG.no_cycle_copy h3 (Or.inr (Or.inl (by omega))) c) id
  · exact absurd (hG.no_cycle_copy h3 (Or.inr (Or.inr (by omega))) c) id
  · have h32' : cycL.length = 32 := by omega
    rw [h32'] at c
    exact ⟨c⟩

/-- Master certified extension resolver for any verified `ModelSpec`. -/
theorem resolve_model_extension [Fintype V] [DecidableRel G.Adj] (hG : GoodG G)
    (M : ModelSpec) (hM : verifyModel M = true)
    (reject3 : M.rejectTheta3 = true → ¬ CleanTheta G 3)
    (reject5 : M.rejectTheta5 = true → ¬ CleanTheta G 5)
    (φ : Fin M.N → V) (hφ_inj : Function.Injective φ)
    (hφ_adj : ∀ e ∈ M.edges, ∀ (hu : e.1 < M.N) (hv : e.2 < M.N), G.Adj (φ ⟨e.1, hu⟩) (φ ⟨e.2, hv⟩))
    (K : (cycleGraph 12).Copy G)
    (hK0 : ∀ (h0 : M.base0 < M.N), K 0 = φ ⟨M.base0, h0⟩)
    (hK1 : ∀ (h1 : M.base1 < M.N), K 1 = φ ⟨M.base1, h1⟩)
    (hK2 : ∀ (h2 : M.base2 < M.N), K 2 = φ ⟨M.base2, h2⟩)
    (hforb : ∀ z ∈ M.forbidden, ∀ (hz : z < M.N), φ ⟨z, hz⟩ ∉ Set.range K)
    (hcover : ∀ i : Fin M.N,
      i.val = M.base0 ∨ i.val = M.base1 ∨ i.val = M.base2 ∨
      i.val = M.prevExt ∨ i.val = M.nextA ∨
      i.val ∈ M.forbidden ∨ i.val ∈ M.targets)
    (hprev : ∀ (hp : M.prevExt < M.N), φ ⟨M.prevExt, hp⟩ ∈ Set.range K → K 3 = φ ⟨M.prevExt, hp⟩)
    (hnext : ∀ (hn : M.nextA < M.N), φ ⟨M.nextA, hn⟩ ∈ Set.range K → K 11 = φ ⟨M.nextA, hn⟩)
    (hnohit_none : ∀ (usePrev useNext : Bool),
      getNohit M usePrev useNext = none →
      (usePrev = true ↔ ∀ (hp : M.prevExt < M.N), φ ⟨M.prevExt, hp⟩ ∈ Set.range K) →
      (useNext = true ↔ ∀ (hn : M.nextA < M.N), φ ⟨M.nextA, hn⟩ ∈ Set.range K) →
      (∀ j : ℕ, (if usePrev then 3 else 2) < j → j < (if useNext then 11 else 12) →
        K (j : Fin 12) ∉ Set.range φ) →
      cycleGraph 32 ⊑ G) :
    cycleGraph 32 ⊑ G := by
  -- Unpack verifyModel M = true
  have hM' := hM
  simp only [verifyModel, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at hM'
  rcases hM' with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hNpos, hpar_len⟩, hb0lt⟩, hb1lt⟩, hb2lt⟩, hprevlt⟩, hnextlt⟩,
    hedges_lt⟩, htargets_ok⟩, hshort_ok⟩, hbr00⟩, hbr01⟩, hbr10⟩, hbr11⟩
  have h_elt : ∀ e ∈ M.edges, e.1 < M.N ∧ e.2 < M.N := fun e he => hedges_lt e he
  let usePrev : Bool := decide (φ ⟨M.prevExt, hprevlt⟩ ∈ Set.range K)
  let useNext : Bool := decide (φ ⟨M.nextA, hnextlt⟩ ∈ Set.range K)
  have hbr : checkBranch M usePrev useNext = true := by
    cases usePrev <;> cases useNext <;> assumption
  let uF : ℕ := if usePrev then M.prevExt else M.base2
  let offF : ℕ := if usePrev then 3 else 2
  let uB : ℕ := if useNext then M.nextA else M.base0
  let endB : ℕ := if useNext then 11 else 12
  have huF_lt : uF < M.N := by dsimp [uF]; split_ifs <;> assumption
  have huB_lt : uB < M.N := by dsimp [uB]; split_ifs <;> assumption
  have hoff_lt_end : offF < endB := by dsimp [offF, endB]; split_ifs <;> omega
  have hend_le : endB ≤ 12 := by dsimp [endB]; split_ifs <;> omega
  have hoff_ge2 : 2 ≤ offF := by dsimp [offF]; split_ifs <;> omega
  have hKF : K (offF : Fin 12) = φ ⟨uF, huF_lt⟩ := by
    by_cases hp : φ ⟨M.prevExt, hprevlt⟩ ∈ Set.range K
    · have hup : usePrev = true := decide_eq_true hp
      simpa [uF, offF, hup] using hprev hprevlt hp
    · have hup : usePrev = false := decide_eq_false hp
      simpa [uF, offF, hup] using hK2 hb2lt
  have hKB : K (endB : Fin 12) = φ ⟨uB, huB_lt⟩ := by
    by_cases hn : φ ⟨M.nextA, hnextlt⟩ ∈ Set.range K
    · have hun : useNext = true := decide_eq_true hn
      simpa [uB, endB, hun] using hnext hnextlt hn
    · have hun : useNext = false := decide_eq_false hn
      simpa [uB, endB, hun] using hK0 hb0lt
  -- Unpack checkBranch
  have hbr' := hbr
  simp only [checkBranch, Bool.and_eq_true] at hbr'
  rcases hbr' with ⟨⟨⟨⟨hokNohit, hokFwdTbl⟩, hokBwdTbl⟩, hokSurvMargin⟩, hokPairs⟩
  -- Any K j with offF < j < endB that lies in Set.range φ must equal φ v for some v ∈ M.targets
  have hhit_target : ∀ j : ℕ, offF < j → j < endB → ∀ i : Fin M.N, K (j : Fin 12) = φ i →
      i.val ∈ M.targets := by
    intro j hj1 hj2 i hEq
    have h12 : j < 12 := by omega
    have hnot_fin : ∀ t : ℕ, t < 12 → j ≠ t → K (j : Fin 12) ≠ K (t : Fin 12) := by
      intro t ht hne hKeq
      have hv := congrArg Fin.val (K.injective hKeq)
      simp only [Fin.val_natCast, Nat.mod_eq_of_lt h12, Nat.mod_eq_of_lt ht] at hv
      exact hne hv
    rcases hcover i with h0 | h1 | h2 | hp | hn | hf | ht
    · have : φ i = K 0 := by rw [hK0 hb0lt]; congr 1; exact Fin.ext h0
      exact absurd (hEq.trans this) (hnot_fin 0 (by omega) (by omega))
    · have : φ i = K 1 := by rw [hK1 hb1lt]; congr 1; exact Fin.ext h1
      exact absurd (hEq.trans this) (hnot_fin 1 (by omega) (by omega))
    · have : φ i = K 2 := by rw [hK2 hb2lt]; congr 1; exact Fin.ext h2
      exact absurd (hEq.trans this) (hnot_fin 2 (by omega) (by omega))
    · have hmem : φ ⟨M.prevExt, hprevlt⟩ ∈ Set.range K :=
        ⟨(j : Fin 12), by rw [hEq]; congr 1; exact Fin.ext hp⟩
      have hup : usePrev = true := decide_eq_true hmem
      have h3 : K 3 = φ i := by rw [hprev hprevlt hmem]; congr 1; exact Fin.ext hp.symm
      have hj3 : j ≠ 3 := by dsimp [offF] at hj1; rw [hup] at hj1; simp at hj1; omega
      exact absurd (hEq.trans h3.symm) (hnot_fin 3 (by omega) hj3)
    · have hmem : φ ⟨M.nextA, hnextlt⟩ ∈ Set.range K :=
        ⟨(j : Fin 12), by rw [hEq]; congr 1; exact Fin.ext hn⟩
      have hun : useNext = true := decide_eq_true hmem
      have h11 : K 11 = φ i := by rw [hnext hnextlt hmem]; congr 1; exact Fin.ext hn.symm
      have hj11 : j ≠ 11 := by dsimp [endB] at hj2; rw [hun] at hj2; simp at hj2; omega
      exact absurd (hEq.trans h11.symm) (hnot_fin 11 (by omega) hj11)
    · exact absurd ⟨(j : Fin 12), hEq⟩ (hforb i.val hf i.isLt)
    · exact ht
  -- Helper: isBaseKilled M v k = true gives False when K k = φ v (for v ∈ M.targets)
  have hbase_kill : ∀ (v k : ℕ) (hv : v < M.N), v ∈ M.targets → offF < k → k < endB →
      K (k : Fin 12) = φ ⟨v, hv⟩ → isBaseKilled M v k = true → False := by
    intro v k hv hvT hk1 hk2 hKv hbk
    simp only [isBaseKilled, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, beq_iff_eq,
      decide_eq_true_eq] at hbk
    rcases hbk with hpar | ⟨⟨bi, v', P⟩, hmem_sb, hv_eq, hlen_le⟩
    · -- Parity contradiction using (0, v, P) ∈ M.shortBase
      obtain ⟨col, hcol⟩ := hG.exists_bicoloring
      have htok := htargets_ok v hvT
      simp only [Bool.and_eq_true, List.any_eq_true, beq_iff_eq] at htok
      obtain ⟨⟨bi0, v0, P0⟩, hsb0, ⟨hbi0, hv0⟩, hparP⟩ := htok.2
      subst hbi0 hv0
      have hP0_ok := hshort_ok (0, v0, P0) hsb0
      obtain ⟨p0, _, hp0_len, _, _⟩ := walk_of_checkPath hφ_inj hφ_adj hb0lt hv hP0_ok.1.2
      have hcol_v : col (φ ⟨v0, hv⟩) = xor (col (φ ⟨M.base0, hb0lt⟩)) ((P0.length - 1) % 2 == 1) := by
        rw [← hp0_len]; exact walk_col_parity hcol p0
      have hcol_K : col (K (k : Fin 12)) = xor (col (K 0)) (k % 2 == 1) := by
        have := walk_col_parity hcol (fwdArc K 0 k)
        simpa [fwdArc_length] using this
      rw [hKv, hK0 hb0lt] at hcol_K
      rw [hcol_v] at hcol_K
      have hxor : ((P0.length - 1) % 2 == 1) = (k % 2 == 1) := by
        have aux : ∀ a b c : Bool, xor a b = xor a c → b = c := by decide
        exact aux _ _ _ hcol_K
      have hcontra : ∀ (pb pv : Bool) (r1 r2 : ℕ),
          (pv != xor pb (r2 % 2 == 1)) = true →
          (r1 % 2 = if (pv != pb) = true then 1 else 0) →
          (r1 % 2 == 1) = (r2 % 2 == 1) → False := by
        intro pb pv r1 r2 h1 h2 h3
        have hr1 : r1 % 2 = 0 ∨ r1 % 2 = 1 := by omega
        have hr2 : r2 % 2 = 0 ∨ r2 % 2 = 1 := by omega
        cases pb <;> cases pv <;> rcases hr1 with h1' | h1' <;> rcases hr2 with h2' | h2' <;>
          simp [h1', h2'] at h1 h2 h3
      exact hcontra (M.par.getD M.base0 false) (M.par.getD v0 false) (P0.length - 1) k
        hpar hparP hxor
    · -- Short base path from base_bi to v hits forbidden, yet sum ≤ 11 forces it onto K
      subst hv_eq
      have hP_ok := hshort_ok (bi, v', P) hmem_sb
      simp only [List.any_eq_true, List.contains_iff_mem] at hP_ok
      rcases hP_ok with ⟨⟨hbi3, hPpath⟩, ⟨z, hzP, hzforb⟩⟩
      have hblt : getBase M bi < M.N := by
        cases bi with
        | zero => exact hb0lt
        | succ m => cases m with | zero => exact hb1lt | succ _ => exact hb2lt
      obtain ⟨pM, hpM_path, hpM_len, hpM_mem, _⟩ := walk_of_checkPath hφ_inj hφ_adj hblt hv hPpath
      have hKb : K (bi : Fin 12) = φ ⟨getBase M bi, hblt⟩ := by
        cases bi with
        | zero => exact hK0 hb0lt
        | succ m =>
          cases m with
          | zero => exact hK1 hb1lt
          | succ m' =>
            have : m' = 0 := by omega
            subst this; exact hK2 hb2lt
      obtain ⟨pK, hpK_path, hpK_len, _, hpK_sup⟩ := short_arc_walk K (bi : Fin 12) (k : Fin 12)
      have hdK_eq : min ((k : Fin 12) - (bi : Fin 12)).val ((bi : Fin 12) - (k : Fin 12)).val = dK bi k := by
        have hk12 : k < 12 := by omega
        have hk3 : 3 ≤ k := by omega
        have hbi_cases : bi = 0 ∨ bi = 1 ∨ bi = 2 := by omega
        rcases hbi_cases with rfl | rfl | rfl <;>
          (have : k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 := by omega
           rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
      let pK' : G.Walk (φ ⟨getBase M bi, hblt⟩) (φ ⟨v', hv⟩) := pK.copy hKb hKv
      have hpK'_len : pK'.length = dK bi k := by
        dsimp only [pK']; rw [Walk.length_copy, hpK_len, hdK_eq]
      have heq : pM = pK' :=
        hG.eq_of_isPath_add_le_11 pM pK' hpM_path (by simpa [pK'] using hpK_path)
          (by dsimp only at hlen_le; omega)
      obtain ⟨hzlt, hzsup⟩ := hpM_mem z hzP
      rw [heq] at hzsup
      exact hforb z hzforb hzlt (hpK_sup _ (by simpa [pK'] using hzsup))
  -- Case split: does K hit Set.range φ strictly between offF and endB?
  by_cases hhit : ∃ j : ℕ, offF < j ∧ j < endB ∧ K (j : Fin 12) ∈ Set.range φ
  · -- Extract minimum k1 and maximum k2 in the finite nonempty set of hits
    let S : Finset ℕ := (Finset.range 12).filter (fun j => offF < j ∧ j < endB ∧ K (j : Fin 12) ∈ Set.range φ)
    have hSne : S.Nonempty := by
      obtain ⟨j, hj1, hj2, hjm⟩ := hhit
      exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hj1, hj2, hjm⟩⟩
    let k1 := S.min' hSne
    let k2 := S.max' hSne
    have hk1_mem := Finset.mem_filter.mp (Finset.min'_mem S hSne)
    have hk2_mem := Finset.mem_filter.mp (Finset.max'_mem S hSne)
    have hk1_gt : offF < k1 := hk1_mem.2.1
    have hk1_lt : k1 < endB := hk1_mem.2.2.1
    have hk2_gt : offF < k2 := hk2_mem.2.1
    have hk2_lt : k2 < endB := hk2_mem.2.2.1
    have hk1_le_k2 : k1 ≤ k2 := Finset.min'_le S k2 (Finset.max'_mem S hSne)
    obtain ⟨i1, hi1⟩ := hk1_mem.2.2.2
    obtain ⟨i2, hi2⟩ := hk2_mem.2.2.2
    have hv1T : i1.val ∈ M.targets := hhit_target k1 hk1_gt hk1_lt i1 hi1.symm
    have hv2T : i2.val ∈ M.targets := hhit_target k2 hk2_gt hk2_lt i2 hi2.symm
    have hdisj1 : ∀ j : ℕ, offF < j → j < k1 → K (j : Fin 12) ∉ Set.range φ := by
      intro j hj1 hj2 hmem
      have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hj1, by omega, hmem⟩
      have := Finset.min'_le S j hjS
      omega
    have hdisj2 : ∀ j : ℕ, k2 < j → j < endB → K (j : Fin 12) ∉ Set.range φ := by
      intro j hj1 hj2 hmem
      have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega, hj2, hmem⟩
      have := Finset.le_max' S j hjS
      omega
    -- Check if (i1, k1) is fwd-killed
    by_cases hfk : isFwdKilled M usePrev i1.val k1 = true
    · simp only [isFwdKilled, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hfk
      rcases hfk with hbk | ⟨⟨v', k', P⟩, hmem_f, rfl, rfl⟩
      · exact False.elim (hbase_kill i1.val k1 i1.isLt hv1T hk1_gt hk1_lt hi1.symm hbk)
      · simp only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hokFwdTbl
        have hPf := hokFwdTbl (i1.val, k1, P) hmem_f
        obtain ⟨p, hp_path, hp_len, _, hp_sup⟩ := walk_of_checkPath hφ_inj hφ_adj huF_lt i1.isLt hPf.1.2
        exact single_hit_cycle_walk hG K huF_lt i1.isLt hk1_gt (by omega) p hp_path
          (fun x hx => by obtain ⟨z, _, hz, rfl⟩ := hp_sup x hx; exact ⟨⟨z, hz⟩, rfl⟩)
          hKF hi1.symm hdisj1 (by rw [hp_len]; exact hPf.2)
    · -- Check if (i2, k2) is bwd-killed
      by_cases hbk2 : isBwdKilled M useNext i2.val k2 = true
      · simp only [isBwdKilled, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hbk2
        rcases hbk2 with hbk | ⟨⟨v', k', P⟩, hmem_b, rfl, rfl⟩
        · exact False.elim (hbase_kill i2.val k2 i2.isLt hv2T hk2_gt hk2_lt hi2.symm hbk)
        · simp only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hokBwdTbl
          have hPb := hokBwdTbl (i2.val, k2, P) hmem_b
          obtain ⟨p, hp_path, hp_len, _, hp_sup⟩ := walk_of_checkPath hφ_inj hφ_adj huB_lt i2.isLt hPb.1.2
          exact single_hit_cycle_walk hG K i2.isLt huB_lt hk2_lt hend_le p.reverse hp_path.reverse
            (fun x hx => by
              rw [Walk.support_reverse, List.mem_reverse] at hx
              obtain ⟨z, _, hz, rfl⟩ := hp_sup x hx
              exact ⟨⟨z, hz⟩, rfl⟩)
            hi2.symm hKB hdisj2 (by rw [Walk.length_reverse, hp_len]; exact hPb.2)
      · -- Both (i1, k1) and (i2, k2) survived!
        have hfk_f : isFwdKilled M usePrev i1.val k1 = false := Bool.eq_false_iff.mpr hfk
        have hbk_f : isBwdKilled M useNext i2.val k2 = false := Bool.eq_false_iff.mpr hbk2
        -- Check margin: offF + 1 < k1 and k2 < endB - 1
        simp only [List.all_eq_true, List.mem_filter, List.mem_range, Bool.and_eq_true,
          Bool.or_eq_true, decide_eq_true_eq] at hokSurvMargin
        have hk1_margin : offF + 1 < k1 := by
          have hm := hokSurvMargin i1.val hv1T k1 ⟨by omega, hk1_gt, hk1_lt⟩
          rcases hm.1 with h | h
          · exact absurd h hfk
          · exact h
        have hk2_margin : k2 < endB - 1 := by
          have hm := hokSurvMargin i2.val hv2T k2 ⟨by omega, hk2_gt, hk2_lt⟩
          rcases hm.2 with h | h
          · exact absurd h hbk2
          · exact h
        -- Rule out k1 = k2 by degree 3!
        have hk1_lt_k2 : k1 < k2 := by
          by_contra hge
          have hkeq : k1 = k2 := by omega
          have htok := htargets_ok i1.val hv1T
          simp only [Bool.and_eq_true, List.any_eq_true, List.mem_range, bne_iff_ne] at htok
          rcases htok.1.2 with ⟨w1, hw1lt, w2, hw2lt, ⟨hw12, he1⟩, he2⟩
          have hadj1 : G.Adj (φ i1) (φ ⟨w1, hw1lt⟩) := adj_of_hasEdge hφ_adj i1.isLt hw1lt he1
          have hadj2 : G.Adj (φ i1) (φ ⟨w2, hw2lt⟩) := adj_of_hasEdge hφ_adj i1.isLt hw2lt he2
          have hadj3 : G.Adj (φ i1) (K ((k1 - 1 : ℕ) : Fin 12)) := by
            rw [hi1]
            have : ((k1 - 1 : ℕ) : Fin 12) + 1 = (k1 : Fin 12) := by
              apply Fin.ext; simp [Fin.val_add, Fin.val_natCast]; omega
            rw [← this]
            exact (cycle12_adj_step K ((k1 - 1 : ℕ) : Fin 12)).symm
          have hadj4 : G.Adj (φ i1) (K ((k1 + 1 : ℕ) : Fin 12)) := by
            rw [hi1]
            simpa [Nat.cast_add] using cycle12_adj_step K (k1 : Fin 12)
          have hn3 : K ((k1 - 1 : ℕ) : Fin 12) ∉ Set.range φ := hdisj1 (k1 - 1) (by omega) (by omega)
          have hn4 : K ((k1 + 1 : ℕ) : Fin 12) ∉ Set.range φ := hdisj2 (k1 + 1) (by omega) (by omega)
          have hne12 : φ ⟨w1, hw1lt⟩ ≠ φ ⟨w2, hw2lt⟩ := fun h => hw12 (congrArg Fin.val (hφ_inj h))
          have hne13 : φ ⟨w1, hw1lt⟩ ≠ K ((k1 - 1 : ℕ) : Fin 12) := fun h => hn3 ⟨_, h⟩
          have hne14 : φ ⟨w1, hw1lt⟩ ≠ K ((k1 + 1 : ℕ) : Fin 12) := fun h => hn4 ⟨_, h⟩
          have hne23 : φ ⟨w2, hw2lt⟩ ≠ K ((k1 - 1 : ℕ) : Fin 12) := fun h => hn3 ⟨_, h⟩
          have hne24 : φ ⟨w2, hw2lt⟩ ≠ K ((k1 + 1 : ℕ) : Fin 12) := fun h => hn4 ⟨_, h⟩
          have hne34 : K ((k1 - 1 : ℕ) : Fin 12) ≠ K ((k1 + 1 : ℕ) : Fin 12) := by
            intro h
            have hv := congrArg Fin.val (K.injective h)
            have h12a : k1 - 1 < 12 := by omega
            have h12b : k1 + 1 < 12 := by omega
            simp only [Fin.val_natCast, Nat.mod_eq_of_lt h12a, Nat.mod_eq_of_lt h12b] at hv
            omega
          exact hG.no_four_distinct_nbrs hadj1 hadj2 hadj3 hadj4 hne12 hne13 hne14 hne23 hne24 hne34
        -- Apply pair certificate from hokPairs!
        simp only [List.all_eq_true, List.mem_filter, List.mem_range, Bool.and_eq_true,
          decide_eq_true_eq] at hokPairs
        have hpair_any := hokPairs i1.val hv1T k1 ⟨by omega, hk1_gt, hk1_lt⟩
        rw [if_neg hfk] at hpair_any
        simp only [List.all_eq_true, List.mem_filter, List.mem_range, Bool.and_eq_true,
          decide_eq_true_eq] at hpair_any
        have hpair_any2 := hpair_any i2.val hv2T k2 ⟨by omega, hk2_gt, hk2_lt⟩
        have hcond : k1 < k2 ∧ (!isBwdKilled M useNext i2.val k2) = true := ⟨hk1_lt_k2, by simp [hbk_f]⟩
        rw [if_pos hcond] at hpair_any2
        simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hpair_any2
        obtain ⟨⟨v1', k1', v2', k2', cert⟩, _, ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, hcert⟩⟩ := hpair_any2
        cases cert with
        | short P =>
          simp only [checkPairCert, Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hcert
          obtain ⟨pM, hpM_path, hpM_len, _, _⟩ := walk_of_checkPath hφ_inj hφ_adj i1.isLt i2.isLt hcert.1.1
          let pK : G.Walk (φ i1) (φ i2) :=
            (fwdArc K (k1 : Fin 12) (k2 - k1)).copy hi1.symm (by
              have : (k1 : Fin 12) + ((k2 - k1 : ℕ) : Fin 12) = (k2 : Fin 12) := by
                rw [← Nat.cast_add]; congr 1; omega
              rw [this]; exact hi2.symm)
          have heq := hG.eq_of_isPath_add_le_11 pM pK hpM_path
            (by simpa [pK] using fwdArc_isPath K (k1 : Fin 12) (k2 - k1) (by omega))
            (by simp only [pK, Walk.length_copy, hpM_len, fwdArc_length]; omega)
          have hlen_eq := congrArg Walk.length heq
          simp only [pK, Walk.length_copy, hpM_len, fwdArc_length] at hlen_eq
          exact False.elim (hcert.1.2 hlen_eq)
        | badCycle C =>
          obtain ⟨ψ, hψ_inj, hψ_adj⟩ := extend_two_arcs hφ_inj h_elt hφ_adj K
            huF_lt huB_lt i1.isLt i2.isLt hk1_gt hk1_lt_k2 hk2_lt hend_le
            hKF hi1.symm hi2.symm hKB hdisj1 hdisj2
          simp only [checkPairCert, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
            beq_iff_eq] at hcert
          exact False.elim (false_of_badCycle hG hψ_inj hψ_adj hcert.1 (by rcases hcert.2 with (h | h) | h <;> tauto))
        | c32 C =>
          obtain ⟨ψ, hψ_inj, hψ_adj⟩ := extend_two_arcs hφ_inj h_elt hφ_adj K
            huF_lt huB_lt i1.isLt i2.isLt hk1_gt hk1_lt_k2 hk2_lt hend_le
            hKF hi1.symm hi2.symm hKB hdisj1 hdisj2
          simp only [checkPairCert, Bool.and_eq_true, beq_iff_eq] at hcert
          exact c32_of_checkC32 hψ_inj hψ_adj hcert.1 hcert.2
        | theta3 C1 C2 =>
          obtain ⟨ψ, hψ_inj, hψ_adj⟩ := extend_two_arcs hφ_inj h_elt hφ_adj K
            huF_lt huB_lt i1.isLt i2.isLt hk1_gt hk1_lt_k2 hk2_lt hend_le
            hKF hi1.symm hi2.symm hKB hdisj1 hdisj2
          simp only [checkPairCert, Bool.and_eq_true] at hcert
          exact False.elim (reject3 hcert.1.1.1 (cleanTheta_of_checkLists hψ_inj hψ_adj hcert.1.1.2 hcert.1.2 hcert.2))
        | theta5 C1 C2 =>
          obtain ⟨ψ, hψ_inj, hψ_adj⟩ := extend_two_arcs hφ_inj h_elt hφ_adj K
            huF_lt huB_lt i1.isLt i2.isLt hk1_gt hk1_lt_k2 hk2_lt hend_le
            hKF hi1.symm hi2.symm hKB hdisj1 hdisj2
          simp only [checkPairCert, Bool.and_eq_true] at hcert
          exact False.elim (reject5 hcert.1.1.1 (cleanTheta_of_checkLists hψ_inj hψ_adj hcert.1.1.2 hcert.1.2 hcert.2))
  · -- No hit between offF and endB!
    have hdisj : ∀ j : ℕ, offF < j → j < endB → K (j : Fin 12) ∉ Set.range φ := fun j hj1 hj2 hm =>
      hhit ⟨j, hj1, hj2, hm⟩
    cases hnh : getNohit M usePrev useNext with
    | none =>
      exact hnohit_none usePrev useNext hnh
        ⟨fun h _ => of_decide_eq_true h, fun h => decide_eq_true (h hprevlt)⟩
        ⟨fun h _ => of_decide_eq_true h, fun h => decide_eq_true (h hnextlt)⟩
        hdisj
    | some C =>
      rw [hnh] at hokNohit
      simp only [Bool.and_eq_true, beq_iff_eq] at hokNohit
      obtain ⟨ψ, hψ_inj, hψ_adj, _, _⟩ := extend_one_arc hφ_inj h_elt hφ_adj K
        huF_lt huB_lt hoff_lt_end hend_le hKF hKB hdisj
      exact c32_of_checkC32 hψ_inj hψ_adj hokNohit.1 hokNohit.2

end Soundness

end CertEngine
#print axioms resolve_model_extension
end ThetaThreeCore
