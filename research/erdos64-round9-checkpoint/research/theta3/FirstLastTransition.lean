import FirstLastModel
/-!
Continuation and single-old-hit extension of the independently checked
Cameron-Lyons first/last-contact engine (credit/hash in FirstLastModel.lean).
This version allows the first and last old contact to coincide and allows
one-edge endpoint arcs. A complete positive pair-certificate check replaces
the specialized margin and four-neighbor argument. Every C32 output and
no-old-hit case has an explicit continuation; this is not a case-closure claim.
-/
namespace ThetaThreeCore
open SimpleGraph Function Fin.NatCast
open scoped Classical
set_option maxHeartbeats 2000000
variable {V : Type} {G : SimpleGraph V}
def checkBranchWide (M : ModelSpec) (usePrev useNext : Bool) : Bool :=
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
  let okPairs :=
    M.targets.all (fun v1 =>
      ks.all (fun k1 =>
        if isFwdKilled M usePrev v1 k1 then true
        else
          M.targets.all (fun v2 =>
            ks.all (fun k2 =>
              if (k1 < k2 || (k1 == k2 && v1 == v2)) && !isBwdKilled M useNext v2 k2 then
                (getPairs M usePrev useNext).any (fun t =>
                  t.1 == v1 && t.2.1 == k1 && t.2.2.1 == v2 && t.2.2.2.1 == k2 &&
                  checkPairCert M uF offF uB endB v1 k1 v2 k2 t.2.2.2.2)
              else true))))
  okNohit && okFwdTbl && okBwdTbl && okPairs

def verifyModelWide (M : ModelSpec) : Bool :=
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
  checkBranchWide M false false &&
  checkBranchWide M false true &&
  checkBranchWide M true false &&
  checkBranchWide M true true

lemma extend_two_arcs_wide {N : ℕ} {edges : List (ℕ × ℕ)} {φ : Fin N → V}
    (hφ_inj : Function.Injective φ)
    (h_elt : ∀ e ∈ edges, e.1 < N ∧ e.2 < N)
    (hφ_adj : ∀ e ∈ edges, ∀ (hu : e.1 < N) (hv : e.2 < N), G.Adj (φ ⟨e.1, hu⟩) (φ ⟨e.2, hv⟩))
    (K : (cycleGraph 12).Copy G) {uF uB v1 v2 offF k1 k2 endB : ℕ}
    (huF : uF < N) (huB : uB < N) (hv1 : v1 < N) (hv2 : v2 < N)
    (hk1 : offF < k1) (hk12 : k1 ≤ k2) (hk2 : k2 < endB) (hend : endB ≤ 12)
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

theorem resolve_model_transition [Fintype V] [DecidableRel G.Adj] (hG : GoodG G) {Result : Prop} (of32 : cycleGraph 32 ⊑ G → Result)
    (M : ModelSpec) (hM : verifyModelWide M = true)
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
      Result) :
    Result := by
  -- Unpack verifyModelWide M = true
  have hM' := hM
  simp only [verifyModelWide, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at hM'
  rcases hM' with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hNpos, hpar_len⟩, hb0lt⟩, hb1lt⟩, hb2lt⟩, hprevlt⟩, hnextlt⟩,
    hedges_lt⟩, htargets_ok⟩, hshort_ok⟩, hbr00⟩, hbr01⟩, hbr10⟩, hbr11⟩
  have h_elt : ∀ e ∈ M.edges, e.1 < M.N ∧ e.2 < M.N := fun e he => hedges_lt e he
  let usePrev : Bool := decide (φ ⟨M.prevExt, hprevlt⟩ ∈ Set.range K)
  let useNext : Bool := decide (φ ⟨M.nextA, hnextlt⟩ ∈ Set.range K)
  have hbr : checkBranchWide M usePrev useNext = true := by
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
  -- Unpack checkBranchWide
  have hbr' := hbr
  simp only [checkBranchWide, Bool.and_eq_true] at hbr'
  rcases hbr' with ⟨⟨⟨hokNohit, hokFwdTbl⟩, hokBwdTbl⟩, hokPairs⟩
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
        apply of32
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
          apply of32
          exact single_hit_cycle_walk hG K i2.isLt huB_lt hk2_lt hend_le p.reverse hp_path.reverse
            (fun x hx => by
              rw [Walk.support_reverse, List.mem_reverse] at hx
              obtain ⟨z, _, hz, rfl⟩ := hp_sup x hx
              exact ⟨⟨z, hz⟩, rfl⟩)
            hi2.symm hKB hdisj2 (by rw [Walk.length_reverse, hp_len]; exact hPb.2)
      · -- Both (i1, k1) and (i2, k2) survived!
        have hfk_f : isFwdKilled M usePrev i1.val k1 = false := Bool.eq_false_iff.mpr hfk
        have hbk_f : isBwdKilled M useNext i2.val k2 = false := Bool.eq_false_iff.mpr hbk2
        have horder : k1 < k2 ∨ (k1 = k2 ∧ i1.val = i2.val) := by
          by_cases he : k1 = k2
          · right
            refine ⟨he, ?_⟩
            have hi1' : φ i1 = K (k1 : Fin 12) := hi1
            have hi2' : φ i2 = K (k2 : Fin 12) := hi2
            have hsame : φ i1 = φ i2 := by rw [hi1',hi2',he]
            exact congrArg Fin.val (hφ_inj hsame)
          · left
            omega
        -- Apply pair certificate from hokPairs!
        simp only [List.all_eq_true, List.mem_filter, List.mem_range, Bool.and_eq_true,
          Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hokPairs
        have hpair_any := hokPairs i1.val hv1T k1 ⟨by omega, hk1_gt, hk1_lt⟩
        rw [if_neg hfk] at hpair_any
        simp only [List.all_eq_true, List.mem_filter, List.mem_range, Bool.and_eq_true,
          decide_eq_true_eq] at hpair_any
        have hpair_any2 := hpair_any i2.val hv2T k2 ⟨by omega, hk2_gt, hk2_lt⟩
        have hcond : (k1 < k2 ∨ (k1 = k2 ∧ i1.val = i2.val)) ∧ (!isBwdKilled M useNext i2.val k2) = true := ⟨horder, by simp [hbk_f]⟩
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
          obtain ⟨ψ, hψ_inj, hψ_adj⟩ := extend_two_arcs_wide hφ_inj h_elt hφ_adj K
            huF_lt huB_lt i1.isLt i2.isLt hk1_gt hk1_le_k2 hk2_lt hend_le
            hKF hi1.symm hi2.symm hKB hdisj1 hdisj2
          simp only [checkPairCert, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
            beq_iff_eq] at hcert
          exact False.elim (false_of_badCycle hG hψ_inj hψ_adj hcert.1 (by
            rcases hcert.2 with (h | h) | h
            · exact Or.inl h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr h)))
        | c32 C =>
          obtain ⟨ψ, hψ_inj, hψ_adj⟩ := extend_two_arcs_wide hφ_inj h_elt hφ_adj K
            huF_lt huB_lt i1.isLt i2.isLt hk1_gt hk1_le_k2 hk2_lt hend_le
            hKF hi1.symm hi2.symm hKB hdisj1 hdisj2
          simp only [checkPairCert, Bool.and_eq_true, beq_iff_eq] at hcert
          exact of32 (c32_of_checkC32 hψ_inj hψ_adj hcert.1 hcert.2)
        | theta3 C1 C2 =>
          obtain ⟨ψ, hψ_inj, hψ_adj⟩ := extend_two_arcs_wide hφ_inj h_elt hφ_adj K
            huF_lt huB_lt i1.isLt i2.isLt hk1_gt hk1_le_k2 hk2_lt hend_le
            hKF hi1.symm hi2.symm hKB hdisj1 hdisj2
          simp only [checkPairCert, Bool.and_eq_true] at hcert
          exact False.elim (reject3 hcert.1.1.1 (cleanTheta_of_checkLists hψ_inj hψ_adj hcert.1.1.2 hcert.1.2 hcert.2))
        | theta5 C1 C2 =>
          obtain ⟨ψ, hψ_inj, hψ_adj⟩ := extend_two_arcs_wide hφ_inj h_elt hφ_adj K
            huF_lt huB_lt i1.isLt i2.isLt hk1_gt hk1_le_k2 hk2_lt hend_le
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
      exact of32 (c32_of_checkC32 hψ_inj hψ_adj hokNohit.1 hokNohit.2)
#print axioms extend_two_arcs_wide
#print axioms resolve_model_transition
end ThetaThreeCore
