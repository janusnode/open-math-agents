import Mathlib
/-!
Core graph/path toolkit extracted and independently rechecked from Cameron-Lyons,
PR https://github.com/lefttosolve2/open-math-agents/pull/228811 (downloaded source
SHA256 ead6c11f2fa984da0000e0daf663c69e37be253d09db364b33a789827ad50c68).
The original source was pending when extracted. The new GoodG deliberately omits
both theta exclusions and full ordered-turn coverage. No original H2 claim is
imported or assumed. Core proof bodies are retained; private helpers are exposed
under the new namespace for subsequent checked geometry.
-/
namespace ThetaThreeCore

open SimpleGraph Function Fin.NatCast
open scoped Classical

/-- Clean intersection of two 12-cycles along a path of length `l`. -/
def CleanTheta {V : Type} (G : SimpleGraph V) (l : ℕ) : Prop :=
  ∃ A B : (cycleGraph 12).Copy G,
    (∀ i : Fin 12, A i ∈ Set.range B ↔ i.val ≤ l) ∧
    (∀ i : Fin 12, i.val ≤ l → A i = B i)

/-- Cubic bipartite girth-twelve hypotheses, with no C16. No theta exclusions or turn coverage. -/
structure GoodG {V : Type} (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] : Prop where
  hdeg : ∀ v, G.degree v = 3
  hbip : G.IsBipartite
  h4 : ¬ cycleGraph 4 ⊑ G
  h6 : ¬ cycleGraph 6 ⊑ G
  h8 : ¬ cycleGraph 8 ⊑ G
  h10 : ¬ cycleGraph 10 ⊑ G
  h16 : ¬ cycleGraph 16 ⊑ G

section CoreToolkit

variable {V : Type} {G : SimpleGraph V}

lemma GoodG.girth12 [Fintype V] [DecidableRel G.Adj] (hG : GoodG G) :
    ∀ {v : V} (q : G.Walk v v), q.IsCycle → 12 ≤ q.length := by
  intro v q hq
  have h3 := hq.three_le_length
  have heven := two_colorable_iff_forall_loop_even.mp hG.hbip v q
  obtain ⟨n, hn⟩ := heven
  by_contra hlt
  have hcases : q.length = 4 ∨ q.length = 6 ∨ q.length = 8 ∨ q.length = 10 := by omega
  rcases hcases with hL | hL | hL | hL
  · exact hG.h4 ((cycleGraph_isContained_iff (by decide : 2 < 4)).mpr ⟨v, q, hq, hL⟩)
  · exact hG.h6 ((cycleGraph_isContained_iff (by decide : 2 < 6)).mpr ⟨v, q, hq, hL⟩)
  · exact hG.h8 ((cycleGraph_isContained_iff (by decide : 2 < 8)).mpr ⟨v, q, hq, hL⟩)
  · exact hG.h10 ((cycleGraph_isContained_iff (by decide : 2 < 10)).mpr ⟨v, q, hq, hL⟩)

lemma GoodG.no_cycle_16 [Fintype V] [DecidableRel G.Adj] (hG : GoodG G) {v : V}
    (q : G.Walk v v) (hq : q.IsCycle) : q.length ≠ 16 := fun hL =>
  hG.h16 ((cycleGraph_isContained_iff (by decide : 2 < 16)).mpr ⟨v, q, hq, hL⟩)

lemma GoodG.c32_of_cycle [Fintype V] [DecidableRel G.Adj] (_hG : GoodG G) {v : V}
    (q : G.Walk v v) (hq : q.IsCycle) (hL : q.length = 32) : cycleGraph 32 ⊑ G :=
  (cycleGraph_isContained_iff (by decide : 2 < 32)).mpr ⟨v, q, hq, hL⟩

lemma GoodG.no_odd_cycle [Fintype V] [DecidableRel G.Adj] (hG : GoodG G) {v : V}
    (q : G.Walk v v) : q.length % 2 = 0 := by
  obtain ⟨k, hk⟩ := two_colorable_iff_forall_loop_even.mp hG.hbip v q
  omega

lemma GoodG.exists_bicoloring [Fintype V] [DecidableRel G.Adj] (hG : GoodG G) :
    ∃ col : V → Bool, ∀ {x y : V}, G.Adj x y → col x ≠ col y := by
  obtain ⟨c⟩ := hG.hbip
  refine ⟨fun v => decide ((c v).val = 1), ?_⟩
  intro x y hxy
  have hne : c x ≠ c y := c.valid hxy
  have hx := (c x).isLt
  have hy := (c y).isLt
  intro heq
  apply hne
  apply Fin.ext
  have : ((c x).val = 1) ↔ ((c y).val = 1) := by
    simpa [decide_eq_decide] using heq
  omega

lemma walk_col_parity {col : V → Bool} (hcol : ∀ {x y : V}, G.Adj x y → col x ≠ col y)
    {u v : V} (p : G.Walk u v) : col v = xor (col u) (p.length % 2 == 1) := by
  induction p with
  | nil => simp
  | cons h p' ih =>
    have hxy := hcol h
    rw [ih]
    cases hcu : col _ <;> cases hcv : col _ <;> simp_all <;>
      cases hp : p'.length % 2 with
      | zero => simp [Nat.add_mod, hp]
      | succ r =>
        have hr : r = 0 := by omega
        subst hr
        simp [Nat.add_mod, hp]

lemma GoodG.no_four_distinct_nbrs [Fintype V] [DecidableRel G.Adj] (hG : GoodG G)
    {u a b c d : V}
    (ha : G.Adj u a) (hb : G.Adj u b) (hc : G.Adj u c) (hd : G.Adj u d)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) : False := by
  let s : Finset V := {a, b, c, d}
  have hsub : s ⊆ G.neighborFinset u := by
    intro x hx
    simp only [s, Finset.mem_insert, Finset.mem_singleton] at hx
    rw [SimpleGraph.mem_neighborFinset]
    rcases hx with rfl | rfl | rfl | rfl <;> assumption
  have hcard : s.card = 4 := by
    simp [s, hab, hac, had, hbc, hbd, hcd]
  have hle : s.card ≤ (G.neighborFinset u).card := Finset.card_le_card hsub
  have hdeg : (G.neighborFinset u).card = 3 := hG.hdeg u
  omega

/-- Construct a `Copy` of `cycleGraph n` (`n ≥ 3`) from an injective cyclic map `f : Fin n → V`. -/
def cycleCopyOfFun {n : ℕ} (hn : 3 ≤ n) (f : Fin n → V)
    (hinj : Function.Injective f)
    (hadj : ∀ i : Fin n, G.Adj (f i) (f ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩)) :
    (cycleGraph n).Copy G where
  toHom := {
    toFun := f
    map_rel' := by
      intro i j hij
      cases n with
      | zero => omega
      | succ m =>
        cases m with
        | zero => omega
        | succ k =>
          rw [SimpleGraph.cycleGraph_adj] at hij
          have hstep : ∀ a : Fin (k + 2),
              (⟨(a.val + 1) % (k + 2), Nat.mod_lt _ (by omega)⟩ : Fin (k + 2)) = a + 1 := by
            intro a
            apply Fin.ext
            simp [Fin.val_add]
          rcases hij with h1 | h2
          · have heq : i = j + 1 := (sub_eq_iff_eq_add').mp h1
            rw [heq, ← hstep j]
            exact (hadj j).symm
          · have heq : j = i + 1 := (sub_eq_iff_eq_add').mp h2
            rw [heq, ← hstep i]
            exact hadj i
  }
  injective' := hinj

lemma copy_to_cycle_walk {n : ℕ} (hn : 3 ≤ n) (c : (cycleGraph n).Copy G) :
    ∃ (v : V) (q : G.Walk v v), q.IsCycle ∧ q.length = n :=
  (cycleGraph_isContained_iff (by omega : 2 < n)).mp ⟨c⟩

lemma GoodG.no_cycle_copy [Fintype V] [DecidableRel G.Adj] (hG : GoodG G) {n : ℕ}
    (hn : 3 ≤ n) (hbad : n < 12 ∨ n % 2 = 1 ∨ n = 16) (c : (cycleGraph n).Copy G) : False := by
  obtain ⟨v, q, hq, hlen⟩ := copy_to_cycle_walk hn c
  rcases hbad with h1 | h2 | h3
  · have := hG.girth12 q hq; omega
  · have := hG.no_odd_cycle q; omega
  · exact hG.no_cycle_16 q hq (hlen.trans h3)

lemma walk_first_hit {u v : V} (p : G.Walk u v) (S : Set V) (hv : v ∈ S) :
    ∃ (w : V) (p1 : G.Walk u w) (p2 : G.Walk w v),
      p = p1.append p2 ∧ w ∈ S ∧ ∀ x ∈ p1.support.dropLast, x ∉ S := by
  induction p with
  | nil =>
    exact ⟨_, .nil, .nil, rfl, hv, by simp⟩
  | @cons a b c hab p' ih =>
    by_cases ha : a ∈ S
    · exact ⟨a, .nil, .cons hab p', rfl, ha, by simp⟩
    · obtain ⟨w, p1, p2, hp', hw, hdisj⟩ := ih hv
      refine ⟨w, .cons hab p1, p2, by simp [hp'], hw, ?_⟩
      intro x hx
      have hdrop : (Walk.cons hab p1).support.dropLast = a :: p1.support.dropLast := by
        simp [Walk.support_cons]
        cases hsp : p1.support with
        | nil => exact absurd hsp p1.support_ne_nil
        | cons y ys => simp
      rw [hdrop, List.mem_cons] at hx
      rcases hx with rfl | hx'
      · exact ha
      · exact hdisj x hx'

lemma GoodG.eq_of_isPath_add_le_11 [Fintype V] [DecidableRel G.Adj] (hG : GoodG G)
    {u v : V} (p q : G.Walk u v) (hp : p.IsPath) (hq : q.IsPath)
    (hlen : p.length + q.length ≤ 11) : p = q := by
  induction p with
  | nil =>
    cases q with
    | nil => rfl
    | cons h q' =>
      have hmem : _ ∈ q'.support := Walk.end_mem_support q'
      exact absurd hmem ((Walk.cons_isPath_iff _ _).mp hq).2
  | @cons a b c hab p' ih =>
    cases q with
    | nil =>
      have hmem : a ∈ p'.support := Walk.end_mem_support p'
      exact absurd hmem ((Walk.cons_isPath_iff _ _).mp hp).2
    | @cons _ d _ had q' =>
      have hp' := ((Walk.cons_isPath_iff _ _).mp hp).1
      have ha_p' : a ∉ p'.support := ((Walk.cons_isPath_iff _ _).mp hp).2
      have hq' := ((Walk.cons_isPath_iff _ _).mp hq).1
      have ha_q' : a ∉ q'.support := ((Walk.cons_isPath_iff _ _).mp hq).2
      by_cases hbd : b = d
      · subst hbd
        have heq := ih q' hp' hq' (by simp at hlen; omega)
        rw [heq]
      · obtain ⟨w, p1, p2, hp'eq, hwq', hfirst⟩ :=
          walk_first_hit p' {x | x ∈ q'.support} (Walk.end_mem_support q')
        let q1 : G.Walk d w := q'.takeUntil w hwq'
        have hq1_sub : ∀ x ∈ q1.support, x ∈ q'.support := fun x hx =>
          Walk.support_takeUntil_subset_support q' hwq' hx
        have hq1_path : q1.IsPath := hq'.takeUntil hwq'
        have hp1_path : p1.IsPath := by
          have : (p1.append p2).IsPath := hp'eq ▸ hp'
          exact this.of_append_left
        have hq1_len : q1.length ≤ q'.length := Walk.length_takeUntil_le_length q' hwq'
        have hp1_len : p1.length ≤ p'.length := by
          have := congrArg Walk.length hp'eq
          simp [Walk.length_append] at this
          omega
        let mid : G.Walk b d := p1.append q1.reverse
        have hmid_path : mid.IsPath := by
          rw [Walk.isPath_def]
          have hsup : mid.support = p1.support.dropLast ++ q1.reverse.support := by
            have h1 : p1.support.dropLast ++ [w] = p1.support := by
              have h := List.dropLast_append_getLast p1.support_ne_nil
              rwa [Walk.getLast_support p1] at h
            have h2 : w :: q1.reverse.support.tail = q1.reverse.support := by
              have h := List.cons_head_tail q1.reverse.support_ne_nil
              rwa [Walk.head_support] at h
            conv_lhs => rw [Walk.support_append, ← h1, List.append_assoc, List.singleton_append, h2]
          rw [hsup, List.nodup_append]
          refine ⟨hp1_path.support_nodup.sublist (List.dropLast_sublist _),
            hq1_path.reverse.support_nodup, ?_⟩
          intro x hx1 y hy2 rfl
          rw [Walk.support_reverse, List.mem_reverse] at hy2
          exact hfirst x hx1 (hq1_sub x hy2)
        have ha_mid : a ∉ mid.support := by
          intro ha
          rw [Walk.mem_support_append_iff] at ha
          rcases ha with h1 | h2
          · exact ha_p' (by rw [hp'eq, Walk.mem_support_append_iff]; exact Or.inl h1)
          · rw [Walk.support_reverse, List.mem_reverse] at h2
            exact ha_q' (hq1_sub a h2)
        let cyc : G.Walk a a := Walk.cons hab (mid.concat had.symm)
        have hcyc_cycle : cyc.IsCycle := by
          rw [Walk.cons_isCycle_iff]
          refine ⟨?_, ?_⟩
          · rw [Walk.isPath_def, Walk.support_concat, List.nodup_append]
            refine ⟨hmid_path.support_nodup, List.nodup_singleton a, ?_⟩
            intro x hx1 y hy2 rfl
            rw [List.mem_singleton] at hy2
            subst hy2
            exact ha_mid hx1
          · rw [Walk.edges_concat, List.concat_eq_append, List.mem_append, List.mem_singleton]
            rintro (h1 | h2)
            · exact ha_mid (Walk.fst_mem_support_of_mem_edges _ h1)
            · have : b = d := by
                have := Sym2.eq_iff.mp h2
                rcases this with ⟨rfl, rfl⟩ | ⟨_, h4⟩
                · exact absurd rfl (G.ne_of_adj hab)
                · exact h4
              exact hbd this
        have hcyc_len : cyc.length ≤ 11 := by
          simp only [cyc, mid, Walk.length_cons, Walk.length_concat, Walk.length_append,
            Walk.length_reverse]
          simp only [Walk.length_cons] at hlen
          omega
        have h12 := hG.girth12 cyc hcyc_cycle
        omega

/-- Reparametrize a 12-cycle copy starting at `i` with orientation `flip`. -/
def reparam (c : (cycleGraph 12).Copy G) (i : Fin 12) (flip : Bool) :
    (cycleGraph 12).Copy G where
  toHom := {
    toFun := fun j => c (if flip then i - j else i + j)
    map_rel' := by
      intro a b hab
      apply c.toHom.map_rel'
      revert i flip a b hab
      decide
  }
  injective' := by
    apply c.injective.comp
    revert i flip
    decide

lemma range_reparam (c : (cycleGraph 12).Copy G) (i : Fin 12) (flip : Bool) :
    Set.range (reparam c i flip) = Set.range c := by
  ext v
  constructor
  · rintro ⟨j, rfl⟩; exact ⟨_, rfl⟩
  · rintro ⟨j, rfl⟩
    refine ⟨if flip then i - j else j - i, ?_⟩
    cases flip <;> simp [reparam]

lemma cycle12_adj_step (c : (cycleGraph 12).Copy G) (i : Fin 12) :
    G.Adj (c i) (c (i + 1)) :=
  c.toHom.map_rel' (by revert i; decide)

lemma cycle12_adj_pred (c : (cycleGraph 12).Copy G) (i : Fin 12) :
    G.Adj (c i) (c (i - 1)) :=
  c.toHom.map_rel' (by revert i; decide)

/-- Forward arc walk of length `d` along a 12-cycle `c` starting at `s`. -/
def fwdArc (c : (cycleGraph 12).Copy G) (s : Fin 12) :
    (d : ℕ) → G.Walk (c s) (c (s + (d : Fin 12)))
  | 0 => Walk.nil.copy rfl (by simp)
  | d + 1 =>
    (fwdArc c s d).concat (by
      have := cycle12_adj_step c (s + (d : Fin 12))
      simpa [add_assoc] using this)

lemma fwdArc_length (c : (cycleGraph 12).Copy G) (s : Fin 12) (d : ℕ) :
    (fwdArc c s d).length = d := by
  induction d with
  | zero => simp [fwdArc]
  | succ d ih => simp [fwdArc, ih]

lemma fwdArc_support (c : (cycleGraph 12).Copy G) (s : Fin 12) (d : ℕ) :
    (fwdArc c s d).support = (List.range (d + 1)).map (fun t : ℕ => c (s + (t : Fin 12))) := by
  induction d with
  | zero => simp [fwdArc]
  | succ d ih =>
    simp only [fwdArc, Walk.support_concat, ih, List.range_succ, List.map_append, List.map_singleton]

lemma fwdArc_isPath (c : (cycleGraph 12).Copy G) (s : Fin 12) (d : ℕ) (hd : d ≤ 11) :
    (fwdArc c s d).IsPath := by
  rw [Walk.isPath_def, fwdArc_support]
  rw [List.nodup_map_iff_inj_on List.nodup_range]
  intro a ha b hb heq
  rw [List.mem_range] at ha hb
  have h1 : s + (a : Fin 12) = s + (b : Fin 12) := c.injective heq
  have h2 : (a : Fin 12) = (b : Fin 12) := add_left_cancel h1
  have h3 := congrArg Fin.val h2
  simp [Fin.val_natCast, Nat.mod_eq_of_lt (by omega : a < 12),
    Nat.mod_eq_of_lt (by omega : b < 12)] at h3
  exact h3

def bwdArc (c : (cycleGraph 12).Copy G) (s : Fin 12) (d : ℕ) :
    G.Walk (c s) (c (s - (d : Fin 12))) :=
  (fwdArc (reparam c s true) 0 d).copy (by simp [reparam]) (by simp [reparam])

lemma bwdArc_length (c : (cycleGraph 12).Copy G) (s : Fin 12) (d : ℕ) :
    (bwdArc c s d).length = d := by
  simp [bwdArc, fwdArc_length]

lemma bwdArc_isPath (c : (cycleGraph 12).Copy G) (s : Fin 12) (d : ℕ) (hd : d ≤ 11) :
    (bwdArc c s d).IsPath := by
  simpa [bwdArc] using fwdArc_isPath (reparam c s true) 0 d hd

lemma bwdArc_support (c : (cycleGraph 12).Copy G) (s : Fin 12) (d : ℕ) :
    (bwdArc c s d).support = (List.range (d + 1)).map (fun t : ℕ => c (s - (t : Fin 12))) := by
  rw [bwdArc, Walk.support_copy, fwdArc_support]
  simp [reparam]

lemma short_arc_walk (c : (cycleGraph 12).Copy G) (i j : Fin 12) :
    ∃ p : G.Walk (c i) (c j), p.IsPath ∧
      p.length = min (j - i).val (i - j).val ∧ p.length ≤ 6 ∧
      (∀ x ∈ p.support, x ∈ Set.range c) := by
  by_cases hle : (j - i).val ≤ (i - j).val
  · have h6 : (j - i).val ≤ 6 := by revert i j hle; decide
    have hend : i + ((j - i).val : Fin 12) = j := by revert i j; decide
    refine ⟨(fwdArc c i (j - i).val).copy rfl (congrArg c hend), ?_, ?_, ?_, ?_⟩
    · simpa using fwdArc_isPath c i (j - i).val (by omega)
    · simp [fwdArc_length, Nat.min_eq_left hle]
    · simp [fwdArc_length]; omega
    · intro x hx
      rw [Walk.support_copy, fwdArc_support, List.mem_map] at hx
      rcases hx with ⟨t, _, rfl⟩
      exact ⟨_, rfl⟩
  · have h6 : (i - j).val ≤ 6 := by revert i j hle; decide
    have hend : i - ((i - j).val : Fin 12) = j := by revert i j; decide
    refine ⟨(bwdArc c i (i - j).val).copy rfl (congrArg c hend), ?_, ?_, ?_, ?_⟩
    · simpa using bwdArc_isPath c i (i - j).val (by omega)
    · simp [bwdArc_length, Nat.min_eq_right (le_of_not_ge hle)]
    · simp [bwdArc_length]; omega
    · intro x hx
      rw [Walk.support_copy, bwdArc_support, List.mem_map] at hx
      rcases hx with ⟨t, _, rfl⟩
      exact ⟨_, rfl⟩

/-- Construct a simple cycle copy from a `Nodup` list `L : List V` of length `≥ 3` with cyclic adjacency. -/
lemma copy_of_list_V (L : List V) (h3 : 3 ≤ L.length) (hnd : L.Nodup)
    (hadj : ∀ (i : ℕ) (hi : i < L.length),
      G.Adj (L[i]'hi) (L[(i + 1) % L.length]'(Nat.mod_lt _ (by omega)))) :
    ∃ c : (cycleGraph L.length).Copy G, ∀ i : Fin L.length, c i = L[i.val]'i.isLt := by
  let f : Fin L.length → V := fun i => L[i.val]'i.isLt
  have hinj : Function.Injective f := by
    intro i j hij
    have hidx := (List.Nodup.getElem_inj_iff hnd).mp hij
    exact Fin.ext hidx
  refine ⟨cycleCopyOfFun h3 f hinj (fun i => hadj i.val i.isLt), fun _ => rfl⟩

/-- Build a simple path walk from a nonempty `Nodup` list `L : List V` with consecutive adjacency. -/
lemma walk_of_list_V : ∀ (L : List V) (hne : L ≠ []) (hnd : L.Nodup)
    (_hadj : ∀ (i : ℕ) (hi : i + 1 < L.length), G.Adj (L[i]'(by omega)) (L[i + 1]'hi)),
    ∃ p : G.Walk (L.head hne) (L.getLast hne),
      p.IsPath ∧ p.length = L.length - 1 ∧ p.support = L
  | [], hne, _, _ => absurd rfl hne
  | [a], _, _, _ => ⟨Walk.nil, Walk.IsPath.nil, rfl, rfl⟩
  | a :: b :: rest, _, hnd, hadj => by
    have hnd' : (b :: rest).Nodup := (List.nodup_cons.mp hnd).2
    have ha_not : a ∉ b :: rest := (List.nodup_cons.mp hnd).1
    have hadj' : ∀ (i : ℕ) (hi : i + 1 < (b :: rest).length),
        G.Adj ((b :: rest)[i]'(by omega)) ((b :: rest)[i + 1]'hi) := fun i hi =>
      hadj (i + 1) (by simpa using hi)
    obtain ⟨p', hp'path, hp'len, hp'sup⟩ :=
      walk_of_list_V (b :: rest) (List.cons_ne_nil _ _) hnd' hadj'
    have hab : G.Adj a b := hadj 0 (by simp)
    let p1 : G.Walk b ((a :: b :: rest).getLast (List.cons_ne_nil _ _)) :=
      p'.copy List.head_cons (List.getLast_cons (List.cons_ne_nil b rest)).symm
    have hp1_sup : p1.support = b :: rest := by
      dsimp only [p1]; rw [Walk.support_copy, hp'sup]
    have hp1_len : p1.length = rest.length := by
      dsimp only [p1]; rw [Walk.length_copy, hp'len]; simp
    have hcons_path : (Walk.cons hab p1).IsPath := by
      rw [Walk.isPath_def, Walk.support_cons, hp1_sup]
      exact List.nodup_cons.mpr ⟨ha_not, hnd'⟩
    refine ⟨Walk.cons hab p1, hcons_path, ?_, ?_⟩
    · change (Walk.cons hab p1).length = (a :: b :: rest).length - 1
      rw [Walk.length_cons, hp1_len]
      simp
    · change (Walk.cons hab p1).support = a :: b :: rest
      rw [Walk.support_cons, hp1_sup]

lemma walk_adj_getElem_succ {u v : V} :
    ∀ (p : G.Walk u v) (i : ℕ) (hi : i + 1 < p.support.length),
      G.Adj (p.support[i]'(by omega)) (p.support[i + 1]'hi)
  | .nil, _, hi => by simp at hi
  | @Walk.cons _ _ a b _ h p', 0, _ => by
    have h0 : p'.support[0]'(by rw [Walk.length_support]; omega) = b := by
      have := Walk.head_support p'
      rwa [List.head_eq_getElem] at this
    simpa [Walk.support_cons, h0] using h
  | .cons _ p', i + 1, hi => walk_adj_getElem_succ p' i (by simpa [Walk.support_cons] using hi)

end CoreToolkit


#print axioms GoodG.eq_of_isPath_add_le_11
#print axioms GoodG.no_cycle_copy
end ThetaThreeCore
