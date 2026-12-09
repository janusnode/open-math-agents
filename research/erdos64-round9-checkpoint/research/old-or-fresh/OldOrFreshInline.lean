import OddLeafEvidence
import OddRowRoots
/-! Checked old-or-fresh extension and complete degree-two old-case certificates. -/

/- Source: OldOrFresh.lean -/

namespace OldOrFresh
open SimpleGraph Function OddContact

theorem third_neighbor {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hdeg : ∀ v, G.degree v = 3) {x p q : V}
    (_hp : G.Adj x p) (_hq : G.Adj x q) (hpq : p ≠ q) :
    ∃ w, G.Adj x w ∧ w ≠ p ∧ w ≠ q := by
  classical
  by_contra hn
  have hsub : G.neighborFinset x ⊆ ({p,q} : Finset V) := by
    intro w hw
    have hh : w = p ∨ w = q := by
      by_contra h
      exact hn ⟨w,(G.mem_neighborFinset _ _).mp hw,(not_or.mp h).1,(not_or.mp h).2⟩
    simpa only [Finset.mem_insert,Finset.mem_singleton] using hh
  have hle := Finset.card_le_card hsub
  have hc : (G.neighborFinset x).card = 3 := hdeg x
  have hd : ({p,q} : Finset V).card = 2 := by simp [hpq]
  omega

def addOldCopy {n : ℕ} {V : Type*} {G : SimpleGraph V} (es : List (ℕ × ℕ))
    (f : (natEdgeGraph n es).Copy G) (root c : Fin n) (hadj : G.Adj (f root) (f c)) :
    (natEdgeGraph n (es++[(root.val,c.val)])).Copy G where
  toHom := {
    toFun := f
    map_rel' := by
      intro u v h
      change u ≠ v ∧ ((u.val,v.val) ∈ es++[(root.val,c.val)] ∨
        (v.val,u.val) ∈ es++[(root.val,c.val)]) at h
      have one (a b : Fin n) (hneq : a ≠ b)
          (he : (a.val,b.val) ∈ es++[(root.val,c.val)]) : G.Adj (f a) (f b) := by
        rcases List.mem_append.mp he with hold | hnew
        · exact f.toHom.map_rel' ⟨hneq,Or.inl hold⟩
        · have hh := List.mem_singleton.mp hnew
          have ha : a = root := Fin.ext (congrArg Prod.fst hh)
          have hb : b = c := Fin.ext (congrArg Prod.snd hh)
          simpa only [ha,hb] using hadj
      rcases h.2 with he | he
      · exact one u v h.1 he
      · exact (one v u h.1.symm he).symm
  }
  injective' := f.injective

def oldVertex {n : ℕ} (u : Fin n) : Fin (n+1) := ⟨u.val,by omega⟩

def freshLabels {n : ℕ} {V : Type*} {H : SimpleGraph (Fin n)} {G : SimpleGraph V}
    (f : H.Copy G) (w : V) (u : Fin (n+1)) : V :=
  if h : u.val < n then f ⟨u.val,h⟩ else w

@[simp] theorem freshLabels_old {n : ℕ} {V : Type*}
    {H : SimpleGraph (Fin n)} {G : SimpleGraph V} (f : H.Copy G) (w : V) (u : Fin n) :
    freshLabels f w (oldVertex u) = f u := by
  simp [freshLabels,oldVertex,u.isLt]

@[simp] theorem freshLabels_last {n : ℕ} {V : Type*}
    {H : SimpleGraph (Fin n)} {G : SimpleGraph V} (f : H.Copy G) (w : V) :
    freshLabels f w (Fin.last n) = w := by simp [freshLabels]

theorem freshLabels_injective {n : ℕ} {V : Type*}
    {H : SimpleGraph (Fin n)} {G : SimpleGraph V} (f : H.Copy G) (w : V)
    (hfresh : w ∉ Set.range f) : Injective (freshLabels f w) := by
  intro a b he
  by_cases ha : a.val < n <;> by_cases hb : b.val < n
  · have hh : f ⟨a.val,ha⟩ = f ⟨b.val,hb⟩ := by simpa only [freshLabels,dif_pos ha,dif_pos hb] using he
    exact Fin.ext (congrArg (fun z : Fin n => z.val) (f.injective hh))
  · have hh : f ⟨a.val,ha⟩ = w := by simpa only [freshLabels,dif_pos ha,dif_neg hb] using he
    exact False.elim (hfresh ⟨⟨a.val,ha⟩,hh⟩)
  · have hh : w = f ⟨b.val,hb⟩ := by simpa only [freshLabels,dif_neg ha,dif_pos hb] using he
    exact False.elim (hfresh ⟨⟨b.val,hb⟩,hh.symm⟩)
  · apply Fin.ext
    have := a.isLt
    have := b.isLt
    omega

def freshStarCopy {n : ℕ} {V : Type*} {G : SimpleGraph V} (es : List (ℕ × ℕ))
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n)
    (f : (natEdgeGraph n es).Copy G) (root : Fin n) (w : V)
    (hadj : G.Adj (f root) w) (hfresh : w ∉ Set.range f) :
    (natEdgeGraph (n+1) (es++[(root.val,n)])).Copy G where
  toHom := {
    toFun := freshLabels f w
    map_rel' := by
      intro u v h
      change u ≠ v ∧ ((u.val,v.val) ∈ es++[(root.val,n)] ∨
        (v.val,u.val) ∈ es++[(root.val,n)]) at h
      have one (a b : Fin (n+1)) (hneq : a ≠ b)
          (he : (a.val,b.val) ∈ es++[(root.val,n)]) :
          G.Adj (freshLabels f w a) (freshLabels f w b) := by
        rcases List.mem_append.mp he with hold | hnew
        · have hu := (hb (a.val,b.val) hold).1
          have hv := (hb (a.val,b.val) hold).2
          have hh : G.Adj (f ⟨a.val,hu⟩) (f ⟨b.val,hv⟩) := by
            apply f.toHom.map_rel'
            refine ⟨?_,Or.inl hold⟩
            intro heq
            exact hneq (Fin.ext (congrArg (fun z : Fin n => z.val) heq))
          simpa only [freshLabels,dif_pos hu,dif_pos hv] using hh
        · have hh := List.mem_singleton.mp hnew
          have ha : a = oldVertex root := Fin.ext (congrArg Prod.fst hh)
          have hb' : b = Fin.last n := Fin.ext (congrArg Prod.snd hh)
          simpa only [ha,hb',freshLabels_old,freshLabels_last] using hadj
      rcases h.2 with he | he
      · exact one u v h.1 he
      · exact (one v u h.1.symm he).symm
  }
  injective' := freshLabels_injective f w hfresh

@[simp] theorem freshStarCopy_old {n : ℕ} {V : Type*} {G : SimpleGraph V}
    (es : List (ℕ × ℕ)) (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n)
    (f : (natEdgeGraph n es).Copy G) (root : Fin n) (w : V)
    (hadj : G.Adj (f root) w) (hfresh : w ∉ Set.range f) (u : Fin n) :
    freshStarCopy es hb f root w hadj hfresh (oldVertex u) = f u :=
  freshLabels_old f w u

theorem old_or_fresh_extension {n : ℕ} {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v = 3) (es : List (ℕ × ℕ))
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n)
    (f : (natEdgeGraph n es).Copy G) (root p q : Fin n)
    (hp : (natEdgeGraph n es).Adj root p) (hq : (natEdgeGraph n es).Adj root q)
    (hpq : p ≠ q) :
    (∃ c : Fin n, c ≠ root ∧ c ≠ p ∧ c ≠ q ∧
      Nonempty ((natEdgeGraph n (es++[(root.val,c.val)])).Copy G)) ∨
    Nonempty ((natEdgeGraph (n+1) (es++[(root.val,n)])).Copy G) := by
  classical
  obtain ⟨w,hw,hwp,hwq⟩ := third_neighbor (G := G) hdeg (x := f root) (p := f p) (q := f q)
    (f.toHom.map_rel' hp) (f.toHom.map_rel' hq)
    (fun h => hpq (f.injective h))
  by_cases hold : w ∈ Set.range f
  · obtain ⟨c,hc⟩ := hold
    have hadj : G.Adj (f root) (f c) := by simpa only [hc] using hw
    refine Or.inl ⟨c,?_,?_,?_,⟨addOldCopy es f root c hadj⟩⟩
    · intro he
      subst c
      exact hadj.ne rfl
    · intro he
      apply hwp
      exact hc.symm.trans (congrArg f he)
    · intro he
      apply hwq
      exact hc.symm.trans (congrArg f he)
  · exact Or.inr ⟨freshStarCopy es hb f root w hw hold⟩

theorem no_copy_of_degree_four {U V : Type*} [Fintype U] [Fintype V]
    (H : SimpleGraph U) (G : SimpleGraph V) [DecidableRel H.Adj] [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v ≤ 3) (u : U) (hu : 4 ≤ H.degree u) :
    ¬Nonempty (H.Copy G) := by
  rintro ⟨f⟩
  have hle := f.degree_le u
  have hg := hdeg (f u)
  omega

#print axioms third_neighbor
#print axioms freshStarCopy
#print axioms old_or_fresh_extension
#print axioms no_copy_of_degree_four
end OldOrFresh

/- Source: GraphRealization.lean -/

/-! Bounded graph realization reused from the checked Janus R8 PatchData.
Only labels occurring on listed edges need to be injected. -/
namespace OldOrFresh
open SimpleGraph Function OddContact

theorem vertex_bound_of_edges {es : List (ℕ × ℕ)} {n z : ℕ}
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) (hz : z ∈ Vertices es) : z < n := by
  rcases hz with ⟨⟨u,v⟩,he,hz⟩
  obtain ⟨hu,hv,_⟩ := hb (u,v) he
  rcases hz with rfl | rfl
  · exact hu
  · exact hv

def boundedLabels (n : ℕ) (hn : 0 < n) (z : ℕ) : Fin n := ⟨z%n,Nat.mod_lt z hn⟩

def boundedEdgeRealization {n : ℕ} (hn : 0 < n) (es : List (ℕ × ℕ))
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    EdgeRealization es (natEdgeGraph n es) where
  labels := boundedLabels n hn
  injective := by
    intro x hx y hy hxy
    have hx' := vertex_bound_of_edges hb hx
    have hy' := vertex_bound_of_edges hb hy
    have he := congrArg Fin.val hxy
    change x%n = y%n at he
    simpa only [Nat.mod_eq_of_lt hx',Nat.mod_eq_of_lt hy'] using he
  adjacent := by
    intro u v huv
    obtain ⟨hu,hv,hne⟩ := hb (u,v) huv
    change boundedLabels n hn u ≠ boundedLabels n hn v ∧
      (((boundedLabels n hn u).val,(boundedLabels n hn v).val) ∈ es ∨
       ((boundedLabels n hn v).val,(boundedLabels n hn u).val) ∈ es)
    refine ⟨?_,Or.inl ?_⟩
    · intro he
      apply hne
      have he' := congrArg Fin.val he
      simpa only [boundedLabels,Nat.mod_eq_of_lt hu,Nat.mod_eq_of_lt hv] using he'
    · simpa only [boundedLabels,Nat.mod_eq_of_lt hu,Nat.mod_eq_of_lt hv] using huv

def mapRealization {U V : Type*} {H : SimpleGraph U} {G : SimpleGraph V}
    {es : List (ℕ × ℕ)} (R : EdgeRealization es H) (f : H.Copy G) : EdgeRealization es G where
  labels u := f (R.labels u)
  injective := by
    intro u hu v hv he
    exact R.injective hu hv (f.injective he)
  adjacent u v huv := f.toHom.map_rel' (R.adjacent u v huv)

def realizationOfCopy {n : ℕ} {V : Type*} {G : SimpleGraph V}
    (hn : 0 < n) (es : List (ℕ × ℕ))
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2)
    (f : (natEdgeGraph n es).Copy G) : EdgeRealization es G :=
  mapRealization (boundedEdgeRealization hn es hb) f

#print axioms realizationOfCopy
end OldOrFresh

/- Source: RootCaseCover.lean -/

namespace OldOrFresh
open SimpleGraph Function OddContact
open Fin.NatCast

theorem other_port_cases {U V : Type*} [Fintype V]
    {H : SimpleGraph U} {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v = 3) (f : H.Copy G)
    (E : (cycleGraph 12).Copy G) (center anchor p q : U)
    (ha : H.Adj center anchor) (hp : H.Adj center p) (hq : H.Adj center q)
    (hap : anchor ≠ p) (haq : anchor ≠ q) (hpq : p ≠ q)
    (h0 : E 0 = f center) (h1 : E 1 = f anchor) :
    E 11 = f p ∨ E 11 = f q := by
  classical
  have hN := ThetaTwoCoverage.neighborFinset_of_three hdeg (f center) (f anchor) (f p) (f q)
    (f.toHom.map_rel' ha) (f.toHom.map_rel' hp) (f.toHom.map_rel' hq)
    (fun h => hap (f.injective h)) (fun h => haq (f.injective h)) (fun h => hpq (f.injective h))
  have hadj : G.Adj (f center) (E 11) := by
    rw [←h0]
    exact E.toHom.map_rel' (by decide)
  have hh := (G.mem_neighborFinset _ _).mpr hadj
  rw [hN] at hh
  simp only [Finset.mem_insert,Finset.mem_singleton] at hh
  rcases hh with h | h | h
  · exact False.elim ((by decide : (11 : Fin 12) ≠ 1) (E.injective (h.trans h1.symm)))
  · exact Or.inl h
  · exact Or.inr h

/-- A new C12 may use either nonmatching old neighbor. Each case records the
other neighbor as absent; selecting just one row would not be complete. -/
theorem both_root_cases_cover {U V : Type*} [Fintype U] [DecidableEq U] [Fintype V]
    {H : SimpleGraph U} {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v = 3)
    (hmin : ∀ v (r : G.Walk v v), r.IsCycle → 12 ≤ r.length)
    (f : H.Copy G) (E : (cycleGraph 12).Copy G) (center anchor p q : U)
    (ha : H.Adj center anchor) (hp : H.Adj center p) (hq : H.Adj center q)
    (hap : anchor ≠ p) (haq : anchor ≠ q) (hpq : p ≠ q)
    (h0 : E 0 = f center) (h1 : E 1 = f anchor) :
    (E 11 = f p ∧ RootExact f E (rowRootSupport center anchor p q)
      (rowRootAssignment center anchor p)) ∨
    (E 11 = f q ∧ RootExact f E (rowRootSupport center anchor q p)
      (rowRootAssignment center anchor q)) := by
  rcases other_port_cases hdeg f E center anchor p q ha hp hq hap haq hpq h0 h1 with h | h
  · exact Or.inl ⟨h,rowRoot_exact hmin f E center anchor p q h0 h1 h hq haq.symm hpq.symm⟩
  · exact Or.inr ⟨h,rowRoot_exact hmin f E center anchor q p h0 h1 h hp hap.symm hpq⟩

#print axioms other_port_cases
#print axioms both_root_cases_cover
end OldOrFresh

/- Source: NoCopiesClosure.lean -/

namespace OldOrFresh
open SimpleGraph OddContact

theorem no_copy_of_old_and_fresh_closed {n : ℕ} {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v = 3) (es : List (ℕ × ℕ))
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n) (root p q : Fin n)
    (hp : (natEdgeGraph n es).Adj root p) (hq : (natEdgeGraph n es).Adj root q) (hpq : p ≠ q)
    (hold : ∀ c : Fin n, c ≠ root → c ≠ p → c ≠ q →
      ¬Nonempty ((natEdgeGraph n (es++[(root.val,c.val)])).Copy G))
    (hfresh : ¬Nonempty ((natEdgeGraph (n+1) (es++[(root.val,n)])).Copy G)) :
    ¬Nonempty ((natEdgeGraph n es).Copy G) := by
  rintro ⟨f⟩
  rcases old_or_fresh_extension hdeg es hb f root p q hp hq hpq with ⟨c,hc,hcp,hcq,hcopy⟩ | hcopy
  · exact hold c hc hcp hcq hcopy
  · exact hfresh hcopy

def NoTargetCopy {V : Type*} (G : SimpleGraph V) (t : NextTarget) : Prop :=
  ¬Nonempty ((natEdgeGraph t.vertexCount t.edges).Copy G)

theorem no_copy_of_target_transition {V : Type*} {G : SimpleGraph V}
    (source : NextTarget) (targets : List NextTarget)
    (transition : ∀ _f : (natEdgeGraph source.vertexCount source.edges).Copy G,
      ∃ (index : ℕ) (target : NextTarget), targets[index]? = some target ∧
        Nonempty ((natEdgeGraph target.vertexCount target.edges).Copy G))
    (closed : ∀ (index : ℕ) (target : NextTarget), targets[index]? = some target → NoTargetCopy G target) :
    NoTargetCopy G source := by
  rintro ⟨f⟩
  obtain ⟨index,target,ht,hcopy⟩ := transition f
  exact closed index target ht hcopy

/-- A finite concrete DAG can assign decreasing ranks. Every edge callback
must be proved by concrete row theorems; no closure premise is hidden. -/
theorem no_copies_of_ranked_transitions {ι V : Type*} {G : SimpleGraph V}
    (models : ι → NextTarget) (rank : ι → ℕ)
    (step : ∀ i, ∀ _f : (natEdgeGraph (models i).vertexCount (models i).edges).Copy G,
      ∃ j, rank j < rank i ∧ Nonempty ((natEdgeGraph (models j).vertexCount (models j).edges).Copy G)) :
    ∀ i, NoTargetCopy G (models i) := by
  have h : ∀ r, ∀ i, rank i = r → NoTargetCopy G (models i) := by
    intro r
    induction r using Nat.strong_induction_on with
    | h r ih =>
      intro i hi hf
      obtain ⟨f⟩ := hf
      obtain ⟨j,hj,hcopy⟩ := step i f
      exact ih (rank j) (by omega) j rfl hcopy
  exact fun i => h (rank i) i rfl

#print axioms no_copy_of_old_and_fresh_closed
#print axioms no_copy_of_target_transition
#print axioms no_copies_of_ranked_transitions
end OldOrFresh

/- Source: DegreeTwoOldCases.lean -/

namespace OldOrFresh.DegreeTwoCase
open SimpleGraph OddContact
open Fin.NatCast

def seedEdges : List (ℕ × ℕ) := [(0,2),(0,4),(0,13),(1,9),(1,10),(1,16),(2,12),(2,18),(3,15),(3,17),(3,23),(4,5),(5,6),(6,7),(7,8),(8,9),(10,11),(10,29),(11,12),(13,14),(14,15),(15,24),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23),(24,25),(25,26),(26,27),(27,28),(28,29)]
def seedGraph : SimpleGraph (Fin 30) := natEdgeGraph 30 seedEdges
def oldEdges (c : Fin 30) : List (ℕ × ℕ) := seedEdges++[(4,c.val)]
def oldGraph (c : Fin 30) : SimpleGraph (Fin 30) := natEdgeGraph 30 (oldEdges c)
def freshGraph : SimpleGraph (Fin 31) := natEdgeGraph 31 (seedEdges++[(4,30)])
instance : DecidableRel seedGraph.Adj := by unfold seedGraph; infer_instance
instance (c : Fin 30) : DecidableRel (oldGraph c).Adj := by unfold oldGraph; infer_instance
instance : DecidableRel freshGraph.Adj := by unfold freshGraph; infer_instance

def oldWitness : Fin 30 → RejectionWitness := ![(.shortCycle []),(.degreeFour 1 [4,9,10,16]),(.degreeFour 2 [0,4,12,18]),(.degreeFour 3 [4,15,17,23]),(.shortCycle []),(.shortCycle []),(.shortCycle [0,2,12,11,10,1,9,8,7,6,4]),(.shortCycle [0,2,12,11,10,1,9,8,7,4]),(.shortCycle [0,2,12,11,10,1,9,8,4]),(.shortCycle [0,2,12,11,10,1,9,4]),(.degreeFour 10 [1,4,11,29]),(.shortCycle [0,2,12,11,4]),(.shortCycle [0,2,12,4]),(.oddCycle [0,2,12,11,10,1,9,8,7,6,5,4,13]),(.shortCycle [0,4,14,13]),(.degreeFour 15 [3,4,14,24]),(.shortCycle [0,2,12,11,10,1,16,4]),(.oddCycle [0,2,12,11,10,1,9,8,7,6,5,4,17,3,15,14,13]),(.cycle16 [0,2,12,11,10,1,16,17,3,23,22,21,20,19,18,4]),(.oddCycle [0,2,12,11,10,1,9,8,7,6,5,4,19,20,21,22,23,3,15,14,13]),(.shortCycle [0,2,18,19,20,4]),(.oddCycle [0,2,12,11,10,1,9,8,7,6,5,4,21,22,23,3,15,14,13]),(.cycle16 [0,2,12,11,10,29,28,27,26,25,24,15,3,23,22,4]),(.oddCycle [0,2,12,11,10,1,9,8,7,6,5,4,23,3,15,14,13]),(.cycle16 [0,2,12,11,10,1,9,8,7,6,5,4,24,15,14,13]),(.oddCycle [0,2,12,11,10,1,9,8,7,6,5,4,25,24,15,14,13]),(.shortCycle [0,2,12,11,10,29,28,27,26,4]),(.oddCycle [0,2,12,11,10,1,9,8,7,6,5,4,27,26,25,24,15,14,13]),(.cycle16 [0,2,12,11,10,1,16,17,3,15,24,25,26,27,28,4]),(.oddCycle [0,2,12,11,10,1,9,8,7,6,5,4,29,28,27,26,25,24,15,14,13])]

theorem old_edges_bounded : ∀ c : Fin 30, c ≠ 4 →
    ∀ e ∈ oldEdges c, e.1 < 30 ∧ e.2 < 30 ∧ e.1 ≠ e.2 := by decide

theorem all_old_witnesses_valid : ∀ c : Fin 30, c ≠ 4 → c ≠ 0 → c ≠ 5 →
    WitnessValid (oldEdges c) (oldWitness c) := by decide

theorem source_bounds : ∀ e ∈ seedEdges, e.1 < 30 ∧ e.2 < 30 := by decide

theorem root_neighbors : seedGraph.neighborFinset 4 = {0,5} := by decide

theorem no_old_copies {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (avoid : AvoidsBadWitnesses G)
    (c : Fin 30) (hc : c ≠ 4) (h0 : c ≠ 0) (h5 : c ≠ 5) :
    ¬Nonempty ((oldGraph c).Copy G) := by
  rintro ⟨f⟩
  let R := realizationOfCopy (by decide : 0 < 30) (oldEdges c) (old_edges_bounded c hc) f
  exact false_of_valid_witness R.labels R.injective R.adjacent avoid (all_old_witnesses_valid c hc h0 h5)

theorem fresh_star_of_seed_copy {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hdeg : ∀ v, G.degree v = 3) (avoid : AvoidsBadWitnesses G)
    (f : seedGraph.Copy G) : Nonempty (freshGraph.Copy G) := by
  rcases old_or_fresh_extension hdeg seedEdges source_bounds f (4 : Fin 30) (0 : Fin 30) (5 : Fin 30)
    (by decide) (by decide) (by decide) with ⟨c,hc,h0,h5,hcopy⟩ | hcopy
  · exact False.elim (no_old_copies G avoid c hc h0 h5 hcopy)
  · exact hcopy

#print axioms all_old_witnesses_valid
#print axioms no_old_copies
#print axioms fresh_star_of_seed_copy
end OldOrFresh.DegreeTwoCase

/- Source: DegreeTwoRootCover.lean -/

namespace OldOrFresh.DegreeTwoCase
open SimpleGraph OddContact
open Fin.NatCast

/-- Exact two-row cover for the sole unsaturated source, after the old cases
have been positively rejected: K11 is either old nonmate0 or fresh neighbor30. -/
theorem fresh_star_root_cases {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hdeg : ∀ v, G.degree v = 3)
    (hmin : ∀ v (q : G.Walk v v), q.IsCycle → 12 ≤ q.length)
    (f : freshGraph.Copy G) (E : (cycleGraph 12).Copy G)
    (h0 : E 0 = f 4) (h1 : E 1 = f 5) :
    (E 11 = f 0 ∧ RootExact f E
      (rowRootSupport (4 : Fin 31) 5 0 30) (rowRootAssignment (4 : Fin 31) 5 0)) ∨
    (E 11 = f 30 ∧ RootExact f E
      (rowRootSupport (4 : Fin 31) 5 30 0) (rowRootAssignment (4 : Fin 31) 5 30)) :=
  both_root_cases_cover hdeg hmin f E (4 : Fin 31) 5 0 30
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h0 h1

/-- Bottom-up attachment point. The fresh-star closure must be supplied by
the two concrete row theorems; it is not an assumed theorem of this module. -/
theorem close_seed_from_fresh {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hdeg : ∀ v, G.degree v = 3) (avoid : AvoidsBadWitnesses G)
    (hclosed : ¬Nonempty (freshGraph.Copy G)) : ¬Nonempty (seedGraph.Copy G) := by
  rintro ⟨f⟩
  exact hclosed (fresh_star_of_seed_copy G hdeg avoid f)

#print axioms fresh_star_root_cases
#print axioms close_seed_from_fresh
end OldOrFresh.DegreeTwoCase
