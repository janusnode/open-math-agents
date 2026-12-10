import OddNextPatch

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
