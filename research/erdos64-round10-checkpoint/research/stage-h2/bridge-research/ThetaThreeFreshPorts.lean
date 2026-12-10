import ThetaThreeSeed20
import CoveredGraphEnumeration
import OldOrFresh

/-! Fresh neighbors at the two internal vertices of the shared theta3 path.
Only cubic degree and girth twelve are used for freshness. Bipartiteness
separates the two ports. The final 22-vertex graph has two dangling ports;
it is not the saturated 22-vertex K4 subdivision. -/
namespace ThetaThreeSeed20
open SimpleGraph Function Fin.NatCast

theorem neighbor_outside_faces {V : Type*} {G : SimpleGraph V}
    (hmin : ∀ v (q : G.Walk v v), q.IsCycle → 12≤q.length)
    (f : graph.Copy G) (i : Fin 12)
    (hc : a i=b i) (hn : a (i+1)=b (i+1)) (hp : a (i+11)=b (i+11))
    (w : V) (hadj : G.Adj (f (a i)) w)
    (hnext : w≠f (a (i+1))) (hprev : w≠f (a (i+11))) :
    w ∉ Set.range f := by
  have hA : w ∉ Set.range (f.comp a) :=
    CoveredContact.unused_neighbor_not_on_cycle hmin (f.comp a) i w hadj hnext hprev
  have hB : w ∉ Set.range (f.comp b) := by
    apply CoveredContact.unused_neighbor_not_on_cycle hmin (f.comp b) i w
    · change G.Adj (f (b i)) w
      rw [←hc]
      exact hadj
    · change w≠f (b (i+1))
      rw [←hn]
      exact hnext
    · change w≠f (b (i+11))
      rw [←hp]
      exact hprev
  rintro ⟨u,hu⟩
  rcases faces_cover u with ⟨j,hj⟩ | ⟨j,hj⟩
  · apply hA
    exact ⟨j,by change f (a j)=w; rw [hj,hu]⟩
  · apply hB
    exact ⟨j,by change f (b j)=w; rw [hj,hu]⟩

theorem fresh_at_one {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hdeg : ∀ v, G.degree v=3)
    (hmin : ∀ v (q : G.Walk v v), q.IsCycle → 12≤q.length)
    (f : graph.Copy G) : ∃ w, G.Adj (f 1) w ∧ w∉Set.range f := by
  obtain ⟨w,hadj,hn,hp⟩ := OldOrFresh.third_neighbor hdeg
    (f.toHom.map_rel' (by decide : graph.Adj 1 2))
    (f.toHom.map_rel' (by decide : graph.Adj 1 0))
    (fun h => (by decide : (2 : Fin 20)≠0) (f.injective h))
  exact ⟨w,hadj,neighbor_outside_faces hmin f 1 (by decide) (by decide)
    (by decide) w hadj hn hp⟩

theorem fresh_at_two {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hdeg : ∀ v, G.degree v=3)
    (hmin : ∀ v (q : G.Walk v v), q.IsCycle → 12≤q.length)
    (f : graph.Copy G) : ∃ w, G.Adj (f 2) w ∧ w∉Set.range f := by
  obtain ⟨w,hadj,hn,hp⟩ := OldOrFresh.third_neighbor hdeg
    (f.toHom.map_rel' (by decide : graph.Adj 2 3))
    (f.toHom.map_rel' (by decide : graph.Adj 2 1))
    (fun h => (by decide : (3 : Fin 20)≠1) (f.injective h))
  exact ⟨w,hadj,neighbor_outside_faces hmin f 2 (by decide) (by decide)
    (by decide) w hadj hn hp⟩

theorem two_distinct_fresh_ports {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hdeg : ∀ v, G.degree v=3)
    (hmin : ∀ v (q : G.Walk v v), q.IsCycle → 12≤q.length)
    (hbip : G.IsBipartite) (f : graph.Copy G) :
    ∃ w₁ w₂, G.Adj (f 1) w₁ ∧ w₁∉Set.range f ∧
      G.Adj (f 2) w₂ ∧ w₂∉Set.range f ∧ w₁≠w₂ := by
  obtain ⟨w₁,h₁,o₁⟩ := fresh_at_one hdeg hmin f
  obtain ⟨w₂,h₂,o₂⟩ := fresh_at_two hdeg hmin f
  refine ⟨w₁,w₂,h₁,o₁,h₂,o₂,?_⟩
  intro heq
  subst w₂
  obtain ⟨col⟩ := hbip
  have h12 := col.valid (f.toHom.map_rel' (by decide : graph.Adj 1 2))
  have h1w := col.valid h₁
  have h2w := col.valid h₂
  have impossible : ∀ a b c : Fin 2, a≠b → a≠c → b≠c → False := by decide
  exact impossible (col (f 1)) (col (f 2)) (col w₁) h12 h1w h2w

theorem girth_twelve_of_forbidden {V : Type*} {G : SimpleGraph V}
    (hbip : G.IsBipartite) (h4 : ¬cycleGraph 4 ⊑ G)
    (h6 : ¬cycleGraph 6 ⊑ G) (h8 : ¬cycleGraph 8 ⊑ G)
    (h10 : ¬cycleGraph 10 ⊑ G) :
    ∀ v (q : G.Walk v v), q.IsCycle → 12≤q.length := by
  intro v q hq
  have h3 := hq.three_le_length
  have heven := two_colorable_iff_forall_loop_even.mp hbip v q
  obtain ⟨n,hn⟩ := heven
  by_contra hlt
  have hcases : q.length=4 ∨ q.length=6 ∨ q.length=8 ∨ q.length=10 := by omega
  rcases hcases with hL | hL | hL | hL
  · exact h4 ((cycleGraph_isContained_iff (by decide : 2<4)).mpr ⟨v,q,hq,hL⟩)
  · exact h6 ((cycleGraph_isContained_iff (by decide : 2<6)).mpr ⟨v,q,hq,hL⟩)
  · exact h8 ((cycleGraph_isContained_iff (by decide : 2<8)).mpr ⟨v,q,hq,hL⟩)
  · exact h10 ((cycleGraph_isContained_iff (by decide : 2<10)).mpr ⟨v,q,hq,hL⟩)

theorem two_distinct_fresh_ports_raw {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hdeg : ∀ v, G.degree v=3)
    (hbip : G.IsBipartite) (h4 : ¬cycleGraph 4 ⊑ G)
    (h6 : ¬cycleGraph 6 ⊑ G) (h8 : ¬cycleGraph 8 ⊑ G)
    (h10 : ¬cycleGraph 10 ⊑ G) (f : graph.Copy G) :
    ∃ w₁ w₂, G.Adj (f 1) w₁ ∧ w₁∉Set.range f ∧
      G.Adj (f 2) w₂ ∧ w₂∉Set.range f ∧ w₁≠w₂ :=
  two_distinct_fresh_ports hdeg (girth_twelve_of_forbidden hbip h4 h6 h8 h10) hbip f

def twoDanglingPortsGraph : SimpleGraph (Fin 22) :=
  OddContact.natEdgeGraph 22 (edges++[(1,20),(2,21)])

theorem two_dangling_ports_copy {V : Type*} {G : SimpleGraph V}
    (f : graph.Copy G) (w₁ w₂ : V)
    (h₁ : G.Adj (f 1) w₁) (o₁ : w₁∉Set.range f)
    (h₂ : G.Adj (f 2) w₂) (o₂ : w₂∉Set.range f) (hne : w₁≠w₂) :
    Nonempty (twoDanglingPortsGraph.Copy G) := by
  have bound20 : ∀ e∈edges, e.1<20 ∧ e.2<20 := by decide
  let F := OldOrFresh.freshStarCopy edges bound20 f 1 w₁ h₁ o₁
  have outside : w₂∉Set.range F := by
    rintro ⟨u,hu⟩
    change OldOrFresh.freshLabels f w₁ u=w₂ at hu
    by_cases hold : u.val<20
    · have hh : f ⟨u.val,hold⟩=w₂ := by
        simpa only [OldOrFresh.freshLabels,dif_pos hold] using hu
      exact o₂ ⟨_,hh⟩
    · have hh : w₁=w₂ := by simpa only [OldOrFresh.freshLabels,dif_neg hold] using hu
      exact hne hh
  have hadj : G.Adj (F 2) w₂ := by
    change G.Adj (f 2) w₂
    exact h₂
  have bound21 : ∀ e∈edges++[(1,20)], e.1<21 ∧ e.2<21 := by decide
  exact ⟨OldOrFresh.freshStarCopy (edges++[(1,20)]) bound21 F 2 w₂ hadj outside⟩

theorem dangling_ports_of_clean_theta_three {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hdeg : ∀ v, G.degree v=3)
    (hbip : G.IsBipartite) (h4 : ¬cycleGraph 4 ⊑ G)
    (h6 : ¬cycleGraph 6 ⊑ G) (h8 : ¬cycleGraph 8 ⊑ G)
    (h10 : ¬cycleGraph 10 ⊑ G)
    (h : ∃ A B : (cycleGraph 12).Copy G,
      (∀ i : Fin 12, A i∈Set.range B ↔ i.val≤3) ∧
      (∀ i : Fin 12, i.val≤3 → A i=B i)) :
    Nonempty (twoDanglingPortsGraph.Copy G) := by
  obtain ⟨f⟩ := copy_of_clean_theta_three h
  obtain ⟨w₁,w₂,h₁,o₁,h₂,o₂,hne⟩ := two_distinct_fresh_ports_raw hdeg hbip h4 h6 h8 h10 f
  exact two_dangling_ports_copy f w₁ w₂ h₁ o₁ h₂ o₂ hne

#print axioms fresh_at_one
#print axioms two_distinct_fresh_ports_raw
#print axioms dangling_ports_of_clean_theta_three
end ThetaThreeSeed20
