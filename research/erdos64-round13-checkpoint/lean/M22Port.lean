import G22Action
/- Adapted from the matching action lemmas in G18Close. -/


open SimpleGraph Function
open Fin.NatCast
namespace TwentyTwo.Ports
variable {V : Type} {G : SimpleGraph V} {M : V → V}
def Coupled (G : SimpleGraph V) (M : V → V) :=
  ∀ x u v, G.Adj x u → u ≠ M x → G.Adj (M x) v → v ≠ x →
    ∀ g : G ≃g G, g x=x → g u=u → g v=v

def Independent (G : SimpleGraph V) (M : V → V) :=
  ∀ x u v y z w, G.Adj x u → u ≠ M x → G.Adj (M x) v → v ≠ x →
    G.Adj y z → z ≠ M y → G.Adj (M y) w → w ≠ y →
      ∃ g : G ≃g G, g x=y ∧ g u=z ∧ g v=w

variable [Fintype V] [DecidableRel G.Adj] {a b : Ring V} {x y z : V}

lemma Action.independent (S : Action G M) (hn : ¬ Coupled G M) : Independent G M := by
  unfold Coupled at hn
  push Not at hn
  obtain ⟨x,u,v,hx,hu,hv,hne,g,gx,gu,gv⟩ := hn
  have reach (y z w) (hy : G.Adj y z) (hz : z ≠ M y)
      (hw : G.Adj (M y) w) (hne' : w ≠ y) :
      ∃ f : G ≃g G, f x=y ∧ f u=z ∧ f v=w := by
    obtain ⟨f,rfl,rfl⟩ := S.nt x u y z hx hu hy hz
    have fg : G.Adj (M (f x)) (f (g v)) := by
      rw [S.equiv,f.map_rel_iff,← gx, S.equiv,g.map_rel_iff]
      exact hv
    have fv : G.Adj (M (f x)) (f v) := by rw [S.equiv,f.map_rel_iff]; exact hv
    rcases three S.hd (S.ma _).symm fv fg hw (f.injective.ne hne.symm)
        (f.injective.ne (show x ≠ g v by exact fun he => hne (g.injective (he.symm.trans gx.symm))))
        (f.injective.ne gv.symm) with e|e|e
    · exact (hne' e).elim
    · exact ⟨f,rfl,rfl,e.symm⟩
    · exact ⟨g.trans f,congrArg f gx,congrArg f gu,e.symm⟩
  intro a b c d e k ab bn ac cn de en dk kn
  obtain ⟨f,rfl,rfl,rfl⟩ := reach a b c ab bn ac cn
  obtain ⟨j,jx,ju,jv⟩ := reach d e k de en dk kn
  exact ⟨f.symm.trans j,by simp [jx],by simp [ju],by simp [jv]⟩

lemma Action.flip_non (S : Action G M) (h : y ≠ M x) : x ≠ M y := by
  intro e
  exact h (by rw [e,S.inv])

lemma Action.flip_match (S : Action G M) (h : y=M x) : x=M y := by rw [h,S.inv]

lemma Action.other (S : Action G M) (h : G.Adj x y) (hn : y ≠ M x)
    (k : G.Adj x z) (kn : z ≠ M x) {u : V} (f : G.Adj x u) (fn : u ≠ M x)
    (ne : y ≠ z) (un : y ≠ u) : u = z :=
  ((three S.hd (S.ma _) h k f hn.symm kn.symm ne).resolve_left fn).resolve_left un.symm

end TwentyTwo.Ports
