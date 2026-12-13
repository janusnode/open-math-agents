import CubicMachine
/-!
# Ordered neighborhoods of a vertex

With a fixed directed edge there are two possible orders. A transitive
action on directed edges therefore gives one orbit of ordered fans or
two complementary orbits.
-/
open SimpleGraph Function
namespace Twenty.Compass
variable {V : Type} {G : SimpleGraph V}

structure Arrow (G : SimpleGraph V) where
  x : V
  y : V
  e : G.Adj x y

structure Fan (G : SimpleGraph V) extends Arrow G where
  p : V
  u : V
  l : G.Adj x p
  r : G.Adj x u
  yp : y≠p
  yu : y≠u
  pu : p≠u

namespace Arrow

theorem equal {a b : Arrow G} (e : a.x=b.x) (f : a.y=b.y) : a=b := by
  cases a
  cases b
  congr

def rev (a : Arrow G) : Arrow G := ⟨a.y,a.x,a.e.symm⟩
def map (a : Arrow G) (g : G ≃g G) : Arrow G :=
  ⟨g a.x,g a.y,g.map_rel_iff.mpr a.e⟩

end Arrow
namespace Fan

theorem equal {a b : Fan G} (e : a.x=b.x) (f : a.y=b.y)
    (g : a.p=b.p) (k : a.u=b.u) : a=b := by
  have z : a.toArrow=b.toArrow := Arrow.equal e f
  cases a
  cases b
  congr

def rot (a : Fan G) : Fan G :=
  ⟨⟨a.x,a.p,a.l⟩,a.u,a.y,a.r,a.e,a.pu,a.yp.symm,a.yu.symm⟩
def sw (a : Fan G) : Fan G :=
  ⟨a.toArrow,a.u,a.p,a.r,a.l,a.yu,a.yp,a.pu.symm⟩
def map (a : Fan G) (g : G ≃g G) : Fan G :=
  ⟨a.toArrow.map g,g a.p,g a.u,g.map_rel_iff.mpr a.l,g.map_rel_iff.mpr a.r,
    g.injective.ne a.yp,g.injective.ne a.yu,g.injective.ne a.pu⟩

def Related (a b : Fan G) := ∃ g : G ≃g G, a.map g=b

lemma Related.refl (a : Fan G) : Related a a := ⟨RelIso.refl _,rfl⟩
lemma Related.sw {a b : Fan G} (h : Related a b) : Related a.sw b.sw := by
  obtain ⟨g,rfl⟩ := h
  exact ⟨g,rfl⟩

variable [Fintype V] [DecidableRel G.Adj]

lemma pair (hd : ∀ x, G.degree x=3) {a b : Fan G}
    (e : a.x=b.x) (f : a.y=b.y) : a=b ∨ a=b.sw := by
  have l : G.Adj b.x a.p := e ▸ a.l
  have r : G.Adj b.x a.u := e ▸ a.r
  have la := three hd b.e b.l b.r l b.yp b.yu b.pu
  have ra := three hd b.e b.l b.r r b.yp b.yu b.pu
  rcases la.resolve_left (fun k => a.yp (f.trans k.symm)) with h|h <;>
    rcases ra.resolve_left (fun k => a.yu (f.trans k.symm)) with j|j
  · exact (a.pu (h.trans j.symm)).elim
  · exact .inl (equal e f h j)
  · exact .inr (equal e f h j)
  · exact (a.pu (h.trans j.symm)).elim

lemma unique (hd : ∀ x, G.degree x=3) {a b : Fan G}
    (e : a.x=b.x) (f : a.y=b.y) (g : a.p=b.p) : a=b := by
  rcases pair hd e f with z|z
  · exact z
  · rw [z] at g
    exact (b.pu g.symm).elim

lemma extend (hd : ∀ x, G.degree x=3) (d : Arrow G) : ∃ a : Fan G, a.toArrow=d := by
  have aux : ∃ p, G.Adj d.x p ∧ d.y≠p := by
    by_contra! h
    have sub : G.neighborFinset d.x ⊆ {d.y} := by
      intro p hp
      exact Finset.mem_singleton.mpr (h p ((G.mem_neighborFinset d.x p).mp hp)).symm
    have z := Finset.card_le_card sub
    rw [G.card_neighborFinset_eq_degree,hd,Finset.card_singleton] at z
    omega
  obtain ⟨p,hp,h⟩ := aux
  obtain ⟨u,hu,hy,he⟩ := fourth hd d.e hp h
  exact ⟨⟨d,p,u,hp,hu,h,hy,he⟩,rfl⟩

lemma related_or (hd : ∀ x, G.degree x=3) (ha : Arc G) (a b : Fan G) :
    Related a b ∨ Related a b.sw := by
  obtain ⟨g,e,f⟩ := ha _ _ _ _ a.e b.e
  rcases pair hd (a:=a.map g) (b:=b) e f with h|h
  · exact .inl ⟨g,h⟩
  · exact .inr ⟨g,h⟩

end Fan

def Pairs (G : SimpleGraph V) := ∀ a b : Fan G, Fan.Related a b

variable [Fintype V] [DecidableRel G.Adj]
lemma onto (hd : ∀ x, G.degree x=3) : Surjective (Arrow.x (G:=G)) := by
  intro x
  obtain ⟨y,h⟩ := (G.degree_pos_iff_exists_adj x).mp (by rw [hd];decide)
  exact ⟨⟨x,y,h⟩,rfl⟩

lemma fan_onto (hd : ∀ x, G.degree x=3) : Surjective (fun a : Fan G => a.x) := by
  intro x
  obtain ⟨d,rfl⟩ := onto hd x
  obtain ⟨a,h⟩ := Fan.extend hd d
  exact ⟨a,congrArg Arrow.x h⟩

end Twenty.Compass
