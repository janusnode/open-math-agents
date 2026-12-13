import CubicOrbit
/-!
# An edge with an ordering at each end

These flags are the same data as the three-edge paths without immediate
reversal. Reversing interchanges the two independent choices of ordering.
-/
open SimpleGraph Function
namespace Twenty.Compass
variable {V : Type} {G : SimpleGraph V}

structure Bar (G : SimpleGraph V) where
  f : Fan G
  b : Fan G
  x : f.x=b.y
  y : f.y=b.x

namespace Bar
def rev (a : Bar G) : Bar G := ⟨a.b,a.f,a.y.symm,a.x.symm⟩
def L (a : Bar G) : Bar G := ⟨a.f.sw,a.b,a.x,a.y⟩
def B (a : Bar G) : Bar G := ⟨a.f,a.b.sw,a.x,a.y⟩
def map (a : Bar G) (g : G ≃g G) : Bar G :=
  ⟨a.f.map g,a.b.map g,congrArg g a.x,congrArg g a.y⟩

theorem equal {a b : Bar G} (e : a.f=b.f) (h : a.b=b.b) : a=b := by
  cases a
  cases b
  congr

def Related (a b : Bar G) := ∃ g : G ≃g G, a.map g=b

theorem equivalence : Equivalence (Related (G:=G)) := by
  refine ⟨fun a => ⟨RelIso.refl _,rfl⟩,?_,?_⟩
  · rintro a _ ⟨g,rfl⟩
    have inv (q : Fan G) : (q.map g).map g.symm=q := Fan.equal (g.symm_apply_apply _)
      (g.symm_apply_apply _) (g.symm_apply_apply _) (g.symm_apply_apply _)
    exact ⟨g.symm,equal (inv a.f) (inv a.b)⟩
  · rintro a _ _ ⟨g,rfl⟩ ⟨h,rfl⟩
    exact ⟨g.trans h,rfl⟩

lemma Related.B {a b : Bar G} (h : Related a b) : Related a.B b.B := by
  obtain ⟨g,rfl⟩ := h
  exact ⟨g,rfl⟩

lemma Related.rev {a b : Bar G} (h : Related a b) : Related a.rev b.rev := by
  obtain ⟨g,rfl⟩ := h
  exact ⟨g,rfl⟩

variable [Fintype V] [DecidableRel G.Adj]

lemma extend (hd : ∀ x, G.degree x=3) : Surjective (f (G:=G)) := by
  intro a
  obtain ⟨b,h⟩ := Fan.extend hd a.toArrow.rev
  exact ⟨⟨a,b,(congrArg Arrow.y h).symm,(congrArg Arrow.x h).symm⟩,rfl⟩

lemma pair (hd : ∀ x, G.degree x=3) (a b : Bar G) (e : a.f=b.f) : a=b ∨ a=b.B := by
  have x : a.b.x=b.b.x := by rw [← a.y,← b.y,e]
  have y : a.b.y=b.b.y := by rw [← a.x,← b.x,e]
  rcases Fan.pair hd x y with h|h
  · exact .inl (equal e h)
  · exact .inr (equal e h)

lemma unique (hd : ∀ x, G.degree x=3) {a b : Bar G}
    (e : a.f=b.f) (h : a.b.p=b.b.p) : a=b := by
  rcases pair hd a b e with h'|h'
  · exact h'
  · rw [h'] at h
    exact (b.b.pu h.symm).elim

lemma related_or (hd : ∀ x, G.degree x=3) (hp : Pairs G) (a b : Bar G) :
    Related a b ∨ Related a b.B := by
  obtain ⟨g,e⟩ := hp a.f b.f
  rcases pair hd (a.map g) b e with t|t
  · exact .inl ⟨g,t⟩
  · exact .inr ⟨g,t⟩
end Bar

def Triples (G : SimpleGraph V) := ∀ a b : Bar G, Bar.Related a b

end Twenty.Compass
