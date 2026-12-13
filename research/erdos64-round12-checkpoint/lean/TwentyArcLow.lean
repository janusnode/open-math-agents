import TwentyTri
/-!
# The two possibilities when an ordered three-edge path determines a face

In an arc-transitive cubic graph all turns have the same multiplicity.
Under three-edge uniqueness the third step can be chosen in at most two
ways. If the multiplicity is two, every three-edge path occurs.
-/
open SimpleGraph Function Finset
open Fin.NatCast
open scoped Classical
namespace Twenty
open Missing
variable {V : Type} {G : SimpleGraph V} {a : Ring V}

def Arc (G : SimpleGraph V) : Prop :=
  ∀ x u y v, G.Adj x u → G.Adj y v → ∃ g : G ≃g G, g x=y ∧ g u=v

def All3 (G : SimpleGraph V) : Prop :=
  ∀ x y z w, G.Adj x y → G.Adj y z → G.Adj z w → x ≠ z → y ≠ w →
    ∃ c, Good G c ∧ c 0=x ∧ c 1=y ∧ c 2=z ∧ c 3=w

variable [Fintype V] [DecidableRel G.Adj]

lemma Arc.vt (T : Arc G) (hd : ∀ x, G.degree x=3) (x y : V) :
    ∃ g : G ≃g G, g x=y := by
  obtain ⟨u,hu⟩ := (G.degree_pos_iff_exists_adj x).mp (by rw [hd];decide)
  obtain ⟨v,hv⟩ := (G.degree_pos_iff_exists_adj y).mp (by rw [hd];decide)
  obtain ⟨g,h,_⟩ := T x u y v hu hv
  exact ⟨g,h⟩

lemma Arc.uniform (T : Arc G) (hd : ∀ x, G.degree x=3) (ga : Good G a)
    (x u v : V) (e : G.Adj x u) (f : G.Adj x v) (ne : u≠v) :
    (turn G x u v).card=(turn G (a 0) (a 1) (a 19)).card := by
  have star {x u v : V} (e : G.Adj x u) (f : G.Adj x v) (ne : u≠v) :
      ∃ y, Star G x y u v := by
    obtain ⟨y,hy,h1,h2⟩ := fourth hd e f ne
    exact ⟨y,hy,e,f,h1.symm,h2.symm,ne⟩
  obtain ⟨w,A⟩ := star e f ne
  obtain ⟨z,B⟩ := star (show G.Adj (a 0) (a 1) from ga.step 0)
    (show G.Adj (a 0) (a 19) from (ga.step 19).symm) (ga.inj.ne (by decide))
  obtain ⟨g,e0,e1⟩ := T _ _ _ _ A.e B.e
  have h := side_map g x w
  rw [e0,e1] at h
  have t := Missing.uniform (G:=G) (T.vt hd) x (a 0)
  rw [A.total hd,B.total hd,h] at t
  omega

lemma Unique3.nexts (U : Unique3 G) (x u v : V) :
    ((turn G x u v).image (fun c => c 2)).card=(turn G x u v).card ∧
    (turn G x u v).image (fun c => c 2) ⊆ (G.neighborFinset u).erase x := by
  constructor
  · apply card_image_of_injOn
    intro a ha b hb he
    obtain ⟨ga,a0,a1,a19⟩ := mt.mp ha
    obtain ⟨gb,b0,b1,b19⟩ := mt.mp hb
    have eq := U _ _ (ga.atIndex 19) (gb.atIndex 19) (a19.trans b19.symm)
      (a0.trans b0.symm) (a1.trans b1.symm) he
    exact funext fun i => by simpa [atIndex] using congrFun eq (i-19)
  · intro w hw
    obtain ⟨c,hc,rfl⟩ := mem_image.mp hw
    obtain ⟨gc,c0,c1,_⟩ := mt.mp hc
    rw [mem_erase,G.mem_neighborFinset]
    exact ⟨by rw [← c0];exact gc.inj.ne (by decide),by rw [← c1];exact gc.step 1⟩

lemma Unique3.two (U : Unique3 G) (hd : ∀ x, G.degree x=3)
    (x u v : V) (e : G.Adj x u) : (turn G x u v).card ≤ 2 := by
  obtain ⟨h,hs⟩ := U.nexts x u v
  have ht := card_le_card hs
  rw [h,card_erase_of_mem ((G.mem_neighborFinset _ _).mpr e.symm),
    G.card_neighborFinset_eq_degree,hd] at ht
  exact ht

omit [DecidableRel G.Adj] in
def PairTurns (G : SimpleGraph V) : Prop :=
  ∀ x u v, G.Adj x u → G.Adj x v → u≠v → (turn G x u v).card=2

lemma PairTurns.all3 (P : PairTurns G) (hd : ∀ x, G.degree x=3) (U : Unique3 G) :
    All3 G := by
  intro x y z w e f g xz yw
  obtain ⟨h,hs⟩ := U.nexts y z x
  have eq := eq_of_subset_of_card_le hs (by
    rw [h,P y z x f e.symm xz.symm,card_erase_of_mem ((G.mem_neighborFinset _ _).mpr f.symm),
      G.card_neighborFinset_eq_degree,hd])
  have hw : w ∈ (G.neighborFinset z).erase y :=
    mem_erase.mpr ⟨yw.symm,(G.mem_neighborFinset _ _).mpr g⟩
  rw [← eq] at hw
  obtain ⟨c,hc,e2⟩ := mem_image.mp hw
  obtain ⟨gc,c0,c1,c19⟩ := mt.mp hc
  exact ⟨_,gc.atIndex 19,c19,c0,c1,e2⟩

theorem Arc.low (T : Arc G) (hd : ∀ x, G.degree x=3) (hg : Girth G)
    (odd : ∀ m : ℕ, 1 ≤ m → ¬cycleGraph (2*m+1) ⊑ G)
    (ga : Good G a) (U : Unique3 G) :
    Twenty.Setup G ∨ (PairTurns G ∧ All3 G) := by
  have pos := card_pos.mpr (show (turn G (a 0) (a 1) (a 19)).Nonempty from
    ⟨a,mt.mpr ⟨ga,rfl,rfl,rfl⟩⟩)
  have le := U.two hd (a 0) (a 1) (a 19) (ga.step 0)
  by_cases h : (turn G (a 0) (a 1) (a 19)).card=2
  · have t : PairTurns G := fun x u v e f ne => (T.uniform hd ga x u v e f ne).trans h
    exact Or.inr ⟨t,t.all3 hd U⟩
  left
  refine ⟨hd,hg,odd,fun x u v e f ne => card_pos.mp ?_,?_⟩
  · rw [T.uniform hd ga x u v e f ne];exact pos
  intro x u v
  by_cases h' : (turn G x u v).Nonempty
  · obtain ⟨c,hc⟩ := h'
    obtain ⟨gc,c0,c1,c19⟩ := mt.mp hc
    rw [← c0,← c1,← c19,T.uniform hd ga (c 0) (c 1) (c 19) (gc.step 0) (gc.step 19).symm
      (gc.inj.ne (by decide))]
    omega
  · rw [not_nonempty_iff_eq_empty.mp h',card_empty];decide

end Twenty
#print axioms Twenty.Arc.low
