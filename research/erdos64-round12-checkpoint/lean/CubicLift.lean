import CubicBar
/-!
# Lifting a rotation by continuing a three-edge path

When every ordered three-edge path lies on exactly one 20-cycle, the
next vertex identifies which of the two orderings to use at the new
tip. Continuing in the reversed cycle inverts this correspondence.
-/
open SimpleGraph Function
namespace Twenty.Compass
variable {V : Type} {G : SimpleGraph V} {a b : Bar G} {c : Ring V}
variable [Fintype V] [DecidableRel G.Adj]

structure On (a : Bar G) (c : Ring V) : Prop where
  good : Good G c
  h0 : c 0=a.b.p
  h1 : c 1=a.f.y
  h2 : c 2=a.f.x
  h3 : c 3=a.f.p

theorem onBar (hd : ∀ x, G.degree x=3) (gc : Good G c) : ∃ a, On (G:=G) a c := by
  have xy : G.Adj (c 2) (c 1) := (gc.step 1).symm
  have xz : G.Adj (c 2) (c 3) := gc.step 2
  have yw : G.Adj (c 1) (c 0) := (gc.step 0).symm
  have yz : c 1≠c 3 := gc.inj.ne (by decide)
  have xw : c 2≠c 0 := gc.inj.ne (by decide)
  obtain ⟨u,e,f,g⟩ := fourth hd xy xz yz
  obtain ⟨v,h,i,j⟩ := fourth hd xy.symm yw xw
  let A : Fan G := ⟨⟨_,_,xy⟩,_,u,xz,e,yz,f,g⟩
  let B : Fan G := ⟨⟨_,_,xy.symm⟩,_,v,yw,h,xw,i,j⟩
  exact ⟨⟨A,B,rfl,rfl⟩,gc,rfl,rfl,rfl,rfl⟩

omit [Fintype V] [DecidableRel G.Adj] in
lemma On.map (h : On a c) (g : G ≃g G) : On (a.map g) (g ∘ c) :=
  ⟨h.good.map g,congrArg g h.h0,congrArg g h.h1,congrArg g h.h2,congrArg g h.h3⟩

lemma Triples.tri (h : Triples G) (hd : ∀ x, G.degree x=3) : Tri G := by
  intro c d gc gd
  obtain ⟨a,u⟩ := onBar hd gc
  obtain ⟨b,v⟩ := onBar hd gd
  obtain ⟨g,rfl⟩ := h a b
  have w := u.map g
  exact ⟨g,w.h0.trans v.h0.symm,w.h1.trans v.h1.symm,w.h2.trans v.h2.symm,w.h3.trans v.h3.symm⟩

lemma Triples.spans (h : Triples G) (hd : ∀ x, G.degree x=3)
    (ex : ∃ c, Good G c) (a : Bar G) : ∃ c, On a c := by
  obtain ⟨c,gc⟩ := ex
  obtain ⟨b,k⟩ := onBar hd gc
  obtain ⟨g,rfl⟩ := h b a
  exact ⟨_,k.map g⟩

structure Next (a b : Bar G) : Prop where
  rot : b.f=a.f.rot
  chain : ∃ c, On a c ∧ c 4=b.b.p

lemma next_exists (hd : ∀ x, G.degree x=3) (S : Triples G)
    (ex : ∃ c, Good G c) (a : Bar G) : ∃ b, Next a b := by
  obtain ⟨c,k⟩ := S.spans hd ex a
  have ep : G.Adj a.f.p (c 4) := by rw [← k.h3];exact k.good.step 3
  have ex' : a.f.x ≠ c 4 := by rw [← k.h2];exact k.good.inj.ne (by decide)
  obtain ⟨z,r,xp,pu⟩ := fourth hd a.f.l.symm ep ex'
  let b : Fan G := ⟨⟨_,_,a.f.l.symm⟩,c 4,z,ep,r,ex',xp,pu⟩
  exact ⟨⟨a.f.rot,b,rfl,rfl⟩,rfl,c,k,rfl⟩

lemma Next.unique (hd : ∀ x, G.degree x=3) (un : Unique3 G)
    {d : Bar G} (m : Next a b) (n : Next a d) : b=d := by
  obtain ⟨c,k,r⟩ := m.chain
  obtain ⟨p,l,t⟩ := n.chain
  have v := un c p k.good l.good (k.h0.trans l.h0.symm) (k.h1.trans l.h1.symm)
    (k.h2.trans l.h2.symm) (k.h3.trans l.h3.symm)
  apply Bar.unique hd (m.rot.trans n.rot.symm)
  rw [← r,← t,v]

omit [Fintype V] [DecidableRel G.Adj] in
lemma Next.flip (m : Next a b) : Next b.L a.L := by
  obtain ⟨c,k,r⟩ := m.chain
  have e := m.rot
  constructor
  · change a.f.sw=b.f.sw.rot
    rw [e]
    rfl
  refine ⟨back c,⟨k.good.back,r,?_,?_,?_⟩,k.h0⟩
  · change c 3=b.f.y
    rw [e]
    exact k.h3
  · change c 2=b.f.x
    rw [e]
    exact k.h2
  · change c 1=b.f.u
    rw [e]
    exact k.h1

omit [Fintype V] [DecidableRel G.Adj] in
lemma Next.map (m : Next a b) (g : G ≃g G) : Next (a.map g) (b.map g) := by
  obtain ⟨c,k,r⟩ := m.chain
  exact ⟨congrArg (fun u => Fan.map u g) m.rot,_,k.map g,congrArg g r⟩

end Twenty.Compass
#print axioms Twenty.Compass.Next.flip
