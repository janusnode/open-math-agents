import ArcFrame20
/-!
# Reading the orbit split in the graph language

The two outer orderings of a frame are determined by a three-edge
path. The first ordering alone is determined by a two-edge path.
-/
open SimpleGraph Function
namespace Twenty.Compass
variable {V : Type} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]

def PathPairs (G : SimpleGraph V) :=
  ∀ x y p z v s, G.Adj x y → G.Adj x p → y≠p →
    G.Adj z v → G.Adj z s → v≠s →
    ∃ g : G ≃g G, g x=z ∧ g y=v ∧ g p=s

def PathTriples (G : SimpleGraph V) :=
  ∀ x y p q z v s t, G.Adj x y → G.Adj x p → y≠p → G.Adj y q → x≠q →
    G.Adj z v → G.Adj z s → v≠s → G.Adj v t → z≠t →
    ∃ g : G ≃g G, g x=z ∧ g y=v ∧ g p=s ∧ g q=t

lemma pairs_iff (hd : ∀ x, G.degree x=3) : Pairs G ↔ PathPairs G := by
  constructor
  · intro h x y p z v s e f k e' f' k'
    obtain ⟨u,l,m,n⟩ := fourth hd e f k
    obtain ⟨w,l',m',n'⟩ := fourth hd e' f' k'
    let a : Fan G := ⟨⟨x,y,e⟩,p,u,f,l,k,m,n⟩
    let b : Fan G := ⟨⟨z,v,e'⟩,s,w,f',l',k',m',n'⟩
    obtain ⟨g,t⟩ := h a b
    exact ⟨g,congrArg (fun i : Fan G => i.x) t,
      congrArg (fun i : Fan G => i.y) t,congrArg Fan.p t⟩
  · intro h a b
    obtain ⟨g,e,f,k⟩ := h _ _ _ _ _ _ a.e a.l a.yp b.e b.l b.yp
    exact ⟨g,Fan.unique hd e f k⟩

lemma triples_iff (hd : ∀ x, G.degree x=3) : Triples G ↔ PathTriples G := by
  constructor
  · intro h x y p q z v s t e f k a b e' f' k' a' b'
    obtain ⟨u,l,m,n⟩ := fourth hd e f k
    obtain ⟨w,l',m',n'⟩ := fourth hd e' f' k'
    obtain ⟨U,L,M,N⟩ := fourth hd e.symm a b
    obtain ⟨W,L',M',N'⟩ := fourth hd e'.symm a' b'
    let A : Bar G := ⟨⟨⟨x,y,e⟩,p,u,f,l,k,m,n⟩,⟨⟨y,x,e.symm⟩,q,U,a,L,b,M,N⟩,rfl,rfl⟩
    let B : Bar G := ⟨⟨⟨z,v,e'⟩,s,w,f',l',k',m',n'⟩,⟨⟨v,z,e'.symm⟩,t,W,a',L',b',M',N'⟩,rfl,rfl⟩
    obtain ⟨g,r⟩ := h A B
    exact ⟨g,congrArg (fun i : Bar G => i.f.x) r,congrArg (fun i : Bar G => i.f.y) r,
      congrArg (fun i : Bar G => i.f.p) r,congrArg (fun i : Bar G => i.b.p) r⟩
  · intro h a b
    have l (d : Bar G) : G.Adj d.f.y d.b.p := by rw [d.y];exact d.b.l
    have z (d : Bar G) : d.f.x≠d.b.p := by rw [d.x];exact d.b.yp
    obtain ⟨g,e,f,k,t⟩ := h _ _ _ _ _ _ _ _ a.f.e a.f.l a.f.yp (l a) (z a)
      b.f.e b.f.l b.f.yp (l b) (z b)
    exact ⟨g,Bar.unique hd (Fan.unique hd e f k) t⟩

end Twenty.Compass
#print axioms Twenty.Compass.triples_iff
