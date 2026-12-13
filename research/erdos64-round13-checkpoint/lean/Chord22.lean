import Corona22
/-!
# Chord lengths on a rotatable shortest cycle

An external nonbacktracking path can have repeated vertices. A path
of length n below 16, followed by 16−n steps around the central
cycle, the reversed translate of the path, and 16−n steps back
would be a nonbacktracking 32-circuit. Such a circuit is simple.
-/
open SimpleGraph Function
open Fin.NatCast
namespace TwentyTwo
variable {V : Type} {G : SimpleGraph V}
variable {a : Ring V} {x u v y : V} {i j : Fin 22} {n k : ℕ}

lemma Span.reverse (p : Span G x u v y n) : Span G y v u x n := by
  obtain ⟨l,p,h,h0,h1,hn,hy⟩ := p
  refine ⟨l,fun t => p (n-t),⟨?_,?_⟩,hy,hn,?_,?_⟩
  · intro t ht
    rw [show n-t=n-(t+1)+1 by omega]
    exact (h.step _ (by omega)).symm
  · intro t ht
    rw [show n-t=n-(t+2)+2 by omega]
    exact (h.nb _ (by omega)).symm
  · dsimp
    rw [show n-(n-1)=1 by omega,h1]
  · simpa using h0

lemma Span.map (p : Span G x u v y n) (g : G ≃g G) :
    Span G (g x) (g u) (g v) (g y) n := by
  obtain ⟨l,p,h,h0,h1,hn,hy⟩ := p
  exact ⟨l,g ∘ p,⟨fun i hi => g.map_rel_iff.mpr (h.step i hi),
    fun i hi => g.injective.ne (h.nb i hi)⟩,congrArg g h0,congrArg g h1,
    congrArg g hn,congrArg g hy⟩

lemma Span.even (p : Span G x u v x n) (hb : G.IsBipartite) : n%2=0 := by
  obtain ⟨c⟩ := hb
  obtain ⟨l,p,h,h0,_,_,hn⟩ := p
  have e (m : ℕ) (hm : 2*m≤n) : c (p (2*m))=c (p 0) := by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [Nat.mul_succ]
      have hx := c.valid (h.step (2*m) (by omega))
      have hy := c.valid (h.step (2*m+1) (by omega))
      have hh : ∀ x y z : Fin 2, x≠y → y≠z → z=x := by decide
      exact (hh _ _ _ hx hy).trans (ih (by omega))
  by_contra he
  have k : 2*(n/2)+1=n := by omega
  have ne := c.valid (h.step (2*(n/2)) (by omega))
  rw [k,hn,e _ (by omega),h0] at ne
  exact ne rfl

def Outside (a : Ring V) (i : Fin 22) (u : V) : Prop := u≠a (i+1) ∧ u≠a (i-1)

structure Chord (G : SimpleGraph V) (a : Ring V) (i j : Fin 22) (n : ℕ) : Prop where
  path : ∃ u v, Outside a i u ∧ Outside a j v ∧ Span G (a i) u v (a j) n

lemma Ear.outL {b : Ring V} (h : Ear G a i b) : Outside a i (b 19) := ⟨h.bot',h.bot⟩
lemma Ear.outR {b : Ring V} (h : Ear G a i b) : Outside a (i+2) (b 1) := by
  refine ⟨?_,?_⟩
  · rw [add_assoc,show (2:Fin 22)+1=3 by decide]
    exact h.top
  · rw [show (2:Fin 22)=1+1 by decide,← add_assoc,add_sub_cancel_right]
    exact h.top'

lemma Chord.reverse (h : Chord G a i j n) : Chord G a j i n := by
  obtain ⟨u,v,l,r,p⟩ := h.path
  exact ⟨v,u,r,l,p.reverse⟩

variable [Fintype V] [DecidableRel G.Adj]

lemma Chord.min (h : Chord G a i j n) (H : Calm G) (ga : Good G a) (hn : n%2=0) : 16 ≤ n := by
  by_contra! low
  obtain ⟨u,v,l,r,p⟩ := h.path
  let k := 16-n
  have hk : 0<k := by dsimp [k];omega
  have ke : (↑k:Fin 22).val%2=0 := by
    dsimp [k]
    rw [Nat.mod_eq_of_lt (by omega : 16-n<22)]
    omega
  obtain ⟨g,e⟩ := H.spins _ ga ↑k ke
  change ∀ j, g (a j)=a (j+↑k) at e
  have h1 : g u≠a (i+↑k-1) := by
    rw [show i+↑k-1=i-1+↑k by abel,← e]
    exact g.injective.ne l.2
  have h2 : g v≠a (j+↑k-1) := by
    rw [show j+↑k-1=j-1+↑k by abel,← e]
    exact g.injective.ne r.2
  have p' := (p.map g).reverse
  rw [e,e] at p'
  have p1 := p.append (ga.span j hk) r.1
  have p2 := p1.append p' h2.symm
  have p3 := p2.append (ga.span i hk).reverse h1
  exact H.h32 (p3.to32 H.hg l.1.symm (by dsimp [k];omega))

lemma Chord.close (h : Chord G a i j n) (H : Calm G) (ga : Good G a)
    (hb : G.IsBipartite) (hk : 0<k) (eq : j=i+↑k) :
    22 ≤ n+k ∧ n+k≠32 ∧ (n+k)%2=0 := by
  obtain ⟨u,v,l,r,p⟩ := h.path
  subst j
  have q := p.append (ga.span i hk).reverse r.2
  refine ⟨?_,fun t => H.h32 (q.to32 H.hg l.1.symm t),q.even hb⟩
  by_contra! low
  obtain ⟨z,w,f,h0,_,_,h1⟩ := q
  exact f.ne H.hg z low (h0.trans h1.symm)

def Possible (n k : ℕ) : Prop :=
  16 ≤ n ∧ 22 ≤ n+k ∧ n+k≠32 ∧ (n+k)%2=0 ∧ 22 ≤ n+(22-k) ∧ n+(22-k)≠32

lemma Chord.possible (h : Chord G a i j n) (H : Calm G) (ga : Good G a)
    (hb : G.IsBipartite) (hk : 0<k) (hu : k<22) (eq : j=i+↑k) (even : k%2=0) : Possible n k := by
  obtain ⟨p,q,r⟩ := h.close H ga hb hk eq
  have e : i=j+↑(22-k:ℕ) := by
    rw [eq,add_assoc,← Nat.cast_add,Nat.add_sub_of_le hu.le,show (↑(22:ℕ):Fin 22)=0 by decide,add_zero]
  obtain ⟨s,t,_⟩ := h.reverse.close H ga hb (by omega : 0<22-k) e
  exact ⟨h.min H ga (by omega),p,q,r,s,t⟩

end TwentyTwo
#print axioms TwentyTwo.Chord.possible
