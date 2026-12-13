import TwentyTwoMatching
/-!
# Two disjoint replacement arcs produce a 32-cycle

Suppose two 22-cycles depart from a central 22-cycle at the endpoints
of two disjoint intervals of total length seventeen. Replace each
interval by the complementary arc of its departing cycle. The resulting
32-step circuit has no backtracking, so girth makes the circuit simple.
There is no need to assume disjointness of the outer cycles.
-/
open SimpleGraph Function
open Fin.NatCast
namespace TwentyTwo
variable {V : Type} {G : SimpleGraph V} {c : Ring V}

/-- The reverse arc of b leaves c at index i and rejoins it at index i+x.
Only endpoint equalities and the two turns are needed. -/
def Detour (G : SimpleGraph V) (c : Ring V) (i : Fin 22) (x : ℕ) : Prop :=
  ∃ b : Ring V, Good G b ∧ b 0=c i ∧ b (↑x)=c (i+↑x) ∧
    b 21 ≠ c (i-1) ∧ b (↑x+1) ≠ c (i+↑x+1)

def Span (G : SimpleGraph V) (x u v y : V) (n : ℕ) :=
  0 < n ∧ ∃ p, Path G p n ∧ p 0=x ∧ p 1=u ∧ p (n-1)=v ∧ p n=y

variable {x u v y a b z : V} {n m : ℕ}

lemma Span.append (p : Span G x u v y n) (q : Span G y a b z m) (hn : v≠a) :
    Span G x u b z (n+m) := by
  obtain ⟨hl,p,hp,h0,h1,he,hy⟩ := p
  obtain ⟨hr,q,hq,g0,g1,ge,gz⟩ := q
  let f := fun i => if i<n then p i else q (i-n)
  have left (i) (hi : i ≤ n) : f i=p i := by
    rcases hi.eq_or_lt with rfl|h
    · simp [f,hy,g0]
    · exact if_pos h
  have right (i) (hi : n ≤ i) : f i=q (i-n) := if_neg (not_lt.mpr hi)
  refine ⟨by omega,f,⟨?_,?_⟩,(left _ (by omega)).trans h0,(left _ hl).trans h1,?_,?_⟩
  · intro i hi
    by_cases h : i<n
    · rw [left _ h.le,left _ h]
      exact hp.step _ h
    rw [right _ (by omega),right _ (by omega),show i+1-n=i-n+1 by omega]
    exact hq.step _ (by omega)
  · intro i hi
    by_cases h : i+2 ≤ n
    · rw [left _ (by omega),left _ h]
      exact hp.nb _ (by omega)
    by_cases h' : n ≤ i
    · rw [right _ h',right _ (by omega),show i+2-n=i-n+2 by omega]
      exact hq.nb _ (by omega)
    rw [left _ (by omega),right _ (by omega),show i+2-n=1 by omega,show i=n-1 by omega,he,g1]
    exact hn
  · rw [right _ (by omega),show n+m-1-n=m-1 by omega,ge]
  · rw [right _ (by omega),Nat.add_sub_cancel_left,gz]

lemma Span.to32 (p : Span G x u v x n) (hg : Girth G) (hn : v≠u) (e : n=32) :
    cycleGraph 32 ⊑ G := by
  subst n
  obtain ⟨_,p,hp,h0,h1,he,hf⟩ := p
  let f := fun i : Fin 32 => p i.val
  have red (k : ℕ) (hk : k ≤ 32) : p (k%32)=p k := by
    rcases hk.eq_or_lt with rfl|h
    · rw [Nat.mod_self,h0,hf]
    · rw [Nat.mod_eq_of_lt h]
  have hs (i : Fin 32) : G.Adj (f i) (f (i+1)) := by
    unfold f
    rw [Fin.val_add,show (1:Fin 32).val=1 by rfl,red _ (by omega)]
    exact hp.step _ i.isLt
  have ht (i : Fin 32) : f i≠f (i+2) := by
    unfold f
    rw [Fin.val_add,show (2:Fin 32).val=2 by rfl]
    by_cases h : i.val+2 ≤ 32
    · rw [red _ h]
      exact hp.nb _ (by omega)
    rw [show i.val=32-1 by omega,show (32-1+2)%32=1 by decide,he,h1]
    exact hn
  exact makeCycle f (shortRing hg f hs ht (by decide)) hs

private lemma cast_sub {s t : ℕ} (h : t ≤ s) :
    (↑(s-t : ℕ) : Fin 22) = ↑s-↑t := by
  apply eq_sub_iff_add_eq.mpr
  rw [← Nat.cast_add,Nat.sub_add_cancel h]

lemma Good.span (gc : Good G c) (i : Fin 22) {n : ℕ} (hn : 0<n) :
    Span G (c i) (c (i+1)) (c (i+↑n-1)) (c (i+↑n)) n := by
  refine ⟨hn,_,(gc.atIndex i).path n,?_,?_,?_,?_⟩
  · simp [TwentyTwo.atIndex]
  · simp [TwentyTwo.atIndex,add_comm]
  · simp only [TwentyTwo.atIndex,cast_sub hn,Nat.cast_one]
    apply congrArg c
    abel
  · simp [TwentyTwo.atIndex,add_comm]

lemma Detour.across {i : Fin 22} {r : ℕ} (h : Detour G c i r) (hr : r<22) :
    ∃ u v, u≠c (i-1) ∧ v≠c (i+↑r+1) ∧ Span G (c i) u v (c (i+↑r)) (22-r) := by
  obtain ⟨d,gd,h0,he,hn,hf⟩ := h
  refine ⟨_,_,hn,hf,by omega,_,gd.flip.path (22-r),?_,?_,?_,?_⟩
  · simpa [flip] using h0
  · rfl
  · have hh : -((↑(22-r-1:ℕ)):Fin 22)=↑r+1 := by
      rw [cast_sub (by omega : 1 ≤ 22-r),cast_sub hr.le,
        show ((22:ℕ) : Fin 22)=0 by decide,Nat.cast_one]
      abel
    exact congrArg d hh
  · have hh : -((↑(22-r:ℕ)):Fin 22)=↑r := by
      rw [cast_sub hr.le,show ((22:ℕ) : Fin 22)=0 by decide,zero_sub,neg_neg]
    exact (congrArg d hh).trans he

lemma Detour.forward {i j : Fin 22} {r : ℕ} (h : Detour G c i r) (gc : Good G c)
    (hr : r < (j-i).val) :
    ∃ u, u≠c (i-1) ∧ Span G (c i) u (c (j-1)) (c j) (22-r+((j-i).val-r)) := by
  obtain ⟨u,v,hu,hv,p⟩ := h.across (by omega)
  have q := gc.span (i+↑r) (show 0 < (j-i).val-r by omega)
  have he : i+↑r+↑((j-i).val-r:ℕ)=j := by
    rw [cast_sub hr.le,Fin.cast_val_eq_self]
    abel
  rw [he] at q
  exact ⟨u,hu,p.append q hv⟩

theorem pair32 (hg : Girth G) (gc : Good G c) {i j : Fin 22} {x y : ℕ}
    (a : Detour G c i x) (b : Detour G c j y) (h : x+y=17)
    (h1 : x < (j-i).val) (h2 : y < (i-j).val) : cycleGraph 32 ⊑ G := by
  obtain ⟨u,hu,p⟩ := a.forward gc h1
  obtain ⟨v,hv,q⟩ := b.forward gc h2
  have hl := (by decide : ∀ i j : Fin 22, 0<(j-i).val → (j-i).val+(i-j).val=22) i j (by omega)
  exact (p.append q hv.symm).to32 hg hu.symm (by omega)

end TwentyTwo
#print axioms TwentyTwo.pair32
