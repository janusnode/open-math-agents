import G18Pair


section
open SimpleGraph Function
open Fin.NatCast
namespace Eighteen.Ports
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

end Eighteen.Ports
open SimpleGraph Function Finset
open Fin.NatCast
open scoped Classical
namespace Eighteen.Ports
variable {V : Type} {G : SimpleGraph V} {M : V → V} [Fintype V] [DecidableRel G.Adj]

def Clear (M : V → V) (c : Ring V) := ∀ i, c (i+1) ≠ M (c i)

omit [Fintype V] [DecidableRel G.Adj] in
lemma toCopy {c : Ring V} (h : Good G c) :
    ∃ C : (cycleGraph 18).Copy G, ∀ i, C i = c i := by
  refine ⟨{toHom := {toFun := c,map_rel' := ?_},injective' := h.inj},fun _ => rfl⟩
  intro i j he
  rcases (by decide : ∀ i j : Fin 18, (cycleGraph 18).Adj i j →
      i=j+1 ∨ j=i+1) i j he with rfl|rfl
  · exact (h.step _).symm
  · exact h.step _

lemma Action.stay (S : Action G M) {c : Ring V} (gc : Good G c) (hc : Clear M c)
    {x y : V} (hx : x ∈ Set.range c) (h : G.Adj x y) (hn : y ≠ M x) : y ∈ Set.range c := by
  obtain ⟨i,rfl⟩ := hx
  have ne : c (i-1) ≠ M (c i) := S.flip_non (by simpa using hc (i-1))
  have hprev : G.Adj (c i) (c (i-1)) := by simpa using (gc.step (i-1)).symm
  rcases three S.hd (S.ma _) (gc.step i) hprev h (hc i).symm ne.symm
    (gc.inj.ne ((by decide : ∀ i : Fin 18, i+1 ≠ i-1) _)) with he|he|he
  · exact (hn he).elim
  · exact ⟨_,he.symm⟩
  · exact ⟨_,he.symm⟩

lemma Action.consistent (S : Action G M) {a b : Ring V} (ga : Good G a) (gb : Good G b)
    (ha : Clear M a) (hb : Clear M b) (x : V) (hx : x ∈ Set.range a)
    (hy : x ∈ Set.range b) : Set.range a ⊆ Set.range b := by
  obtain ⟨i,rfl⟩ := hx
  have go (n : ℕ) : a (i+(n : Fin 18)) ∈ Set.range b := by
    induction n with
    | zero => simpa using hy
    | succ n ih =>
      rw [Nat.cast_succ,← add_assoc]
      exact S.stay gb hb ih (ga.step _) (ha _)
  rintro _ ⟨j,rfl⟩
  simpa using go (j-i).val

/-- A single face avoiding the matching yields a spanning family by transport.
The usual minimum-degree argument now supplies the power of two. -/
theorem Action.pure (S : Action G M) {c : Ring V} (gc : Good G c) (hc : Clear M c)
    (odd : ∀ m : ℕ, 1 ≤ m → ¬cycleGraph (2*m+1) ⊑ G) :
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ G := by
  refine Octadecagon.tiled (c 0) (fun x => (S.hd x).ge)
    ⟨{D | Good G D ∧ Clear M D},?_,?_⟩ S.hg odd
  · intro x
    obtain ⟨u,hu⟩ := card_pos.mp (show 0 < ((G.neighborFinset x).erase (M x)).card by
      rw [card_erase_of_mem ((G.mem_neighborFinset _ _).mpr (S.ma _)),
        G.card_neighborFinset_eq_degree,S.hd];decide)
    obtain ⟨hu',hu⟩ := mem_erase.mp hu
    obtain ⟨g,hg,_⟩ := S.nt (c 0) (c 1) x u (gc.step 0) (hc 0)
      ((G.mem_neighborFinset _ _).mp hu) hu'
    obtain ⟨D,hD⟩ := toCopy (gc.map g)
    have eq : (D : Ring V)=g ∘ c := funext hD
    have clear : Clear M (g ∘ c) := by
      intro i
      simp only [comp_apply,S.equiv]
      exact g.injective.ne (hc _)
    exact ⟨D,by change Good G D ∧ Clear M D;rw [eq];exact ⟨gc.map g,clear⟩,(hD 0).trans hg⟩
  · rintro A ⟨ga,ha⟩ B ⟨gb,hb⟩ x hx hy
    exact Set.Subset.antisymm (S.consistent ga gb ha hb x hx hy)
      (S.consistent gb ga hb ha x hy hx)
end Eighteen.Ports
end

section
/-
# Nonmatching runs in an 18-cycle

Write M for a matching edge and N for any other edge.
If a turn uses N,N, an automorphism can interchange its arms. A face
using that turn with M at exactly one end would give a 32-cycle by
comparison with its reflected image. Hence an N,N,N run can occur
only on an entirely nonmatching face.
-/
open SimpleGraph Function Finset
open Fin.NatCast
open scoped Classical
namespace Eighteen.Ports
variable {V : Type} {G : SimpleGraph V} {M : V → V} {a b : Ring V}
  [Fintype V] [DecidableRel G.Adj]

lemma Action.nn_reflect (S : Action G M) (ga : Good G a)
    (h1 : a 1 ≠ M (a 0)) (h2 : a 2 ≠ M (a 1)) :
    ∃ g : G ≃g G, g (a 0)=a 2 ∧ g (a 1)=a 1 ∧ g (a 2)=a 0 := by
  obtain ⟨g,hg,he⟩ := S.nt (a 1) (a 0) (a 1) (a 2) (ga.step 0).symm (S.flip_non h1)
    (ga.step 1) h2
  refine ⟨g,he,hg,S.other (ga.step 1) h2 (ga.step 0).symm (S.flip_non h1) ?_ ?_
    (ga.inj.ne (by decide)) ?_⟩
  · exact hg ▸ g.map_rel_iff.mpr (ga.step 1)
  · rw [← hg,S.equiv]
    exact g.injective.ne h2
  · exact fun e => g.injective.ne (ga.inj.ne (by decide : (0:Fin 18) ≠ 2)) (he.trans e)

lemma Action.nnn_prev (S : Action G M) (h32 : ¬cycleGraph 32 ⊑ G)
    (ga : Good G a) (h1 : a 1 ≠ M (a 0)) (h2 : a 2 ≠ M (a 1))
    (h3 : a 3 ≠ M (a 2)) : a 0 ≠ M (a 17) := by
  obtain ⟨g,h0,h1',h2'⟩ := S.nn_reflect ga h1 h2
  intro he
  have hm := S.flip_match he
  rcases ga.hover (((ga.atIndex 2).flip).map g) S.hg h32 h2'.symm h1'.symm h0.symm with h|h
  · change a 3=g (a 17) at h
    exact h3 (by rw [h,hm,← S.equiv,h0])
  · change a 17=g (a 3) at h
    exact h3 (g.injective (by rw [← h,← S.equiv,h2',hm]))

lemma Action.nnn_clear (S : Action G M) (h32 : ¬cycleGraph 32 ⊑ G)
    (ga : Good G a) (h1 : a 1 ≠ M (a 0)) (h2 : a 2 ≠ M (a 1))
    (h3 : a 3 ≠ M (a 2)) : Clear M a := by
  let N := fun i : Fin 18 => a (i+1) ≠ M (a i)
  have prev (i : Fin 18) (p : N i) (q : N (i+1)) (r : N (i+2)) : N (i-1) := by
    have he : a i ≠ M (a (i-1)) := by
      have h := S.nnn_prev h32 (ga.atIndex i)
        (by simpa [N,atIndex,add_comm (1:Fin 18) i] using p)
        (by simpa [N,atIndex,add_comm (1:Fin 18) i,add_comm (2:Fin 18) i,add_assoc,show (1:Fin 18)+1=2 by decide] using q)
        (by simpa [N,atIndex,add_comm (2:Fin 18) i,add_comm (3:Fin 18) i,add_assoc,show (2:Fin 18)+1=3 by decide] using r)
      simpa [atIndex,show (17:Fin 18)= -1 by decide,sub_eq_neg_add] using h
    simpa [N] using he
  have H (n : ℕ) : N (-↑n) ∧ N (-↑n+1) ∧ N (-↑n+2) := by
    induction n with
    | zero => exact ⟨h1,h2,h3⟩
    | succ n ih =>
      rw [Nat.cast_succ,neg_add,← sub_eq_add_neg,sub_add_cancel,
        show -(↑n : Fin 18)-1+2= -↑n+1 by abel]
      exact ⟨prev _ ih.1 ih.2.1 ih.2.2,ih.1,ih.2.1⟩
  intro i
  simpa [N] using (H (-i).val).1

lemma Action.nn_at (S : Action G M)
    (full : ∀ x u v, G.Adj x u → G.Adj x v → u ≠ v → (turn G x u v).Nonempty)
    (x : V) :
    ∃ a : Ring V, Good G a ∧ a 1≠M (a 0) ∧ a 2≠M (a 1) := by
  obtain ⟨u,hu⟩ := card_pos.mp (show 0 < ((G.neighborFinset x).erase (M x)).card by
      rw [card_erase_of_mem ((G.mem_neighborFinset _ _).mpr (S.ma _)),
        G.card_neighborFinset_eq_degree,S.hd];decide)
  obtain ⟨hu',hu⟩ := mem_erase.mp hu
  have e := (G.mem_neighborFinset _ _).mp hu
  obtain ⟨v,f,hv,uv⟩ := fourth S.hd (S.ma x) e hu'.symm
  obtain ⟨c,hc⟩ := full x u v e f uv
  obtain ⟨gc,h0,h1,h17⟩ := mt.mp hc
  refine ⟨_,gc.atIndex 17,S.flip_non ?_,?_⟩
  · change c 17≠M (c 0)
    rw [h0,h17];exact hv.symm
  · change c 1≠M (c 0)
    rw [h0,h1]; exact hu'

end Eighteen.Ports
end

section
/-
# Independent permutations across an invariant matching

If an M,N,M and an M,N,N occur, independence lets us align the common
M,N while choosing opposite exits at both ends. This forces a 32-cycle.
In the remaining case a pair N,N exists by full coverage, with M before
it because three consecutive N edges imply a spanning factor.
-/
open SimpleGraph Function Finset
open Fin.NatCast
open scoped Classical
namespace Eighteen.Ports
variable {V : Type} {G : SimpleGraph V} {M : V → V} {a b : Ring V}
  [Fintype V] [DecidableRel G.Adj]

lemma Action.no_mixed (S : Action G M) (I : Independent G M) (h32 : ¬cycleGraph 32 ⊑ G)
    (ga : Good G a) (gb : Good G b)
    (ha : a 17=M (a 0)) (ha' : a 2=M (a 1))
    (hb : b 17=M (b 0)) (hb' : b 2≠M (b 1)) : False := by
  have ma := S.flip_match ha
  have mb := S.flip_match hb
  obtain ⟨w,e,hw,hw'⟩ := fourth S.hd (ga.step 17) (ga.step 16).symm
    (ga.inj.ne (by decide))
  obtain ⟨g,h17,h16,h1⟩ := I (b 17) (b 16) (b 1) (a 17) w (a 1)
    (gb.step 16).symm (by rw [← mb];exact gb.inj.ne (by decide))
    (by rw [← mb];exact gb.step 0) (gb.inj.ne (by decide))
    e (by rw [← ma];exact hw.symm)
    (by rw [← ma];exact ga.step 0) (ga.inj.ne (by decide))
  have h0 : g (b 0)=a 0 := by rw [mb,← S.equiv,h17,← ma]
  rcases (ga.atIndex 17).hover ((gb.atIndex 17).map g) S.hg h32
    h17.symm h0.symm h1.symm with h|h
  · change a 2=g (b 2) at h
    exact hb' (g.injective (by rw [← h,← S.equiv,h1,ha']))
  · change a 16=g (b 16) at h
    exact hw' (h.trans h16)

lemma Action.force_mnn (S : Action G M) (I : Independent G M)
    (full : ∀ x u v, G.Adj x u → G.Adj x v → u ≠ v → (turn G x u v).Nonempty)
    (h32 : ¬cycleGraph 32 ⊑ G) (odd : ∀ m : ℕ, 1 ≤ m → ¬cycleGraph (2*m+1) ⊑ G)
    (x : V) (hn : ¬ ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ G)
    (ga : Good G a) (h1 : a 1 ≠ M (a 0)) :
    a 2=M (a 1) ↔ a 17≠M (a 0) := by
  have prev (c : Ring V) (gc : Good G c) (h : c 1≠M (c 0)) (h' : c 2≠M (c 1)) :
      c 17=M (c 0) := by
    by_contra he
    apply hn
    have g := gc.atIndex 17
    exact S.pure g (S.nnn_clear h32 g (S.flip_non he) h h') odd
  constructor
  · intro hm hm'
    obtain ⟨b,gb,f,g⟩ := S.nn_at full x
    exact S.no_mixed I h32 ga gb hm' hm (prev b gb f g) g
  · intro h17
    by_contra h2
    exact h17 (prev a ga h1 h2)

/-- Every nonmatching edge on every 18-cycle has exactly one matching
neighbor on the same cycle, unless a dyadic cycle already exists. -/
theorem Action.independent_mnn (S : Action G M) (I : Independent G M)
    (full : ∀ x u v, G.Adj x u → G.Adj x v → u ≠ v → (turn G x u v).Nonempty)
    (h32 : ¬cycleGraph 32 ⊑ G) (odd : ∀ m : ℕ, 1 ≤ m → ¬cycleGraph (2*m+1) ⊑ G)
    (C : (cycleGraph 18).Copy G) :
    (∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ G) ∨
      ∀ a : Ring V, Good G a → ∀ i : Fin 18, a (i+1) ≠ M (a i) →
      (a (i+2) = M (a (i+1)) ↔ a (i-1) ≠ M (a i)) := by
  by_cases hd : ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ G
  · exact Or.inl hd
  right
  intro a ga i hi
  have h := S.force_mnn I full h32 odd (C 0) hd (ga.atIndex i)
    (by simpa [atIndex,add_comm (1:Fin 18) i] using hi)
  simpa [atIndex,add_comm (1:Fin 18) i,add_comm (2:Fin 18) i,
    show (17:Fin 18)= -1 by decide,sub_eq_neg_add] using h

end Eighteen.Ports
end

section
/- In the repeating MNN case, at the midpoint of NN any two edges of a
spoke determine the incoming *edge type*. Entering along the matching
would force an M N M subpath in a shortest cycle. -/
namespace Eighteen.Tripod
open SimpleGraph Function Finset
open Fin.NatCast
variable {V : Type} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
variable {a : Ring V} {M : V → V}

structure Rules (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (M : V → V) : Prop
    extends Ports.Action G M where
  odd : ∀ k : ℕ, 1 ≤ k → ¬cycleGraph (2*k+1) ⊑ G
  pat : ∀ a : Ring V, Good G a → ∀ i : Fin 18, a (i+1) ≠ M (a i) →
    (a (i+2) = M (a (i+1)) ↔ a (i-1) ≠ M (a i))


private theorem closed (S : Rules G M) (ha : Good G a) (out : M (a 0) ∉ Set.range a) {n : ℕ} {f : ℕ → V}
    (hp : Path G f n) (he : f n=f 0) (hl : 18 ≤ n) (hu : n ≤ 19)
    (agree : ∀ i : ℕ, i ≤ 6 → f i=a i) (hd : f (n-1)≠a 17)
    (hn : f (n-1)≠f 1) : False := by
  have neq : (1 : Fin 18) ≠ 17 := by decide
  have : NeZero n := ⟨by omega⟩
  let c := fun i : Fin n => f i.val
  have red (k : ℕ) (hk : k ≤ n) : f (k%n) = f k := by
    rcases hk.eq_or_lt with rfl|h
    · rw [Nat.mod_self,he]
    · rw [Nat.mod_eq_of_lt h]
  have hs (i : Fin n) : G.Adj (c i) (c (i+1)) := by
    dsimp only [c]
    rw [Fin.val_add,Fin.val_one',Nat.mod_eq_of_lt (show 1<n by omega),red _ (by omega)]
    exact hp.step _ i.isLt
  have ht (i : Fin n) : c i ≠ c (i+2) := by
    dsimp only [c]
    rw [Fin.val_add,show (2:Fin n).val=2 from Nat.mod_eq_of_lt (by omega : 2<n)]
    by_cases hi : i.val+2 ≤ n
    · rw [red _ hi]
      exact hp.nb _ (by omega)
    rw [show i.val+2 = 1+n by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega : 1<n),
      show i.val=n-1 by omega]
    exact hn
  have hi := shortRing S.hg c hs ht (by interval_cases n <;> decide)
  rcases (show n=18 ∨ n=19 by omega) with rfl|rfl
  · have hc : Good G c := ⟨hi,hs⟩
    have e0 : c 0 = a 0 := agree 0 (by decide)
    have e1 : c 1 = a 1 := agree 1 (by decide)
    have e2 : c 2 = a 2 := agree 2 (by decide)
    have nn (i : Fin 18) : a i ≠ M (a 0) := fun e => out ⟨i,e⟩
    have step : a 2=M (a 1) := (S.pat a ha 0 (nn 1)).mpr (nn 17)
    have hm : c 17 ≠ M (a 0) := by
      rw [← e0]
      exact (S.pat c hc 0 (by rw [e0];change c 1 ≠ _; rw [e1]; exact nn 1)).mp (by
        change c 2 = M (c 1)
        rw [e2,e1,step])
    have he' : G.Adj (a 0) (c 17) := by rw [← e0]; exact (hc.step 17).symm
    rcases three S.hd (ha.step 0) (ha.step 17).symm (S.ma (a 0)) he'
        (ha.inj.ne neq) (nn 1) (nn 17) with e|e|e
    · exact hn (e.trans (agree 1 (by decide)).symm)
    · exact hd e
    · exact hm e
  · exact S.odd 9 (by decide) (makeCycle _ hi hs)

private theorem distinct (S : Rules G M) (ha : Good G a) (out : M (a 0) ∉ Set.range a) {q : ℕ → V} {n m : ℕ}
    (hq : Path G q n) (h0 : q 0=a 0) (h1 : q 1≠a 1) (h13 : q 1≠a 17)
    (hm : 6 ≤ m) (hn : 1 ≤ n) (hl : m+n ≤ 19)
    (hd : a ((m-1 : ℕ) : Fin 18) ≠ q (n-1)) : a (m : Fin 18) ≠ q n := by
  intro he
  have hp := ha.path m
  have hor : a (↑(0 : ℕ) : Fin 18) = q 0 := by simpa using h0.symm
  have hdir : a (↑(1 : ℕ) : Fin 18) ≠ q 1 := by simpa using h1.symm
  have hbig : 18 ≤ m+n := by
    by_contra! h
    exact Path.fork S.hg hp hq hor hdir (by omega) hn h he
  let f := fun k => if k ≤ m then a (k : Fin 18) else q (m+n-k)
  have left (k : ℕ) (hk : k ≤ m) : f k=a (k : Fin 18) := if_pos hk
  have right (k : ℕ) (hk : m≤k) : f k=q (m+n-k) := by
    rcases hk.eq_or_lt with rfl|hlt
    · rw [left _ le_rfl,Nat.add_sub_cancel_left]
      exact he
    · exact if_neg (not_le.mpr hlt)
  have hf : Path G f (m+n) := by
    constructor
    · intro k hk
      by_cases h : k < m
      · rw [left k h.le,left _ h]
        exact hp.step _ h
      · rw [right k (by omega),right (k+1) (by omega),
          show m+n-k=m+n-(k+1)+1 by omega]
        exact (hq.step _ (by omega)).symm
    · intro k hk
      by_cases h : k+2 ≤ m
      · rw [left k (by omega),left _ h]
        exact hp.nb _ (by omega)
      by_cases h' : m≤k
      · rw [right k h',right (k+2) (by omega),
          show m+n-k=m+n-(k+2)+2 by omega]
        exact (hq.nb _ (by omega)).symm
      rw [left k (by omega),right (k+2) (by omega),show k=m-1 by omega,
        show m+n-(m-1+2)=n-1 by omega]
      exact hd
  have eh : f (m+n)=f 0 := by
    rw [right _ (by omega),left _ (by omega),Nat.sub_self]; exact hor.symm
  have elast : f (m+n-1) = q 1 := by
    rw [right _ (by omega),show m+n-(m+n-1)=1 by omega]
  apply closed S ha out hf eh hbig hl
  · exact fun i hi => left i (by omega)
  · rw [elast]; exact h13
  · rw [elast,left 1 (by omega)]; exact h1

theorem fork19 (S : Rules G M) (ha : Good G a) (out : M (a 0) ∉ Set.range a) {q : ℕ → V} {n m : ℕ}
    (hq : Path G q n) (h0 : q 0=a 0) (h1 : q 1≠a 1) (h13 : q 1≠a 17)
    (hm : 7 ≤ m) (hn : 2 ≤ n) (hl : m+n ≤ 19) : a (m : Fin 18) ≠ q n := by
  apply distinct S ha out hq h0 h1 h13 (by omega) (by omega) hl
  have cut : Path G q (n-1) :=
    ⟨fun i hi => hq.step _ (by omega),fun i hi => hq.nb _ (by omega)⟩
  apply distinct S ha out cut h0 h1 h13 (by omega) (by omega) (by omega)
  have prev : Path G q (n-1-1) :=
    ⟨fun i hi => hq.step _ (by omega),fun i hi => hq.nb _ (by omega)⟩
  by_cases h : n=2
  · rw [h]
    intro hh
    apply (ha.path (m-1-1)).ne S.hg (by omega) (by omega)
    simpa using (hh.trans h0).symm
  exact Path.fork S.hg (ha.path (m-1-1)) prev (by simpa using h0.symm)
    (by simpa using h1.symm) (by omega) (by omega) (by omega)


variable {b c : Ring V} {d : ℕ}
lemma no_bridge (S : Rules G M) (gc : Good G c) (ga : Good G a) (gb : Good G b)
    (hd : 1 ≤ d) (hu : d ≤ 2) (ha : a 0=c 0) (hb : b 0=c (d : Fin 18))
    (matching : c 1 = M (a 0)) (offA : c 1 ∉ Set.range a) (offB : c ((d-1 : ℕ) : Fin 18) ∉ Set.range b)
    {m n : ℕ} (hm : m ≤ 9) (hn : n ≤ 8) :
    a (m : Fin 18) ≠ b (n : Fin 18) := by
  obtain ⟨q,hq,q0,q1,qe⟩ := connector gc gb hd hb offB n
  rw [← qe]
  have start := q0.trans ha.symm
  have diff (j : Fin 18) : q 1 ≠ a j := fun e => offA ⟨j,e.symm.trans q1⟩
  by_cases m0 : m=0
  · rw [m0,Nat.cast_zero,← start]
    exact hq.ne S.hg (by omega) (by omega)
  by_cases small : m+(d+n) < 18
  · exact Path.fork S.hg (ga.path m) hq (by simpa using start.symm)
      (by simpa using (diff 1).symm) (by omega) (by omega) small
  exact fork19 S ga (by rwa [← matching]) hq start (diff 1) (diff 17) (by omega) (by omega) (by omega)

lemma separated (S : Rules G M) (gc : Good G c) (ga : Good G a) (gb : Good G b)
    (hd : 1 ≤ d) (hu : d ≤ 2) (ha : a 0=c 0) (hb : b 0=c (d : Fin 18))
    (matching : c 1 = M (a 0)) (offA : c 1 ∉ Set.range a) (offB : c ((d-1 : ℕ) : Fin 18) ∉ Set.range b)
    : Apart a b := by
  by_contra h
  rw [Apart,Set.disjoint_left] at h
  push Not at h
  obtain ⟨_,⟨i,rfl⟩,⟨j,e⟩⟩ := h
  obtain ⟨s,t,he,nt⟩ : ∃ s t, a s=b t ∧ t ≠ 9 := by
    by_cases hj : j = 9
    · subst j
      have ap : G.Adj (b 9) (a (i+1)) := by rw [e]; exact ga.step i
      have am : G.Adj (b 9) (a (i-1)) := by rw [e]; simpa using (ga.step (i-1)).symm
      by_cases p : a (i+1)=b 10
      · exact ⟨_,10,p,by decide⟩
      by_cases q : a (i+1)=b 8
      · exact ⟨_,8,q,by decide⟩
      rcases three S.hd ap (gb.step 9) (gb.step 8).symm am p q
          (gb.inj.ne (by decide)) with k|k|k
      · exact (ga.inj.ne ((by decide : ∀ i : Fin 18, i-1 ≠ i+1) i) k).elim
      · exact ⟨_,10,k,by decide⟩
      · exact ⟨_,8,k,by decide⟩
    exact ⟨i,j,e.symm,hj⟩
  obtain ⟨u,m,gu,ru,u0,um,hm,_⟩ := ga.turnTo s
  obtain ⟨v,n,gv,rv,v0,vn,_,hn⟩ := gb.turnTo t
  exact no_bridge S gc gu gv hd hu (u0.trans ha) (v0.trans hb)
    (by rwa [u0]) (by rwa [ru]) (by rwa [rv]) hm (hn nt) (um.trans (he.trans vn.symm))

end Eighteen.Tripod

end

section
open SimpleGraph Function Finset
open Fin.NatCast
namespace Eighteen.Tripod
variable {V : Type} {G : SimpleGraph V} {a b c d : Ring V} {M : V → V}

open Boundary in
lemma perimeter (gc : Good G c) (ga : Good G a) (gb : Good G b) (gd : Good G d)
    (pa : a 0=c 0) (qb : b 1=c 2) (pd : d 0=c 3) (qd : d 1=c 4)
    (mid : a 2=b 17) (La : Link c a 0 0) (Lb : Link c b 1 0) (Ld : Link c d 3 0)
    (abEdge : Link a b 1 17)
    (z : Apart (a) (d)) (w : Apart (b) (d)) :
    cycleGraph 64 ⊑ G := by
  obtain ⟨ta⟩ := (ga).backward 0 16 (by decide) first
    (by unfold first;decide) (pa) (show a (0-(16:ℕ))=b 17 from mid)
  obtain ⟨tb⟩ := (gb).backward 17 16 (by decide) second
    (by unfold second;decide) rfl (show b (17-(16:ℕ))=c 2 from qb)
  obtain ⟨bridgeTrail⟩ := gc.forward 2 1 (by decide) bridge
    (by unfold bridge;decide) rfl (show c (2+(1:ℕ))=c 3 from rfl)
  obtain ⟨e⟩ := (gd).backward 0 17 (by decide) third
    (by unfold third;decide) (pd) (show d (0-(17:ℕ))=c 4 from qd)
  obtain ⟨f⟩ := gc.forward 4 14 (by decide) last
    (by unfold last;decide) rfl (show c (4+(14:ℕ))=c 0 from rfl)
  have ab : Disjoint (a '' first) (b '' second) :=
    ((abEdge).symm.disj (by unfold second;decide) (by unfold second;decide)).symm
  have abc := (ta.join tb ab).join bridgeTrail (Set.disjoint_union_left.mpr
    ⟨((La).disj (by unfold bridge;decide) (by unfold bridge;decide)).symm,
     ((Lb).disj (by unfold bridge;decide) (by unfold bridge;decide)).symm⟩)
  have de : Disjoint (c '' bridge) (d '' third) := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨k,hk,rfl⟩ ⟨l,hl,e⟩
    change k=3 at hk
    subst k
    exact hl ((gd).inj (e.trans (pd).symm))
  have abcd := abc.join e (Set.disjoint_union_left.mpr
    ⟨Set.disjoint_union_left.mpr ⟨z.disj,w.disj⟩,de⟩)
  have df : Disjoint (c '' bridge) (c '' last) := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨k,hk,rfl⟩ ⟨l,hl,e⟩
    change k=3 at hk
    exact (by unfold last;decide : (3 : Fin 18) ∉ last)
      (((gc.inj e).trans hk) ▸ hl)
  have all := abcd.join f (Set.disjoint_union_left.mpr ⟨Set.disjoint_union_left.mpr
    ⟨Set.disjoint_union_left.mpr
      ⟨(La).symm.disj (by unfold first;decide) (by unfold first;decide),
       ((Lb).disj (by unfold last;decide) (by unfold last;decide)).symm⟩,df⟩,
       ((Ld).disj (by unfold last;decide) (by unfold last;decide)).symm⟩)
  exact all.copy (by decide)


lemma simpleLink (hg : Girth G) (ha : Good G a) (hb : Good G b)
    (h0 : a 0=b 0) (h1 : a 1=b 1) (diff : a 2 ≠ b 2) (more : a 17 ≠ b 17) :
    Link a b 0 0 := by
  refine ⟨.inl ⟨h0,h1⟩,Set.disjoint_left.mpr ?_,Set.disjoint_left.mpr ?_⟩
  · rintro _ ⟨i,rfl⟩ ⟨j,hj,hj',e⟩
    exact (hb.separate ha hg h0.symm h1.symm diff.symm more.symm j i e).elim hj hj'
  · rintro _ ⟨i,rfl⟩ ⟨j,hj,hj',e⟩
    exact (ha.separate hb hg h0 h1 diff more j i e).elim hj hj'

lemma crossed (hg : Girth G) (ha : Good G a) (hb : Good G b)
    (h0 : a 1=b 0) (h1 : a 2=b 17) (diff : a 3 ≠ b 16) (more : a 0 ≠ b 1) :
    Link a b 1 17 := by
  have e := simpleLink (a := rot a 1) (b := flip b) hg (ha.rot 1) hb.flip h0 h1 diff more
  refine ⟨.inr ⟨h0,h1⟩,Set.disjoint_left.mpr ?_,Set.disjoint_left.mpr ?_⟩
  · rintro _ hx ⟨k,hk,hl,rfl⟩
    rw [← range_rot a 1] at hx
    exact ((by decide : ∀ i : Fin 18, i ≠ 17 → i ≠ 17+1 → ¬(-i=0 ∨ -i=0+1)) k hk hl)
      (e.symm.hit (k := -k) (by simpa [flip] using hx))
  · rintro _ ⟨i,rfl⟩ ⟨j,hj,hj',p⟩
    apply ((by decide : ∀ i : Fin 18, i ≠ 1 → i ≠ 1+1 → ¬(i-1=0 ∨ i-1=0+1)) j hj hj')
    exact e.hit (k:=j-1) ⟨-i,by simpa [rot,flip] using p.symm⟩
end Eighteen.Tripod

end

section
open SimpleGraph Function Finset
open Fin.NatCast
namespace Eighteen.Tripod
variable {V : Type} {G : SimpleGraph V} {a b c d : Ring V} {M : V → V}
variable [Fintype V] [DecidableRel G.Adj]

lemma midEdge (S : Rules G M) (gc : Good G c) (ga : Good G a)
    (p : a 0=c 0) (q : a 1=c 1) (n : c 1 ≠ M (c 0))
    (diverge : (c 2 = M (c 1) ↔ a 2 ≠ M (a 1))) :
    Link c a 0 0 := by
  have f := S.pat c gc 0 n
  have e := S.pat a ga 0 (by change a 1 ≠ _; rwa [p,q])
  change (c 2 = M (c 1) ↔ c 17 ≠ M (c 0)) at f
  change (a 2 = M (a 1) ↔ a 17 ≠ M (a 0)) at e
  apply simpleLink S.hg gc ga p.symm q.symm
  · intro eq
    rw [q,← eq] at diverge
    exact iff_not_self diverge
  · intro eq
    rw [p,← eq] at e
    exact iff_not_self (e.trans (f.symm.trans diverge))

lemma wings (S : Rules G M) (gc : Good G c) (ga : Good G a) (gb : Good G b) (gd : Good G d)
    (ma : c 3=M (c 2)) (pa : a 0=c 0) (qb : b 1=c 2) (pd : d 0=c 3) (qd : d 1=c 4)
    (mid : a 2=b 17) (La : Link c a 0 0) (Lb : Link c b 1 0) (Ld : Link c d 3 0)
    (abEdge : Link a b 1 17) : cycleGraph 64 ⊑ G := by
  have m : c 2 = M (d 0) := by rw [pd,ma,S.inv]
  have out : c 2 ∉ Set.range d := fun h =>
    (by decide : ¬ ((2 : Fin 18)=3 ∨ (2 : Fin 18)=3+1)) (Ld.hit h)
  have ax : c 2 ∉ Set.range a := fun h =>
    (by decide : ¬ ((2 : Fin 18)=0 ∨ (2 : Fin 18)=0+1)) (La.hit h)
  have bx : c 3 ∉ Set.range b := fun h =>
    (by decide : ¬ ((3 : Fin 18)=1 ∨ (3 : Fin 18)=1+1)) (Lb.hit h)
  apply perimeter gc ga gb gd pa qb pd qd mid La Lb Ld abEdge
  · have ha : a 1=c 1 := by
      rcases La.edge with e|e
      · exact e.2.symm
      · exact (gc.inj.ne (by decide : (1:Fin 18)≠0) (e.2.trans pa)).elim
    have h := separated (d:=2) S (gc.rot 3).flip gd (ga.rot 1) (by decide) (by decide)
      pd ha m out (by rw [range_rot];exact ax)
    simpa only [Apart,range_rot] using h.symm
  · have h := separated (d:=1) S (gc.rot 3).flip gd (gb.rot 1) (by decide) (by decide)
      pd qb m out (by rw [range_rot];exact bx)
    simpa only [Apart,range_rot] using h.symm

theorem solve (S : Rules G M) (I : Ports.Independent G M)
    (full : ∀ x u v, G.Adj x u → G.Adj x v → u ≠ v → (turn G x u v).Nonempty)
    (x : V) : cycleGraph 64 ⊑ G := by
  have two : ∃ u v, G.Adj x u ∧ G.Adj x v ∧ u ≠ M x ∧ v ≠ M x ∧ u ≠ v := by
    obtain ⟨u,hu,ne⟩ : ∃ u, G.Adj x u ∧ u ≠ M x := by
      by_contra! hn
      have s : G.neighborFinset x ⊆ {M x} := by
        intro v hv
        exact mem_singleton.mpr (hn v ((G.mem_neighborFinset x v).mp hv))
      have := card_le_card s
      rw [card_neighborFinset_eq_degree,S.hd,card_singleton] at this
      omega
    obtain ⟨v,hv,uv,mv⟩ := fourth S.hd hu (S.ma x) ne
    exact ⟨u,v,hu,hv,ne,mv.symm,uv⟩
  obtain ⟨u,v,hu,hv,nu,nv,uv⟩ := two
  obtain ⟨c',hc'⟩ := full x v u hv hu uv.symm
  obtain ⟨g',p',q',r'⟩ := mt.mp hc'
  let c := rot c' 17
  have gc : Good G c := g'.rot 17
  have n0 : c 0 ≠ M (c 1) := by change c' 17 ≠ M (c' 0); rwa [r',p']
  have n1 : c 2 ≠ M (c 1) := by change c' 1 ≠ M (c' 0); rwa [q',p']
  have m : c 3=M (c 2) := (S.pat c gc 1 n1).mpr n0
  have n3 : c 4 ≠ M (c 3) := by rw [m,S.inv]; exact gc.inj.ne (by decide)
  have n4 : c 5 ≠ M (c 4) := fun h => (S.pat c gc 3 n3).mp h (S.flip_match m)
  obtain ⟨a',ea⟩ := full _ _ _ (S.ma _) (gc.step 0).symm n0.symm
  obtain ⟨gA,tA,uA,vA⟩ := mt.mp ea
  let a := rot a' 17
  have ga : Good G a := gA.rot 17
  have pa : a 0=c 0 := vA
  have qa : a 1=c 1 := tA
  have ma : a 2=M (c 1) := uA
  have fa : G.Adj (M (c 1)) (a 3) := by rw [← ma];exact ga.step 2
  have na : a 3 ≠ c 1 := by rw [← qa];exact ga.inj.ne (by decide)
  obtain ⟨w,hw,nw,mw⟩ := fourth S.hd fa (S.ma _).symm na
  obtain ⟨g,hx,h0,h3⟩ := I _ _ _ _ _ _ (gc.step 0).symm n0 fa na
    (gc.step 1) n1 hw mw.symm
  let b := g ∘ rev a
  have gb : Good G b := ga.rev.map g
  have pb : b 0=c 1 := (congrArg g qa).trans hx
  have qb : b 1=c 2 := (congrArg g pa).trans h0
  have mb : b 17=M (c 1) := (congrArg g ma).trans ((S.equiv g _).symm.trans (congrArg M hx))
  have ab := crossed S.hg ga gb (qa.trans pb.symm) (ma.trans mb.symm)
    (show a 3 ≠ b 16 by change a 3 ≠ g (a 3); rwa [h3])
    (by rw [pa,qb];exact gc.inj.ne (by decide))
  obtain ⟨d',ed⟩ := full _ _ _ (S.ma _) (gc.step 3).symm (S.flip_non n3).symm
  obtain ⟨gD,tD,uD,vD⟩ := mt.mp ed
  let d := rot d' 17
  have gd : Good G d := gD.rot 17
  have pd : d 0=c 3 := vD
  have qd : d 1=c 4 := tD
  have md : d 2=M (c 4) := uD
  refine wings S gc ga gb gd m pa qb pd qd (ma.trans mb.symm) ?_ ?_ ?_ ab
  · exact midEdge S gc ga pa qa (S.flip_non n0)
      ⟨fun e => (n1 e).elim,fun e => (e (by rw [qa,ma])).elim⟩
  · apply Link.unrot
    apply midEdge S (gc.rot 1) (gb.rot 0) pb qb n1
    change c 3 = M (c 2) ↔ b 2 ≠ M (b 1)
    exact ⟨fun _ e => (S.pat b gb 0 (by change b 1 ≠ _;rwa [pb,qb])).mp e
      (by change b 17 = _;rwa [pb]),fun _ => m⟩
  · apply Link.unrot
    apply midEdge S (gc.rot 3) (gd.rot 0) pd qd n3
    change c 5 = M (c 4) ↔ d 2 ≠ M (d 1)
    exact ⟨fun e => (n4 e).elim,fun e => (e (by rw [qd,md])).elim⟩
end Eighteen.Tripod

end
/- A cubic vertex-transitive counterexample of girth 18 without odd cycles
must carry an invariant matching with coupled local permutations. -/
open SimpleGraph Eighteen in
theorem cubic_transitive_eighteen_reduction {V : Type} (G : SimpleGraph V)
    [Fintype V] [DecidableRel G.Adj] (hd : ∀ x, G.degree x=3)
    (ht : ∀ x y, ∃ g : G ≃g G, g x=y) (hg : Girth G)
    (odd : ∀ m : ℕ, 1 ≤ m → ¬cycleGraph (2*m+1) ⊑ G)
    (copy : cycleGraph 18 ⊑ G)
    (no : ¬ ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ G) :
    (∀ x u v, G.Adj x u → G.Adj x v → u ≠ v → (turn G x u v).Nonempty) ∧
    (∃ x u v, G.Adj x u ∧ G.Adj x v ∧ u ≠ v ∧ 2 ≤ (turn G x u v).card) ∧
    ∃ M, Ports.Action G M ∧ Ports.Coupled G M := by
  obtain ⟨C⟩ := copy
  by_contra bad
  apply no
  apply reduce_full_repeated hd ht hg odd C
  intro full rep
  rcases Ports.action_or_dyadic hd ht hg odd C full with ⟨M,S⟩|sol
  · have pair : ¬ Ports.Coupled G M := fun h => bad ⟨full,rep,M,S,h⟩
    have i := S.independent pair
    have h32 : ¬ cycleGraph 32 ⊑ G := fun h => no ⟨5,by decide,h⟩
    rcases S.independent_mnn i full h32 odd C with sol|pat
    · exact sol
    exact ⟨6,by decide,Tripod.solve ⟨S,odd,pat⟩ i full (C 0)⟩
  exact sol
#print axioms Eighteen.Tripod.solve
#print axioms cubic_transitive_eighteen_reduction
