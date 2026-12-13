import M22Port
import TwentyTwoHover
/-!
# Aligning runs outside an invariant matching

At a vertex reached by a nonmatching edge there is exactly one other
nonmatching continuation. Consequently two aligned nonmatching paths
agree as far as they both continue. At a matching edge, independence
lets us arrange either continuation on either end.
-/
open SimpleGraph Function
open Fin.NatCast
namespace TwentyTwo.Ports.Run
variable {V : Type} {G : SimpleGraph V} {M : V → V}
variable {a b : Ring V}

variable {r : ℕ}

structure Meet (G : SimpleGraph V) (a b : Ring V) (r : ℕ) : Prop where
  ga : Good G a
  gb : Good G b
  h0 : a 0=b 0
  he : a ↑r=b ↑r
  before : a 21≠b 21
  after : a (↑r+1)≠b (↑r+1)

lemma Meet.symm (h : Meet G a b r) : Meet G b a r :=
  ⟨h.gb,h.ga,h.h0.symm,h.he.symm,h.before.symm,h.after.symm⟩

lemma Meet.common (h : Meet G a b r) (hg : Girth G) (hr : r ≤ 10)
    (i : ℕ) (hi : i ≤ r) : a ↑i=b ↑i := by
  induction i with
  | zero => exact h.h0
  | succ i ih =>
    have he : atIndex a ↑i 0=atIndex b ↑i 0 := by simpa [atIndex] using ih (by omega)
    by_contra hn
    have hd : atIndex a ↑i 1≠atIndex b ↑i 1 := by simpa [atIndex,add_comm] using hn
    let k : Fin 22 := ↑(r-i:ℕ)
    have hk : k.val=r-i := by
      change (↑(r-i:ℕ):Fin 22).val=r-i
      rw [Fin.val_natCast,Nat.mod_eq_of_lt (by omega)]
    have hne : k≠0 := by omega
    apply (h.ga.atIndex ↑i).apart (h.gb.atIndex ↑i) hg he hd k k hne hne (by omega)
    simpa [atIndex,k,← Nat.cast_add,Nat.sub_add_cancel (by omega : i ≤ r)] using h.he


def Mark (M : V → V) (a : Ring V) (i : Fin 22) := a (i+1) = M (a i)

variable [Fintype V] [DecidableRel G.Adj]

structure Setting (G : SimpleGraph V) (M : V → V) [Fintype V] [DecidableRel G.Adj]
    : Prop extends Action G M where
  indep : Independent G M
  h32 : ¬ cycleGraph 32 ⊑ G

variable (S : Setting G M)
include S
lemma match_map (g : G ≃g G) (i : Fin 22) : Mark M (g ∘ a) i ↔ Mark M a i := by
  simp only [Mark,Function.comp_apply,S.equiv,g.injective.eq_iff]

lemma next_not (ha : Good G a) {i : Fin 22} (h : Mark M a i) :
    ¬ Mark M a (i+1) := by
  intro h'
  have e := S.flip_match h
  apply ha.inj.ne (show i+1+1≠i from (by decide : ∀ i : Fin 22, i+1+1≠i) i)
  exact h'.trans e.symm

lemma before_ne {i : Fin 22} (m : Mark M a (i-1)) : a (i-1) = M (a i) := by
  unfold Mark at m
  rw [sub_add_cancel] at m
  exact S.flip_match m

lemma after_ne {i : Fin 22} (m : ¬ Mark M a (i-1)) : a (i-1) ≠ M (a i) := by
  unfold Mark at m
  rw [sub_add_cancel] at m
  exact S.flip_non m

lemma line (ha : Good G a) (hb : Good G b) (i : Fin 22)
    (e0 : a i=b i) (e1 : a (i+1)=b (i+1))
    (p : ¬ Mark M a i) (u : Mark M a (i+1) ↔ Mark M b (i+1)) :
    a (i+1+1)=b (i+1+1) := by
  by_cases h : Mark M a (i+1)
  · exact h.trans ((congrArg M e1).trans (u.mp h).symm)
  have h' := u.not.mp h
  have ad : G.Adj (a (i+1)) (b (i+1+1)) := e1.symm ▸ hb.step (i+1)
  have neq : a i ≠ a (i+1+1) := ha.inj.ne ((by decide : ∀ i : Fin 22, i≠i+1+1) i)
  apply (S.other (ha.step i).symm (S.flip_non p) (ha.step (i+1)) h ad _ neq _).symm
  · rw [e1]; exact h'
  · rw [e0]; exact hb.inj.ne ((by decide : ∀ i : Fin 22, i≠i+1+1) i)

lemma startM (ha : Good G a) (hb : Good G b)
    (ma : Mark M a 0) (mb : Mark M b 0) (alt : Bool) :
    ∃ g : G ≃g G, a 0=g (b 0) ∧ a 1=g (b 1) ∧
       a 21≠g (b 21) ∧ (if alt then a 2=g (b 2) else a 2≠g (b 2)) := by
  have eq : a 1=M (a 0) := ma
  have eq' : b 1=M (b 0) := mb
  obtain ⟨y,hy,ny,dy⟩ := fourth S.hd (ha.step 0) (ha.step 21).symm
    (ha.inj.ne (by decide : (0:Fin 22)+1≠21))
  have choice : ∃ w, G.Adj (a 1) w ∧ w ≠ a 0 ∧ (if alt then a 2=w else a 2≠w) := by
    cases alt
    · obtain ⟨w,hw,nw,dw⟩ := fourth S.hd (ha.step 0).symm (ha.step 1)
        (ha.inj.ne (by decide : (0:Fin 22)≠1+1))
      exact ⟨w,hw,nw.symm,dw⟩
    · exact ⟨_,ha.step 1,ha.inj.ne (by decide : (1:Fin 22)+1≠0),rfl⟩
  obtain ⟨w,hw,nw,dw⟩ := choice
  have bn : b 21≠M (b 0) := by rw [← eq']; exact hb.inj.ne (by decide)
  have yn : y ≠ M (a 0) := by rw [← eq];exact ny.symm
  have be : G.Adj (M (b 0)) (b 2) := by rw [← eq'];exact hb.step 1
  obtain ⟨g,hg,gy,gw⟩ := S.indep (b 0) (b 21) (b 2) (a 0) y w
    (hb.step 21).symm bn be (hb.inj.ne (by decide)) hy yn (eq ▸ hw) nw
  refine ⟨g,hg.symm,?_,?_,?_⟩
  · rw [eq,eq',← S.equiv,hg]
  · rw [gy]; exact dy
  · rw [gw]; exact dw

theorem edge (ha : Good G a) (hb : Good G b) (ma : Mark M a 0) (mb : Mark M b 0) :
    ∃ g : G ≃g G, Meet G a (g ∘ b) 1 := by
  obtain ⟨g,h0,h1,hn,h2⟩ := startM S ha hb ma mb false
  exact ⟨g,ha,hb.map g,h0,h1,hn,h2⟩

lemma first (ha : Good G a) (hb : Good G b) (ma : Mark M a 0) (mb : Mark M b 0)
    (p : Mark M a 2) (q : ¬ Mark M b 2) : ∃ g : G ≃g G, Meet G a (g ∘ b) 2 := by
  obtain ⟨g,h0,_,hn,h2⟩ := startM S ha hb ma mb true
  change a 2=g (b 2) at h2
  refine ⟨g,ha,hb.map g,h0,h2,hn,?_⟩
  change a 3≠g (b 3)
  intro e
  exact q ((match_map S g 2).mp (e.symm.trans ((show a 3=M (a 2) from p).trans (congrArg M h2))))

end TwentyTwo.Ports.Run
