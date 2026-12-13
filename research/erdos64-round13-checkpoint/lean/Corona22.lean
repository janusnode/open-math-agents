import Tetra22
import TwentyTwoScope
/-!
# The local structure in the unique four-edge completion case

A shortest cycle is equipped with a second shortest cycle, or ear,
along each two-edge interval. Number an ear so that its long outside
path starts at the right endpoint of the interval, runs through
positions 1 to 19, and ends at the left endpoint at position 20.
-/
open SimpleGraph Function
open Fin.NatCast
namespace TwentyTwo
variable {V : Type} {G : SimpleGraph V} {a b c : Ring V} {i : Fin 22}

def FourArc (G : SimpleGraph V) : Prop :=
  ∀ p q : ℕ → V, Path G p 4 → Path G q 4 → ∃ g : G ≃g G, ∀ i : ℕ, i ≤ 4 → g (p i)=q i

lemma FourArc.tetra (T : FourArc G) : Tetra G := by
  intro a b ga gb
  obtain ⟨g,h⟩ := T _ _ (ga.path 4) (gb.path 4)
  exact ⟨g,h 0 (by decide),h 1 (by decide),h 2 (by decide),h 3 (by decide),h 4 (by decide)⟩

structure Ear (G : SimpleGraph V) (a : Ring V) (i : Fin 22) (b : Ring V) : Prop where
  good : Good G b
  r : b 0=a (i+2)
  m : b 21=a (i+1)
  l : b 20=a i
  top : b 1≠a (i+3)
  bot : b 19≠a (i-1)

structure Corona (G : SimpleGraph V) (a : Ring V) (B : Fin 22 → Ring V) : Prop where
  base : Good G a
  atPos : ∀ i, Ear G a i (B i)

def mirror (b : Ring V) : Ring V := fun r => b (20-r)
lemma Good.mirror (gb : Good G b) : Good G (TwentyTwo.mirror b) := by
  have e : TwentyTwo.mirror b=TwentyTwo.flip (TwentyTwo.atIndex b 20) := by
    funext i
    simp [TwentyTwo.mirror,TwentyTwo.flip,TwentyTwo.atIndex,sub_eq_neg_add]
  rw [e]
  exact (gb.atIndex 20).flip

lemma Ear.mirror (h : Ear G a i b) :
    Ear G (flip a) (-i-2) (TwentyTwo.mirror b) := by
  refine ⟨h.good.mirror,?_,?_,?_,?_,?_⟩
  · change b 20=a (-(-i-2+2))
    rw [show -(-i-2+2)=i by abel,h.l]
  · change b 21=a (-(-i-2+1))
    rw [show -(-i-2+1)=i+1 by abel,h.m]
  · change b 0=a (-(-i-2))
    rw [show -(-i-2)=i+2 by abel,h.r]
  · change b 19≠a (-(-i-2+3))
    rw [show -(-i-2+3)=i-1 by abel]
    exact h.bot
  · change b 1≠a (-(-i-2-1))
    rw [show -(-i-2-1)=i+3 by abel]
    exact h.top

lemma Ear.top' (h : Ear G a i b) : b 1≠a (i+1) := by
  rw [← h.m]
  exact h.good.inj.ne (by decide)

lemma Ear.bot' (h : Ear G a i b) : b 19≠a (i+1) := by
  rw [← h.m]
  exact h.good.inj.ne (by decide)

lemma Ear.leftAdj (h : Ear G a i b) : G.Adj (a i) (b 19) := by
  rw [← h.l]
  exact (h.good.step 19).symm

lemma Ear.rightAdj (h : Ear G a i b) : G.Adj (a (i+2)) (b 1) := by
  rw [← h.r]
  exact h.good.step 0

variable [Fintype V] [DecidableRel G.Adj]

lemma third_eq (hd : ∀ t, G.degree t=3) {x p q u v : V}
    (ap : G.Adj x p) (aq : G.Adj x q) (au : G.Adj x u) (av : G.Adj x v)
    (np : p≠q) (up : u≠p) (uq : u≠q) (vp : v≠p) (vq : v≠q) : u=v :=
  ((three hd ap aq au av np up.symm uq.symm).resolve_left vp |>.resolve_left vq).symm

def Axes (G : SimpleGraph V) : Prop :=
  ∀ a : Ring V, Good G a → ∀ s : Fin 22, s.val%2=0 →
    (∃ g : G ≃g G, ∀ j, g (a j)=a (j+s)) ∧
    (∃ g : G ≃g G, ∀ j, g (a j)=a (s-j))

def Spins (G : SimpleGraph V) : Prop :=
  ∀ a : Ring V, Good G a → ∀ s : Fin 22, s.val%2=0 →
    ∃ g : G ≃g G, ∀ j, g (a j)=a (j+s)

omit [Fintype V] [DecidableRel G.Adj] in
lemma Axes.spins (h : Axes G) : Spins G := fun a ga s hs => (h a ga s hs).1

def AllEars (G : SimpleGraph V) := ∀ a, Good G a → ∃ b, Ear G a 0 b

structure Calm (G : SimpleGraph V) [DecidableRel G.Adj] : Prop where
  hd : ∀ t, G.degree t=3
  hg : Girth G
  odd : ¬cycleGraph 23 ⊑ G
  h32 : ¬cycleGraph 32 ⊑ G
  spins : Spins G
  u : Unique4 G

lemma Calm.sparse (H : Calm G) : Sparse G := ⟨H.hg,H.odd,H.u.five.six⟩

omit [Fintype V] [DecidableRel G.Adj] in
lemma Tetra.map (T : Tetra G) (U : Unique4 G) (ga : Good G a) (gb : Good G b) :
    ∃ g : G ≃g G, ∀ i, g (a i)=b i := by
  obtain ⟨g,e0,e1,e2,e3,e4⟩ := T _ _ ga gb
  have eq := U _ _ (ga.map g) gb e0 e1 e2 e3 e4
  exact ⟨g,fun i => congrFun eq i⟩

omit [Fintype V] [DecidableRel G.Adj] in
lemma Tetra.axes (T : Tetra G) (U : Unique4 G) : Axes G := by
  intro a ga s _
  refine ⟨T.map U ga (ga.atIndex s),?_⟩
  obtain ⟨g,e⟩ := T.map U ga (ga.atIndex s).flip
  exact ⟨g,fun j => by simpa [flip,atIndex,sub_eq_neg_add] using e j⟩

omit [Fintype V] [DecidableRel G.Adj] in
lemma AllEars.corona (H : AllEars G) (ga : Good G a) : ∃ B, Corona G a B := by
  choose B hb using fun i => H _ (ga.atIndex i)
  refine ⟨B,ga,fun i => ?_⟩
  have p := hb i
  refine ⟨p.good,?_,?_,?_,?_,?_⟩
  · simpa [atIndex,add_comm] using p.r
  · simpa [atIndex,add_comm] using p.m
  · simpa [atIndex] using p.l
  · simpa [atIndex,add_comm] using p.top
  · simpa [atIndex,sub_eq_neg_add] using p.bot

lemma Calm.earUnique (H : Calm G) (ga : Good G a)
    (h : Ear G a i b) (k : Ear G a i c) : b=c := by
  have l : b 19=c 19 := third_eq H.hd
    (show G.Adj (a i) (a (i-1)) by simpa using (ga.step (i-1)).symm)
    (ga.step i) h.leftAdj k.leftAdj (ga.inj.ne (by
      exact (by decide : ∀ i : Fin 22, i-1≠i+1) i)) h.bot h.bot' k.bot k.bot'
  have r : b 1=c 1 := third_eq H.hd
    (show G.Adj (a (i+2)) (a (i+3)) from by
      simpa [add_assoc,show (2:Fin 22)+1=3 by decide] using ga.step (i+2))
    (show G.Adj (a (i+2)) (a (i+1)) by
      simpa [add_assoc,show (1:Fin 22)+1=2 by decide] using (ga.step (i+1)).symm)
    h.rightAdj k.rightAdj (ga.inj.ne (by exact (by decide : ∀ i : Fin 22, i+3≠i+1) i))
    h.top h.top' k.top k.top'
  have e := H.u _ _ (h.good.atIndex 19) (k.good.atIndex 19) l
    (h.l.trans k.l.symm) (h.m.trans k.m.symm) (h.r.trans k.r.symm) r
  funext j
  simpa [atIndex] using congrFun e (j-19)

variable {B : Fin 22 → Ring V}

lemma Corona.rotate (h : Corona G a B) (H : Calm G) (s : Fin 22) (hs : s.val%2=0) :
    ∃ g : G ≃g G, (∀ j, g (a j)=a (j+s)) ∧ ∀ i r, g (B i r)=B (i+s) r := by
  obtain ⟨g,e⟩ := H.spins _ h.base s hs
  change ∀ j, g (a j)=a (j+s) at e
  refine ⟨g,e,fun i r => ?_⟩
  have b := h.atPos i
  have m : Ear G a (i+s) (g ∘ B i) := by
    refine ⟨b.good.map g,?_,?_,?_,?_,?_⟩
    · simp only [comp_apply,b.r,e,add_right_comm i 2 s]
    · simp only [comp_apply,b.m,e,add_right_comm i 1 s]
    · simp only [comp_apply,b.l,e]
    · rw [show i+s+3=i+3+s by abel,← e]
      exact g.injective.ne b.top
    · rw [show i+s-1=i-1+s by abel,← e]
      exact g.injective.ne b.bot
  exact congrFun (H.earUnique h.base m (h.atPos _)) r

end TwentyTwo
#print axioms TwentyTwo.Corona.rotate
