import TwinFrame
/-!
# Reflection and the unique-frame case

A reflection reverses the order of a common interval of matching slots.
If an N–M–N frame has only one completion then every two faces can be
identified by an automorphism, and an exterior neighbor is determined
by its attachment slot.
-/
open SimpleGraph Function
open Fin.NatCast
namespace Twenty.Twin
open Halo
variable {V : Type} {G : SimpleGraph V} {M : V → V}
variable {a b c d : Ring V} {p q : Pin} {i j : Slot}

def opposite (i : Slot) (w : Fin 5) := -i-(w.val:Slot)
def Pin.mirror (p : Pin) : Pin := ⟨opposite p.r p.w,opposite p.s p.w,p.w⟩
def inverse (k : Pos) (w : Fin 5) := (↑(2*w.val+1:ℕ) : Pos)-k

private lemma mirror_pos : ∀ (i : Slot) (w : Fin 5) (k : Pos),
    1-(k+pos (opposite i w))=inverse k w+pos i := by decide +kernel

private lemma mirror_size : ∀ (w : Fin 5) (k : Pos),
    (inverse k w).val < 2*(w.val+1) ↔ k.val < 2*(w.val+1) := by decide +kernel

lemma Bond.mirror (e : Bond a b p) : Bond (rev a) (rev b) p.mirror := by
  constructor
  · intro k hk
    change a (1-(k+pos (opposite p.r p.w)))=b (1-(k+pos (opposite p.s p.w)))
    rw [mirror_pos,mirror_pos]
    exact e.eq _ ((mirror_size _ _).mpr hk)
  · intro k l h
    have g := e.only (1-k) (1-l) h
    apply (mirror_size p.w _).mp
    change (inverse (k-pos (opposite p.r p.w)) p.w).val < p.size
    have m := mirror_pos p.r p.w (k-pos (opposite p.r p.w))
    rw [sub_add_cancel] at m
    rwa [← sub_eq_of_eq_add m]

lemma Petal.mirror (B : Petal G M a i b) (inv : ∀ x, M (M x)=x) :
    Petal G M (rev a) (-i) (rev b) := by
  refine ⟨B.toFace.rev inv,?_⟩
  have z : (gate i).mirror=gate (-i) :=
    (by decide : ∀ k, (gate k).mirror=gate (-k)) i
  rw [← z]
  exact B.edge.mirror

lemma Bond.map (e : Bond a b p) (g : G ≃g G) : Bond (g ∘ a) (g ∘ b) p :=
  ⟨fun i h => congrArg g (e.eq i h),fun _ _ h => e.only _ _ (g.injective h)⟩

variable [Fintype V] [DecidableRel G.Adj] (S : Rules G M)
include S

lemma Petal.map (B : Petal G M a i b) (g : G ≃g G) :
    Petal G M (g ∘ a) i (g ∘ b) := ⟨B.toFace.map S g,B.edge.map g⟩

lemma Rigid.only (L : Rigid G M) (f : Face G M a)
    (B : Petal G M a i b) (C : Petal G M a i c) : b=c := by
  have v : b 0=c 0 := B.zero.trans C.zero.symm
  have u : b 1=c 1 := B.one.trans C.one.symm
  have h1 : b 19 ≠ a (pos i-1) := (B.edge.sym B.good.inj).privateLeft _
  have h2 : c 19 ≠ a (pos i-1) := (C.edge.sym C.good.inj).privateLeft _
  have k1 : b 2 ≠ a (pos i+1+1) := (B.edge.sym B.good.inj).privateRight _
  have k2 : c 2 ≠ a (pos i+1+1) := (C.edge.sym C.good.inj).privateRight _
  refine L _ _ B.toFace C.toFace ⟨v,u,?_,?_⟩
  · have q : G.Adj (a (pos i)) (b 19) := by rw [← B.zero];exact (B.good.step 19).symm
    have r : G.Adj (a (pos i)) (c 19) := by rw [← C.zero];exact (C.good.step 19).symm
    apply third S.hd (f.good.step (pos i)) (stepPrev f.good _) q r
      (f.good.inj.ne ((by decide : ∀ k : Pos, k+1≠k-1) _)) _ h1.symm _ h2.symm
    · rw [← B.one];exact B.good.inj.ne (by decide)
    · rw [← C.one];exact C.good.inj.ne (by decide)
  · have q : G.Adj (a (pos i+1)) (b 2) := by rw [← B.one];exact B.good.step 1
    have r : G.Adj (a (pos i+1)) (c 2) := by rw [← C.one];exact C.good.step 1
    apply third S.hd (f.good.step (pos i)).symm (f.good.step _) q r
      (f.good.inj.ne ((by decide : ∀ k : Pos, k≠k+1+1) _)) _ k1.symm _ k2.symm
    · rw [← B.zero];exact B.good.inj.ne (by decide)
    · rw [← C.zero];exact C.good.inj.ne (by decide)

lemma Rigid.transport (L : Rigid G M)
    (f : Face G M a) (B : Petal G M a i b) (C : Petal G M a j c)
    {x y z : Ring V} {u v : Slot}
    (g : Face G M x) (Y : Petal G M x u y) (Z : Petal G M x v z)
    (e : j-i=v-u) (h : Bond b c p) : Bond y z p := by
  let k := i-u
  obtain ⟨t,et⟩ := L.moves S (f.shift S k) g
  have byT := (B.shift k).map S t
  have czT := (C.shift k).map S t
  rw [et,show i-k=u by unfold k;abel] at byT
  rw [et,show j-k=v by unfold k; rw [show j-(i-u)=j-i+u by abel,e,sub_add_cancel]] at czT
  have bh := h.map t
  rwa [L.only S g byT Y,L.only S g czT Z] at bh

lemma Rigid.reflect (L : Rigid G M)
    (f : Face G M a) (B : Petal G M a i b) (C : Petal G M a j c)
    (h : Bond b c p) : p=p.mirror.sym := by
  have u := h.mirror.sym (C.toFace.rev S.inv).good.inj
  have m := L.transport S (f.rev S.inv) (C.mirror S.inv) (B.mirror S.inv)
    f B C (by abel) u
  exact h.unique m C.good.inj

lemma Rigid.short (L : Rigid G M) (f : Face G M a) (g : Face G M b)
    (e : Bond a b p) : p.w.val ≤ 1 := by
  by_contra! h
  have lo : 6 ≤ p.size := by unfold Pin.size Pin.width; omega
  have pt (i : Pos) (lt : (i+2).val < 6) :
      atIndex a (pos (p.r+1)) i=atIndex b (pos (p.s+1)) i := by
    simpa only [atIndex,pos_add,show pos 1=2 from rfl,add_assoc,add_comm (2:Pos)]
      using e.eq (i+2) (lt.trans_le lo)
  have eq := L _ _ (f.shift S (p.r+1)) (g.shift S (p.s+1))
    ⟨pt 0 (by decide),pt 1 (by decide),pt 19 (by decide),pt 2 (by decide)⟩
  have hh := congrArg Set.range eq
  rw [Any.rot_range,Any.rot_range] at hh
  obtain ⟨i,u⟩ := (show a (19+pos p.r) ∈ Set.range b by rw [← hh];exact ⟨_,rfl⟩)
  exact e.privateLeft i u.symm

end Twenty.Twin
