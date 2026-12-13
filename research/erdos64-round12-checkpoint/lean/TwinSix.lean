import TwinFrame
import RamseySix
/-!
# Multiple completions of one frame force a 128-cycle

Mark two exterior neighbors at each matching slot. Choose them so that
their intersection is the five-edge path forced by the frame.
The resulting twenty faces have a triangle-free intersection graph.
The elementary Ramsey bound gives six disjoint ones.
-/
open SimpleGraph Function
open Fin.NatCast
namespace Twenty.Twin
open Halo
variable {V : Type} {G : SimpleGraph V} {M : V → V}
variable {a b c d : Ring V} {i : Slot}

lemma sixLeaves (f : Face G M a) (j : Fin 6 → Slot) (D : Fin 6 → Ring V)
    (h : ∀ u, Petal G M a (j u) (D u))
    (dis : ∀ u v, u≠v → ¬ Meets (D u) (D v)) : cycleGraph 128 ⊑ G := by
  let A : Any.Face G := ⟨_,f.good⟩
  let B (i : Fin 6) : Any.Face G := ⟨_,(h i).good⟩
  let F : ℕ → Any.Face G
    | 0 => A
    | n+1 => if t : n<6 then B ⟨n,t⟩ else A
  have atSucc (n : ℕ) (t : n<6) : F (n+1)=B ⟨n,t⟩ := by simp [F,t]
  apply Any.Tree.seven (f:=F)
  intro n hn
  let v : Fin 6 := ⟨n,hn⟩
  rw [atSucc _ hn]
  refine ⟨0,by omega,pos (j v),Or.inl ⟨(h v).zero.symm,(h v).one.symm⟩,?_⟩
  intro l hl x hx hx'
  cases l with
  | zero => exact ⟨rfl,(h v).only x hx hx'⟩
  | succ l =>
    rw [atSucc _ (by omega)] at hx
    exact (dis ⟨l,by omega⟩ v (by intro e; have eq : l=n := congrArg Fin.val e;omega) ⟨x,hx,hx'⟩).elim

variable [Fintype V] [DecidableRel G.Adj] (S : Rules G M)
include S

lemma fork_right (nr : ¬ Rigid G M) (f : Face G M a) :
    ∃ b c, Face G M b ∧ Face G M c ∧ Frame a b ∧ Frame a c ∧ b 4≠c 4 := by
  have v : ¬ ∀ b c, Face G M b → Face G M c → Frame b c → b 4=c 4 :=
    fun h => nr (rigid_of_step S h)
  push Not at v
  obtain ⟨b,c,h,k,e,u⟩ := v
  obtain ⟨g,z⟩ := h.align S f
  exact ⟨_,_,h.map S g,k.map S g,z.sym,z.sym.trans (e.map g),g.injective.ne u⟩

lemma fork (nr : ¬ Rigid G M) (f : Face G M a) :
    ∃ b c, Face G M b ∧ Face G M c ∧ Frame a b ∧ Frame a c ∧ b 4≠c 4 ∧ b 17≠c 17 := by
  obtain ⟨b,c,h,k,u,v,n⟩ := fork_right S nr f
  by_cases eq : b 17=c 17
  · obtain ⟨d,e,gd,ge,fd,fe,ne⟩ := fork_right S nr (f.rev S.inv)
    have rd : Frame a (rev d) := by simpa [show rev (rev a)=a by funext i;simp [rev]] using fd.rev
    have re : Frame a (rev e) := by simpa [show rev (rev a)=a by funext i;simp [rev]] using fe.rev
    have one : ∃ z, Face G M z ∧ Frame a z ∧ b 17≠z 17 := by
      by_cases hd : b 17=d 4
      · exact ⟨rev e,ge.rev S.inv,re,show b 17≠e 4 by rwa [hd]⟩
      · exact ⟨rev d,gd.rev S.inv,rd,hd⟩
    obtain ⟨z,oz,fz,q⟩ := one
    by_cases bz : b 4=z 4
    · exact ⟨c,z,k,oz,v,fz,by rw [← bz];exact n.symm,by rwa [← eq]⟩
    · exact ⟨b,z,h,oz,u,fz,bz,q⟩
  · exact ⟨b,c,h,k,u,v,n,eq⟩

lemma twin_pair (nr : ¬ Rigid G M) (f : Face G M a) (i : Slot) :
    ∃ b c, Petal G M a i b ∧ Petal G M a i c ∧ Bond b c sibling := by
  obtain ⟨d,gd⟩ := exterior S f i
  obtain ⟨b,c,h,k,u,v,n,e⟩ := fork S nr gd.toFace
  have w := u.sym.trans v
  have ext := w.more S h k
  refine ⟨b,c,u.transfer gd h f S.hg,v.transfer gd k f S.hg,strict h.good k.good S.hg ?_ e n⟩
  intro j hj
  change j.val < 6 at hj
  rcases (by decide : ∀ j : Pos, j.val < 6 →
    j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5) j hj with rfl|rfl|rfl|rfl|rfl|rfl
  · exact ext.2
  · exact w.left
  · exact w.zero
  · exact w.one
  · exact w.right
  · exact ext.1

lemma chooseTwins (nr : ¬ Rigid G M) (f : Face G M a) : ∃ D, Twins G M a D := by
  choose b c B C t using twin_pair S nr f
  let D (i : Pos) := if twinOf i then b (slotOf i) else c (slotOf i)
  refine ⟨D,fun i => ?_,?_⟩
  · unfold D
    split
    · exact B _
    · exact C _
  · intro i j h k
    have e := (by decide : ∀ i j : Pos, i≠j → slotOf i=slotOf j → twinOf i≠twinOf j) i j h k
    unfold D
    rw [k]
    cases v : twinOf i <;> cases w : twinOf j
    · exact (e (v.trans w.symm)).elim
    · exact (t _).sym (C _).good.inj
    · exact t _
    · exact (e (v.trans w.symm)).elim

theorem multiple (nr : ¬ Rigid G M) (f : Face G M a) : cycleGraph 128 ⊑ G := by
  obtain ⟨D,T⟩ := chooseTwins S nr f
  obtain ⟨u,_,sep⟩ := six (fun i j => Meets (D i) (D j)) (fun _ _ h => h.symm) (T.free S f)
  exact sixLeaves f (slotOf ∘ u) (D ∘ u) (fun _ => T.leaves _) sep

end Twenty.Twin
#print axioms Twenty.Twin.multiple
