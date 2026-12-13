import TwinCheck
/-!
# Classification of contacts when a frame has a unique completion

Reflect a pair of neighboring faces, translate it by the difference
between its two slots, and re-center whenever their bond has one slot.
The sole surviving contact joins diametrically opposite neighbors,
meeting at the diametrically opposite matching slots of both.
-/
open SimpleGraph Function
open Fin.NatCast
namespace Twenty.Twin
open Halo
variable {V : Type} {G : SimpleGraph V} {M : V → V}
variable {a b c d : Ring V} {p q : Pin} {i j : Slot}

lemma clearance (h : Bond b c p) (t : Bond c d p) (n : ¬ Meets b d) : space p p := by
  have l : p.width ≤ (p.r-p.s).val := by
    by_contra! l
    have e := h.eq (pos (p.r-p.s)) (by rw [pos_val];unfold Pin.size;omega)
    rw [← pos_add (p.r-p.s) p.s,sub_add_cancel,t.zero] at e
    exact n ⟨_,⟨_,e⟩,⟨_,rfl⟩⟩
  have r : p.width ≤ (p.s-p.r).val := by
    by_contra! r
    have e := t.eq (pos (p.s-p.r)) (by rw [pos_val];unfold Pin.size;omega)
    rw [← pos_add (p.s-p.r) p.r,sub_add_cancel,← h.zero] at e
    exact n ⟨_,⟨_,e⟩,⟨_,rfl⟩⟩
  exact ⟨l,(by decide : ∀ u v : Slot, ∀ w : Fin 5, w.val+1 ≤ (v-u).val →
    (u-v).val+(w.val+1) ≤ 10) _ _ _ r⟩

variable [Fintype V] [DecidableRel G.Adj] (S : Rules G M)
include S

lemma Rigid.recenter (L : Rigid G M) (f : Face G M a)
    (B : Petal G M a i b) (C : Petal G M a j c)
    (h : Bond b c p) (w : p.w=0) : j-i=p.s := by
  have X : Petal G M (atIndex a (pos i)) 0 b := by simpa using B.shift i
  have A : Petal G M b 0 (atIndex a (pos i)) :=
    ⟨f.shift S i,X.edge.sym B.good.inj⟩
  have U : Petal G M b p.r (atIndex c (pos p.s)) := by
    refine ⟨C.toFace.shift S p.s,?_⟩
    have u := h.shift 0 p.s
    have e : atIndex b (pos 0)=b := by funext k;simp [atIndex,show pos 0=0 from rfl]
    simpa [e,gate,w] using u
  have z := L.reflect S B.toFace A U (C.edge.shift i p.s)
  exact (by decide : ∀ u v : Slot,
    (⟨u,0-v,0⟩:Pin)=(⟨u,0-v,0⟩:Pin).mirror.sym → u=v) (j-i) p.s z

lemma Rigid.opposite (L : Rigid G M) (f : Face G M a)
    (B : Petal G M a i b) (C : Petal G M a j c) (ne : i≠j) (h : Bond b c p) :
    j-i=5 ∧ p=⟨5,5,0⟩ := by
  obtain ⟨d,D⟩ := exterior S f ((j-i)+j)
  have t := L.transport S f B C f C D (by abel) h
  refine remaining _ p (B.candidates S f C ne h)
    (L.short S B.toFace C.toFace h) (L.reflect S f B C h) ?_ ?_ (L.recenter S f B C h) ?_
  · intro e
    have eq := (by decide : ∀ i j : Slot, j-i+(j-i)=0 → j-i=i-j) i j e
    exact (L.transport S f B C f C B eq h).unique (h.sym C.good.inj) B.good.inj
  · intro e
    have ik := (by decide : ∀ i j : Slot, j-i+(j-i)≠0 → i≠j-i+j) i j e
    have jk := (by decide : ∀ i j : Slot, i≠j → j≠j-i+j) i j ne
    exact clearance h t (fun v => excludeTriple S f B C D ne ik jk h.hit v t.hit)
  · have X : Petal G M (atIndex a (pos i)) 0 b := by simpa using B.shift i
    have Y := D.shift i
    rw [show j-i+j-i=j-i+(j-i) by abel] at Y
    exact quad S (f.shift S i) B.toFace C.toFace D.toFace X.edge h t (Y.edge.sym D.good.inj)

lemma Rigid.apart (L : Rigid G M) (f : Face G M a)
    (B : Petal G M a i b) (C : Petal G M a j c) (ne : i≠j) (n : j-i≠5) :
    ¬ Meets b c := by
  intro m
  obtain ⟨_,_,h⟩ := B.contact S f C ne m
  exact n (L.opposite S f B C ne h).1

end Twenty.Twin
#print axioms Twenty.Twin.Rigid.opposite
