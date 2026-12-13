import TwinPetal
import Any20Insert
/-!
# Opposite single contacts

Use the central arc from 1 to 10, go backwards from 0 to 11 on the
opposite face and return from 11 to 1 on the first one. The resulting
28-cycle still exposes the two interior matching edges at slots 1
and 2, to which we can add 18 edges apiece.
-/
open SimpleGraph
open Fin.NatCast
namespace Twenty.Twin
variable {V : Type} {G : SimpleGraph V} {M : V → V} {a b c d e : Ring V}

private def arc (a b c : Ring V) (i : ℕ) :=
  if i < 9 then a (i+1) else if i < 18 then c (9-i) else b (29-i)

private theorem petals (f : Face G M a) (B : Petal G M a 0 b) (C : Petal G M a 5 c)
    (h : Bond b c ⟨5,5,0⟩) :
    ∃ P : Any.Route G, P.n = 28 ∧ P.last = P.v 0 ∧
      P.edge (a 2) (a 3) ∧ P.edge (a 4) (a 5) ∧
      ∀ x, P.sees x → x ∈ Set.range a ∨ x ∈ Set.range b ∨ x ∈ Set.range c := by
  have end1 : b 1=a 1 := B.one
  have end2 : c 0=a 10 := C.zero
  have end3 : b 11=c 11 := h.eq 1 (by decide)
  have steps (i : ℕ) (hi : i < 28) : G.Adj (arc a b c i) (arc a b c (i+1)) := by
    unfold arc
    by_cases t : i < 8
    · rw [if_pos (by omega),if_pos (by omega),Nat.cast_succ]
      exact f.good.step _
    by_cases t' : i=8
    · subst i
      change G.Adj (a 9) (c 0)
      rw [end2]
      exact f.good.step 9
    by_cases u : i < 17
    · rw [if_neg (by omega),if_pos (by omega),if_neg (by omega),if_pos (by omega),
        Nat.cast_succ,show (9:Pos)-i=9-(i+1)+1 by abel]
      exact (C.good.step _).symm
    by_cases u' : i=17
    · subst i
      change G.Adj (c 12) (b 11)
      rw [end3]
      exact (C.good.step 11).symm
    rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),
      Nat.cast_succ,show (29:Pos)-i=29-(i+1)+1 by abel]
    exact (B.good.step _).symm
  have unique (i j : ℕ) (hi : i < 28) (hj : j < 28) (e : arc a b c i = arc a b c j) :
      i=j := by
    let I : Fin 28 := ⟨i,hi⟩
    let J : Fin 28 := ⟨j,hj⟩
    have cross1 (m : ℕ) (hm : m<9) (l : Pos) (e : a (m+1)=c l) : False :=
      (by decide : ∀ u : Fin 28, u.val<9 → ¬(↑u.val+1-pos (gate 5).r).val < (gate 5).size)
        ⟨m,by omega⟩ hm (C.edge.only _ _ e)
    have cross2 (m : ℕ) (hm : 18 ≤ m) (hm' : m<28) (l : Pos) (e : b (29-m)=a l) : False :=
      (by decide : ∀ u : Fin 28, 18≤u.val → ¬((29:Pos)-u.val-pos (gate 0).sym.r).val < (gate 0).sym.size)
        ⟨m,hm'⟩ hm ((B.edge.sym B.good.inj).only _ _ e)
    have cross3 (m : ℕ) (hm : ¬m<9) (hm' : m<18) (l : Pos) (e : c (9-m)=b l) : False :=
      (by decide : ∀ u : Fin 28, ¬u.val<9 → u.val<18 →
        ¬((9:Pos)-u.val-pos (Pin.mk 5 5 0).sym.r).val < (Pin.mk 5 5 0).sym.size)
        ⟨m,by omega⟩ hm hm' ((h.sym C.good.inj).only _ _ e)
    unfold arc at e
    split at e <;> split at e
    · exact (by decide : ∀ u v : Fin 28, u.val<9 → v.val<9 →
        (↑u.val+1:Pos)=↑v.val+1 → u.val=v.val) I J (by assumption) (by assumption) (f.good.inj e)
    · split at e
      · exact (cross1 i (by assumption) _ e).elim
      · exact (cross2 j (by omega) hj _ e.symm).elim
    · split at e
      · exact (cross1 j (by assumption) _ e.symm).elim
      · split at e
        · exact (by decide : ∀ u v : Fin 28, u.val<18 → v.val<18 →
            (9:Pos)-u.val=9-v.val → u.val=v.val) I J (by assumption) (by assumption) (C.good.inj e)
        · exact (cross3 i (by assumption) (by assumption) _ e).elim
    · split at e
      · exact (cross2 i (by omega) hi _ e).elim
      · split at e
        · exact (cross3 j (by assumption) (by assumption) _ e.symm).elim
        · exact (by decide : ∀ u v : Fin 28, 18≤u.val → 18≤v.val →
            (29:Pos)-u.val=29-v.val → u.val=v.val) I J (by dsimp [I];omega)
              (by dsimp [J];omega) (B.good.inj e)
  refine ⟨⟨28,arc a b c,by decide,steps,unique⟩,rfl,?_,
    ⟨1,by exact (by decide : 1<28),.inl ⟨rfl,rfl⟩⟩,⟨3,by exact (by decide : 3<28),.inl ⟨rfl,rfl⟩⟩,?_⟩
  · change arc a b c 28 = arc a b c 0
    simpa [arc,show (29:Pos)-↑(28:ℕ) = 1 by decide] using end1
  rintro x ⟨i,_,rfl⟩
  change arc a b c i ∈ _ ∨ _ ∨ _
  simp only [arc]
  split
  · exact .inl ⟨_,rfl⟩
  · split
    · exact .inr (.inr ⟨_,rfl⟩)
    · exact .inr (.inl ⟨_,rfl⟩)

theorem close64 [Fintype V] [DecidableRel G.Adj] (_S : Rules G M)
    (f : Face G M a) (B : Petal G M a 0 b) (C : Petal G M a 5 c)
    (D : Petal G M a 1 d) (E : Petal G M a 2 e) (h : Bond b c ⟨5,5,0⟩)
    (bd : ¬Halo.Meets b d) (be : ¬Halo.Meets b e)
    (cd : ¬Halo.Meets c d) (ce : ¬Halo.Meets c e) (de : ¬Halo.Meets d e) :
    cycleGraph 64 ⊑ G := by
  obtain ⟨P,n,p,h1,h2,seen⟩ := petals f B C h
  have q : P.edge (d 0) (d 1) := by rw [D.zero,D.one];exact h1
  have r : P.edge (e 0) (e 1) := by rw [E.zero,E.one];exact h2
  obtain ⟨Q,m,u,s,t,-⟩ := P.attach p ⟨d,D.good⟩ q (by
    intro x hx xd
    rcases seen x hx with x0|x1|x2
    · exact D.only x x0 xd
    · exact (bd ⟨x,x1,xd⟩).elim
    · exact (cd ⟨x,x2,xd⟩).elim)
  have keep : ¬Any.Same (e 0) (e 1) (d 0) (d 1) := by
    rintro (⟨eq,-⟩|⟨eq,-⟩)
    · exact de ⟨e 0,⟨0,eq.symm⟩,⟨0,rfl⟩⟩
    · exact de ⟨e 0,⟨1,eq.symm⟩,⟨0,rfl⟩⟩
  obtain ⟨R,l,w,-⟩ := Q.attach u ⟨e,E.good⟩ (t _ _ r keep) (by
    intro x hx xe
    rcases s x hx with xP|xd
    · rcases seen x xP with x0|x1|x2
      · exact E.only x x0 xe
      · exact (be ⟨x,x1,xe⟩).elim
      · exact (ce ⟨x,x2,xe⟩).elim
    · exact (de ⟨x,xd,xe⟩).elim)
  have cyc := R.cycle w (by omega)
  rwa [show R.n=64 by omega] at cyc

end Twenty.Twin
#print axioms Twenty.Twin.close64
