import DartSweep22
import DartRotor22

/-!
# One-edge first returns

Use the first-return geometry without any matching hypotheses. When
two-edge completion is unique, every maximal overlap of two distinct
shortest cycles consists of just one edge.
-/
open SimpleGraph Function
open Fin.NatCast
namespace TwentyTwo.Single
open Thread
variable {V : Type} {G : SimpleGraph V} {M : V → V}
variable {T : ℕ → Choice} {avoid : Bool} {a : ℕ → Ring V} {w : ℕ → Word} {m : ℕ}
variable {P Q : Ring V} [Fintype V] [DecidableRel G.Adj]

lemma one_edge (U : Unique2 G) (hd : ∀ x, G.degree x=3)
    (p : Good G P) (q : Good G Q)
    (fp : P 0 ∉ Set.range Q ∧ P 1 ∉ Set.range Q)
    (fq : Q 0 ∉ Set.range P ∧ Q 1 ∉ Set.range P)
    (meeting : Zig.Meets Q P) :
    ∃ C : Thread.Corner, C.okay ∧ C.t=1 ∧ Closing P Q C := by
  obtain ⟨i,⟨j,e⟩,out⟩ := ZigRoute.first_entrance ⟨Q,q⟩ ⟨P,p⟩
    (fun sub => fq.1 (sub ⟨0,rfl⟩)) meeting
  change P j=Q i at e
  change Q (i-1) ∉ Set.range P at out
  let A := atIndex Q i
  let B := atIndex P j
  have g : Good G A := q.atIndex _
  have b : Good G B := p.atIndex _
  have x : A 0=B 0 := by simpa [A,B,atIndex] using e.symm
  have l (k : Pos) : A 21 ≠ B k := by
    intro hit
    apply out
    exact ⟨_,by simpa [A,B,atIndex,show (21:Pos)= -1 by decide,sub_eq_neg_add] using hit.symm⟩
  have aux {D : Ring V} (h : Good G D) (d : A 0=D 0) (v : A 1=D 1)
      (n : A 21≠D 21) : Direct A D 1 := by
    refine ⟨le_rfl,by decide,?_,n,fun y => n (congrFun (U _ _ g h d v y) 21)⟩
    intro k hk
    interval_cases k
    · exact d
    · exact v
  have choose : ∃ (r : Pos) (u : Bool), Direct A (orient (atIndex P r) 1 u) 1 := by
    have d1 : G.Adj (B 0) (A 1) := x ▸ g.step 0
    have d2 : G.Adj (B 0) (A 21) := x ▸ (g.step 21).symm
    rcases three hd (b.step 0) (b.step 21).symm d2 d1 (b.inj.ne (by decide))
      (l _).symm (l _).symm with r|r|r
    · exact ⟨j,true,aux b x r (l _)⟩
    · have ee : flip B = orient (atIndex P (j-1)) 1 false := by
        funext k
        simp [B,orient,flip,atIndex]
      exact ⟨j-1,false,ee ▸ aux b.flip x r (l _)⟩
    · exact (g.inj.ne (by decide : (1:Pos)≠21) r).elim
  obtain ⟨r,u,h⟩ := choose
  have boundsQ := free_bounds (k:=i) h.hi (by
    intro k hk
    have z : Q (↑k+i) ∈ Set.range P := by
      rw [← ZigRoute.rot_range P r,← orient_range (atIndex P r) 1 u]
      exact ⟨_,(h.eq _ hk).symm⟩
    exact ⟨fun e => fq.1 (e ▸ z),fun e => fq.2 (e ▸ z)⟩)
  have boundsP := free_bounds (k:=r) h.hi (by
    intro k hk
    have z : P (↑k+r) ∈ Set.range Q := by
      cases u
      · interval_cases k
        · exact ⟨_,h.eq 1 le_rfl⟩
        · exact ⟨_,h.eq 0 (by decide)⟩
      · exact ⟨_,h.eq _ hk⟩
    exact ⟨fun e => fp.1 (e ▸ z),fun e => fp.2 (e ▸ z)⟩)
  exact ⟨⟨r.val,i.val,1,u⟩,⟨h.lo,h.hi,(by decide : (1:ℕ)≠6),boundsP.1,boundsP.2,boundsQ⟩,
    rfl,by simpa [Closing,A] using h⟩

lemma one_return (U : Unique2 G) (hd : ∀ x, G.degree x=3) (hg : Girth G)
    (r : Return G M T avoid a w m) :
    ∃ C, C.okay ∧ C.t=1 ∧ Closing (left a) (right a m) C := by
  apply one_edge U hd r.left_good r.right_good
  · rw [right_range]
    exact ⟨fun h => (r.outside hg ⟨2,rfl⟩ h).1 ⟨1,(r.step 0).beginning.2⟩,
      fun h => (r.outside hg ⟨3,rfl⟩ h).1 ⟨0,(r.step 0).beginning.1⟩⟩
  · unfold left
    rw [ZigRoute.rot_range]
    have h : a (m+1) 0 ∉ Set.range (a 0) := fun t =>
      (r.outside hg t ⟨0,rfl⟩).2 ⟨3,(r.step m).beginning.1.symm⟩
    have k : a (m+1) 1 ∉ Set.range (a 0) := fun t =>
      (r.outside hg t ⟨1,rfl⟩).2 ⟨2,(r.step m).beginning.2.symm⟩
    unfold right turned
    split
    · exact ⟨h,k⟩
    · exact ⟨k,h⟩
  · unfold Zig.Meets left
    rw [right_range,ZigRoute.rot_range]
    exact r.hit

lemma opposite (U : Unique2 G) (hd : ∀ x, G.degree x=3) (hg : Girth G)
    (odd : ∀ m : ℕ, 1 ≤ m → ¬cycleGraph (2*m+1) ⊑ G) (no : ¬Zig.Power G)
    (r : Return G M T avoid a w m) : Step (atIndex (a 0) 11) (atIndex (a 9) 11) := by
  obtain ⟨C,o,t,h⟩ := one_return U hd hg r
  let L : Layout := ⟨m,C,r.pos,o⟩
  have H : ArrayRing G L (frame a C) := Return.array (L:=L) r h
  have k := H.clear hg odd no
  rcases big_cases (bounded r.pos o k) (all_cases r.pos o k) t with anti|⟨d,e,b⟩
  · simp only [Thread.Corner.antipode,Bool.and_eq_true,beq_iff_eq] at anti
    rcases C with ⟨x,y,t,v⟩
    obtain ⟨⟨⟨⟨rfl,rfl⟩,rfl⟩,rfl⟩,rfl⟩ := anti
    have u : atIndex (atIndex (a 0) 2) 11=atIndex (atIndex (a 0) 11) 2 := by
      funext i
      exact congrArg (a 0) (add_right_comm i 11 2)
    have v : atIndex (rev (a 9)) 11=rev (atIndex (a 9) 11) := by
      funext i
      exact congrArg (a 9) ((by decide : ∀ i : Pos, 1-(i+11)=1-i+11) i)
    unfold Step
    rw [← u,← v]
    exact Direct.symm h
  exact (no_big (L:=L) hg U r H b).elim

lemma Next.some_jump {f : Ring V → Bool} {F : Face G → Face G}
    (N : Next G f F) (U : Unique2 G) (hd : ∀ x, G.degree x=3) (hg : Girth G)
    (odd : ∀ m : ℕ, 1 ≤ m → ¬cycleGraph (2*m+1) ⊑ G) (no : ¬Zig.Power G)
    (A : Face G) : ∃ B, Jump F B := by
  have s : Stream G id (fun _ => ⟨0,0⟩) false (fun i => (F^[i] A).val) (fun _ => 0) := by
    refine ⟨fun i => (F^[i] A).property,?_,fun _ => .inl rfl,?_,by simp⟩
    · intro i j
      simp [Ports.Run.Mark,((F^[i] A).property.step j).ne.symm]
    · intro i
      rw [iterate_succ_apply']
      exact N.goes _
  obtain ⟨i,m,r⟩ := s.first
  have h := opposite U hd hg odd no r
  refine ⟨F^[i] A,?_⟩
  have e : F^[i+9] A=F^[9] (F^[i] A) := by rw [add_comm,iterate_add_apply]
  simp only [Nat.add_zero,e] at h
  exact h

end TwentyTwo.Single
#print axioms TwentyTwo.Single.Next.some_jump
