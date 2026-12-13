import Thread22Words
open SimpleGraph Function
open Fin.NatCast
namespace TwentyTwo.Thread
open Ports.Run

variable {V : Type} {G : SimpleGraph V} {M : V → V}
variable {a b c : Ring V} {p q : Word}

def Step (a b : Ring V) := Direct (atIndex a 2) (rev b) 1

def Antipodal (a b : Ring V) := b 12=a 13 ∧ b 11=a 14

lemma Step.beginning (h : Step a b) : b 0=a 3 ∧ b 1=a 2 :=
  ⟨(h.eq 1 le_rfl).symm,(h.eq 0 (by decide)).symm⟩

lemma Step.only (h : Step a b) (hg : Girth G) (ga : Good G a) (gb : Good G b)
    {i j : Pos} (e : a i=b j) : (i=2 ∨ i=3) ∧ (j=0 ∨ j=1) := by
  have ht := Direct.only h hg (ga.atIndex 2) gb.rev (i:=i-2) (j:=1-j)
    (by simpa [atIndex,rev] using e)
  exact (by decide : ∀ i j : Pos, ((i-2).val≤1 ∧ i-2=1-j) →
    (i=2 ∨ i=3) ∧ (j=0 ∨ j=1)) i j ht

lemma opposite_unique (hg : Girth G) (a : Good G b) (d : Good G c)
    (h0 : b 0=c 0) (h1 : b 1=c 1) (he : b 11=c 11) (hf : b 12=c 12) : b=c := by
  have ten {u v : Ring V} (hu : Good G u) (hv : Good G v) (lo : u 0=v 0) (hi : u 10=v 10)
      (n : ℕ) (hn : n≤10) : u n=v n := by
    induction n with
    | zero => exact lo
    | succ n ih =>
      by_contra bad
      have ne : atIndex u ↑n 1 ≠ atIndex v ↑n 1 := by
        simpa [atIndex,Nat.cast_succ,add_comm] using bad
      let k : Pos := ⟨10-n,by omega⟩
      have kn : k.val = 10-n := rfl
      have kc : k+(↑n:Pos)=10 := by
        apply Fin.ext
        rw [Fin.val_add,kn,Fin.val_natCast,Nat.mod_eq_of_lt (by omega : n<22),
          Nat.sub_add_cancel (by omega : n≤10)]
        rfl
      exact (hu.atIndex ↑n).apart (hv.atIndex ↑n) hg
        (by simpa [atIndex] using ih (by omega)) ne k k (by omega) (by omega) (by omega)
        (by simpa [atIndex,kc] using hi)
  funext i
  rcases (by decide : ∀ j : Pos, (∃ k : Pos, k.val≤10 ∧ j=k+1) ∨
      (∃ k : Pos, k.val≤10 ∧ j=k+12)) i with ⟨k,lo,rfl⟩|⟨k,lo,rfl⟩
  · simpa [atIndex] using ten (a.atIndex 1) (d.atIndex 1) h1 he k.val lo
  · simpa [atIndex] using ten (a.atIndex 12) (d.atIndex 12) hf h0 k.val lo

lemma Step.unique {target : Ring V} (hg : Girth G) (u : Good G b) (v : Good G c)
    (x : Step a b) (y : Step a c) (z : Antipodal target b) (w : Antipodal target c) : b=c :=
  opposite_unique hg u v (x.beginning.1.trans y.beginning.1.symm)
    (x.beginning.2.trans y.beginning.2.symm) (z.2.trans w.2.symm) (z.1.trans w.1.symm)

variable [Fintype V] [DecidableRel G.Adj] (S : Setting G M)
include S

lemma follow_N (fa : Glyph M a p) (fb : Glyph M b q) (h : follows p q)
    (n : ¬ Mark M b 0) (s : b 0=a 3) (t : b 1=a 2) : Step a b := by
  have x := (fb 0).not.mp n
  change ¬ q.testBit 0 at x
  simp only [follows,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,bne_iff_ne] at h
  obtain ⟨l,r⟩ := h.2.resolve_left (fun z => x (h.1 ▸ z))
  refine ⟨le_rfl,by decide,?_,?_,?_⟩
  · intro i hi
    interval_cases i
    · exact t.symm
    · exact s.symm
  · intro bad
    change a 1=b 2 at bad
    apply l
    apply Bool.eq_iff_iff.mpr
    change letter p 1 ↔ letter q 1
    rw [← fa.edge,← fb.edge]
    change (a 2=M (a 1)) ↔ (b 2=M (b 1))
    rw [bad,t]
    exact ⟨S.flip_match,S.flip_match⟩
  · intro bad
    change a 4=b 21 at bad
    apply r
    apply Bool.eq_iff_iff.mpr
    change letter p 3 ↔ letter q 21
    rw [← fa.edge,← fb.edge]
    change (a 4=M (a 3)) ↔ (b 0=M (b 21))
    rw [bad,s]
    exact ⟨S.flip_match,S.flip_match⟩

lemma put_next (ga : Good G a) (fa : Glyph M a p) (live : Live G M q) (h : follows p q) :
    ∃ b, Good G b ∧ Glyph M b q ∧ Step a b := by
  obtain ⟨b,gb,fb⟩ := live
  have rel : Mark M a 2 ↔ Mark M b 0 := by
    rw [fa.edge,fb.edge]
    simp only [follows,Bool.and_eq_true,beq_iff_eq] at h
    exact Bool.eq_iff_iff.mp h.1
  by_cases ma : Mark M a 2
  · obtain ⟨g,hit⟩ := edge S (ga.atIndex 2) gb.rev ma (S.flip_match (rel.mp ma))
    refine ⟨g ∘ b,gb.map _,fb.map S _,le_rfl,by decide,?_,hit.before,hit.after⟩
    exact hit.common S.hg (by decide)
  have nb := rel.not.mp ma
  obtain ⟨g,s,t⟩ := S.nt (b 0) (b 1) (a 3) (a 2) (gb.step 0) nb
    (ga.step 2).symm (S.flip_non ma)
  exact ⟨g ∘ b,gb.map _,fb.map S _,follow_N S fa (fb.map S g) h
    ((match_map S g _).not.mpr nb) s t⟩

lemma tweak_left (g : Good G b) (h : Mark M b 21) :
    ∃ t : G ≃g G, t (b 0)=b 0 ∧ t (b 1)=b 1 ∧ t ∘ b≠b := by
  obtain ⟨t,_,s,n,k⟩ := startM S (g.atIndex 21) (g.atIndex 21) h h true
  exact ⟨t,s.symm,Eq.symm k,fun eq => n (congrFun eq 20).symm⟩

lemma tweak (g : Good G b) (h : Mark M b 21 ∨ Mark M b 1) :
    ∃ t : G ≃g G, t (b 0)=b 0 ∧ t (b 1)=b 1 ∧ t ∘ b≠b := by
  rcases h with h|h
  · exact tweak_left S g h
  obtain ⟨t,x,y,z⟩ := tweak_left S g.rev (S.flip_match h)
  exact ⟨t,y,x,fun eq => z (by funext i;exact congrFun eq (1-i))⟩

end TwentyTwo.Thread
