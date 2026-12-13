import TriChain22
import TriCases22
import Star22

open SimpleGraph
open Fin.NatCast
namespace TwentyTwo.Triple
open TwentyTwo.Star

variable {V : Type} {G : SimpleGraph V} {a b : Ring V}
  {f : Ring V → Bool} {k : Bool}

structure Periodic (G : SimpleGraph V) (f : Ring V → Bool) (k : Bool) : Prop
    extends Coloring G f k where
  two : ∀ {a : Ring V}, Good G a → ∀ i : I, bits f a (i+2) = bits f a i

lemma Scene.periodic [Fintype V] [DecidableRel G.Adj] (S : Scene G f k)
    (all : Excluded) (tr : No001) : Periodic G f k := by
  refine ⟨S.color,?_⟩
  intro a ga i
  have o : Occurs k (bits f a) := ⟨V,G,_,_,f,a,S,ga,rfl⟩
  simpa [rot] using ((o.rotated i).period all tr).symm

private lemma cast_step (n d : ℕ) (h : d ≤ n) : (n : I)=↑(n-d)+↑d := by
  rw [← Nat.cast_add, Nat.sub_add_cancel h]

lemma Periodic.unique (H : Periodic G f k) : Unique5 G := by
  intro a b ga gb e0 e1 e2 e3 e4 e5
  have ext := H.extendsAt ga gb (SimpleGraph.Iso.refl)
  have eqs (n : ℕ) : bits f a ↑n=bits f b ↑n := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases small : n < 2
      · interval_cases n
        · exact (ext 0 e0 e1 e2 e3).mpr e4
        · exact (ext 1 e1 e2 e3 e4).mpr e5
      rw [cast_step n 2 (by omega),show (↑(2:ℕ):I)=2 by decide,
        H.two ga,H.two gb]
      exact ih _ (by omega)
  have verts (n : ℕ) : a ↑n=b ↑n := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases small : n < 4
      · interval_cases n
        · exact e0
        · exact e1
        · exact e2
        · exact e3
      have hi (m : ℕ) (hm : m < 4) : a (↑m+↑(n-4))=b (↑m+↑(n-4)) := by
        rw [← Nat.cast_add]
        exact ih _ (by omega)
      rw [cast_step n 4 (by omega), add_comm]
      exact (ext ↑(n-4) (ih _ (by omega)) (hi 1 (by decide)) (hi 2 (by decide))
        (hi 3 (by decide))).mp (eqs _)
  funext i
  simpa using verts i.val

lemma Periodic.mixed (H : Periodic G f k) (nu : ¬Unique4 G) :
    ∃ a b, Good G a ∧ Good G b ∧ bits f a 0=bits f a 1 ∧
      bits f b 0=bits f a 0 ∧ bits f b 1≠bits f a 0 := by
  unfold Unique4 at nu
  push Not at nu
  obtain ⟨a,b,ga,gb,e0,e1,e2,e3,e4,ne⟩ := nu
  have e : bits f a 0=bits f b 0 := (H.extendsAt ga gb (SimpleGraph.Iso.refl) 0 e0 e1 e2 e3).mpr e4
  have h : bits f a 1≠bits f b 1 := fun x =>
    ne (H.unique a b ga gb e0 e1 e2 e3 e4
      ((H.extendsAt ga gb (SimpleGraph.Iso.refl) 1 e1 e2 e3 e4).mp x))
  by_cases u : bits f a 0=bits f a 1
  · exact ⟨a,b,ga,gb,u,e.symm,fun p => h (u.symm.trans p.symm)⟩
  have v : bits f b 0=bits f b 1 :=
    (by decide : ∀ i j r s : Bool, i = j → i ≠ r → r ≠ s → j = s) _ _ _ _ e u h
  exact ⟨b,a,gb,ga,v,e,fun p => u (e.trans p.symm)⟩

lemma Periodic.flat (H : Periodic G f k) (ga : Good G a)
    (e : bits f a 0=bits f a 1) (i : I) : bits f a i=bits f a 0 := by
  have p (n : ℕ) : bits f a ↑n=bits f a 0 := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases small : n < 2
      · interval_cases n
        · rfl
        · exact e.symm
      rw [cast_step n 2 (by omega),show (↑(2:ℕ):I)=2 by decide, H.two ga]
      exact ih _ (by omega)
  simpa using p i.val

lemma Scene.fours [Fintype V] [DecidableRel G.Adj] (S : Scene G f k)
    (H : Periodic G f k) (nu : ¬Unique4 G) :
    ∃ a : Ring V, ∀ i, ∃ b, Petal G a i 4 b := by
  obtain ⟨a,b,ga,gb,s,t,u⟩ := H.mixed nu
  refine ⟨a,?_⟩
  intro i
  have hit : Hit (bits f (atIndex a i)) (bits f b) 4 := by
    rw [bits_rot]
    have x : bits f b 1=bits f b 21 := H.two gb 21
    exact ⟨by rw [rot,H.flat ga s,← x];exact u.symm,
      .inr ⟨(H.flat ga s _).trans t.symm,.inl ⟨rfl,by rw [rot,H.flat ga s];exact u.symm⟩⟩⟩
  obtain ⟨c,hc,_⟩ := S.hub (ga.atIndex i) gb hit
  refine ⟨c,ga,hc.gb,by decide,by decide,?_,?_,?_⟩
  · intro r hr
    simpa [atIndex,add_comm] using (hc.common S.tiny.hg (by decide) r hr).symm
  · simpa [atIndex,sub_eq_neg_add,show (-1:I)=21 by decide] using hc.before.symm
  · simpa [atIndex,add_comm,add_left_comm,add_assoc] using hc.after.symm

theorem sparse_two [Fintype V] [DecidableRel G.Adj] {c : Ring V} {i j : I} {d : ℕ}
    (S : Sparse G) (hd : ∀ x, G.degree x=3) (P : Petal G a i 4 b) (Q : Petal G a j 4 c)
    (gap : j=i+4+↑d) (lo : 0<d) (hi : d≤2) : ∀ v w, b v ≠ c w := by
  have path := P.a.span (i+4) lo
  have p : b 4=a (i+4) := P.common 4 le_rfl
  have q : c 0=a j := by simpa using Q.common 0 (Nat.zero_le _)
  rw [← gap,← p,← q] at path
  have h0 : a (i+4+1) ≠ b 3 := by
    rw [show b 3=a (i+3) from P.common 3 (by decide)]
    intro he
    have eq := P.a.inj he
    rw [add_assoc] at eq
    exact (show (4:I)+1≠3 by decide) (add_left_cancel eq)
  have h1 : a (j-1) ≠ c 1 := by
    rw [show c 1=a (j+1) from Q.common 1 (by decide)]
    intro he
    have eq := Q.a.inj he
    rw [sub_eq_add_neg] at eq
    exact (show (-1:I) ≠ 1 by decide) (add_left_cancel eq)
  have dis := S.apart hd (P.b.atIndex 4) Q.b path hi P.right.symm h0 h1 Q.left.symm
  intro v w e
  exact Set.disjoint_left.mp dis (show b v ∈ Set.range (atIndex b 4) from ⟨v-4,by simp [atIndex]⟩) ⟨w,e.symm⟩

end TwentyTwo.Triple
