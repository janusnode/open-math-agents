import CubicLift
import CubicPair
import TwentyTriCase
/-!
# Local coordinates for an arc-transitive cubic graph of girth twenty

For three-arc transitivity with unique completion, continuing around a
face lifts the cyclic order of the three incident edges. The third power
of this lift permutes a two-element set. Its sixth power is the identity,
so its fourth power is an order-three lift with the correct projection.
This avoids a choice of orientation around the vertex.
-/
open SimpleGraph Function
namespace Twenty
namespace Compass
open Dial
variable {V : Type} {G : SimpleGraph V}

private def marks (p : Phase) (a : Bar G) :=
  let b := if p.1 then a.L else a
  if p.2 then b.B else b

variable [Fintype V] [DecidableRel G.Adj]
private theorem makeTriple (hd : ∀ x, G.degree x=3) (S : Triples G) (r : Bar G → Bar G)
    (proj : ∀ a, (r a).f=a.f.rot) (cube : ∀ a, r (r (r a))=a)
    (hL : ∀ a, r a.L=(r (r a)).L) (hB : ∀ a, r a.B=(r a).B)
    (nat : ∀ a (g : G ≃g G), (r a).map g=r (a.map g)) : Result G .triple := by
  have M : Machine G .triple (fun a : Bar G => a.f.x) (fun a => a.f.y)
      r Bar.rev marks := by
    refine ⟨cube,fun _ => rfl,fun _ => rfl,?_,?_,?_,?_,?_,fun a => a.f.e,
      fun a => a.y.symm,?_,?_,?_⟩
    · rintro ⟨p,q⟩ ⟨s,t⟩ a
      cases p <;> cases q <;> cases s <;> cases t <;> rfl
    · rintro ⟨p,q⟩ a
      cases p <;> cases q <;> rfl
    · rintro ⟨p,q⟩ a
      cases p <;> cases q
      · rfl
      · exact hB a
      · exact hL a
      · change r a.L.B=(r (r a)).L.B
        rw [hB,hL]
    · intro a
      rw [proj]
      rfl
    · rintro ⟨p,q⟩ a
      cases p <;> cases q <;> rfl
    · intro a
      rw [proj]
      exact a.f.yp
    · intro a b e f
      rcases Fan.pair hd e.symm f.symm with z|z
      · rcases Bar.pair hd b a z with w|w
        · exact ⟨(false,false),trivial,w⟩
        · exact ⟨(false,true),trivial,w⟩
      · rcases Bar.pair hd b a.L z with w|w
        · exact ⟨(true,false),trivial,w⟩
        · exact ⟨(true,true),trivial,w⟩
    · intro a b
      obtain ⟨g,e⟩ := S a b
      refine ⟨fun q => q.map g,e,fun u => nat u g,fun _ => rfl,?_⟩
      rintro u ⟨p,q⟩
      cases p <;> cases q <;> rfl
  apply M.result hd
  intro x
  obtain ⟨f,rfl⟩ := fan_onto hd x
  obtain ⟨a,rfl⟩ := Bar.extend hd f
  exact ⟨a,rfl⟩

theorem tripleCase (hd : ∀ x, G.degree x=3) (S : Triples G) (U : Unique3 G)
    (ex : ∃ c, Good G c) : Result G .triple := by
  choose u hu using next_exists hd S ex
  have proj (a) : (u a).f=a.f.rot := (hu a).rot
  have nat (a) (g : G ≃g G) : (u a).map g=u (a.map g) :=
    Next.unique hd U ((hu a).map g) (hu _)
  have flip (a) : u (u a).L=a.L := Next.unique hd U (hu _) (hu a).flip
  have inj : Injective u := by
    intro a b e
    have q := flip a
    rw [e,flip] at q
    exact congrArg Bar.L q.symm
  have back (a) : u a.B=(u a).B := by
    have e : (u a.B).f=(u a).f := by rw [proj,proj];rfl
    rcases Bar.pair hd _ _ e with k|k
    · exact (a.b.pu (congrArg (fun b : Bar G => b.b.p) (inj k).symm)).elim
    · exact k
  have six (a) : u (u (u (u (u (u a)))))=a := by
    have e : (u (u (u a))).f=a.f := by simp only [proj];rfl
    rcases Bar.pair hd _ _ e with k|k
    · rw [k,k]
    · rw [k,back,back,back,k]
      rfl
  have other (a) : u a.L=(u (u (u (u (u a))))).L := by
    have e := flip (u (u (u (u (u a)))))
    rw [six] at e
    exact e
  let r (a) := u (u (u (u a)))
  apply makeTriple hd S r
  · intro a
    simp only [r,proj]
    rfl
  · intro a
    simp only [r,six]
  · intro a
    simp only [r,other,six]
  · intro a
    simp only [r,back]
  · intro a g
    simp only [r,nat]

end Compass

theorem arc_frame {V : Type} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    (hd : ∀ t, G.degree t=3) (hg : Girth G)
    (odd : ∀ m : ℕ, 1 ≤ m → ¬cycleGraph (2*m+1) ⊑ G) (ha : Arc G)
    (ex : ∃ c, Good G c) (h32 : ¬cycleGraph 32 ⊑ G) (h64 : ¬cycleGraph 64 ⊑ G) :
    ∃ (F : Type) (d : Dial.Mode) (π : F → V) (R T : Dial.Op F) (H : Dial.Phase → Dial.Op F),
      Dial.Frame G d π R T H ∧ Surjective π := by
  by_cases hp : Compass.Pairs G
  · by_cases ht : Compass.Triples G
    · have U : Unique3 G := Classical.byContradiction fun hn =>
        ((ht.tri hd).high hd hg odd hn).elim h32 h64
      obtain ⟨F,w⟩ := Compass.tripleCase hd ht U ex
      exact ⟨F,.triple,w⟩
    · obtain ⟨δ,F,w⟩ := Compass.pairCase hd hp ht
      exact ⟨F,Compass.pmode δ,w⟩
  · obtain ⟨F,w⟩ := Compass.dart hd ha hp
    exact ⟨F,.dart,w⟩

end Twenty
#print axioms Twenty.arc_frame
