import M22Port
import G22Fixed
import LiftSound
/-!
# A transitive action on the two frames above each vertex

A frame selects one of the two nonmatching neighbors. A coupled action
determines a consistent way to transport this choice across every matching
edge. The reverse transport need not be the inverse. Its square either fixes
all frames or exchanges the two choices at every vertex.
-/
namespace TwentyTwo.Framed
open SimpleGraph Function Ports
variable {V : Type} {G : SimpleGraph V} {M : V → V}

structure Frame (G : SimpleGraph V) (M : V → V) where
  root : V
  tip : V
  edge : G.Adj root tip
  other : tip ≠ M root

namespace Frame
variable [Fintype V] [DecidableRel G.Adj]
variable (S : Action G M)

omit [Fintype V] [DecidableRel G.Adj] in
lemma ext {p q : Frame G M} (e : p.root=q.root) (h : p.tip=q.tip) : p=q := by
  cases p
  cases q
  congr

include S in
lemma onto : Surjective (root : Frame G M → V) := by
  intro x
  obtain ⟨f,inj,h⟩ := Ports.enumerate S.hd x
  by_cases e : f 0 = M x
  · exact ⟨⟨x,f 1,(h _).mpr ⟨1,rfl⟩,by rw [← e];exact inj.ne (by decide)⟩,rfl⟩
  exact ⟨⟨x,f 0,(h _).mpr ⟨0,rfl⟩,e⟩,rfl⟩

def via (g : G ≃g G) (p : Frame G M) : Frame G M :=
  ⟨g p.root,g p.tip,g.map_rel_iff.mpr p.edge,by rw [S.equiv];exact g.injective.ne p.other⟩

lemma reach (p q : Frame G M) : ∃ g : G ≃g G, via S g p = q := by
  obtain ⟨g,e,h⟩ := S.nt _ _ _ _ p.edge p.other q.edge q.other
  exact ⟨g,ext e h⟩

include S in
lemma exists_other (p : Frame G M) : ∃ q : Frame G M, q.root=p.root ∧ q.tip ≠ p.tip := by
  obtain ⟨u,h,a,b⟩ := fourth S.hd p.edge (S.ma _) p.other
  exact ⟨⟨_,u,h,b.symm⟩,rfl,a.symm⟩

noncomputable def rev (p : Frame G M) := (exists_other S p).choose
lemma rev_root (p : Frame G M) : (rev S p).root = p.root :=
  (exists_other S p).choose_spec.1
lemma rev_tip (p : Frame G M) : (rev S p).tip ≠ p.tip :=
  (exists_other S p).choose_spec.2
lemma rev_ne (p : Frame G M) : rev S p ≠ p := fun e => rev_tip S p (congrArg tip e)

lemma fiber {p q : Frame G M} (e : q.root=p.root) (n : q ≠ p) : q=rev S p := by
  have diff : p.tip ≠ q.tip := fun h => n (ext e h.symm)
  have a := q.edge
  have b := q.other
  have c := (rev S p).edge
  have d := (rev S p).other
  rw [e] at a b
  rw [rev_root] at c d
  exact ext (e.trans (rev_root S p).symm)
    (S.other p.edge p.other c d a b (rev_tip S p).symm diff)

lemma rev_rev (p : Frame G M) : rev S (rev S p) = p :=
  (fiber S (rev_root S p).symm (rev_ne S p).symm).symm

lemma via_rev (g : G ≃g G) (p : Frame G M) : via S g (rev S p) = rev S (via S g p) := by
  apply fiber S
  · exact congrArg g (rev_root S p)
  · exact fun h => rev_tip S p (g.injective (congrArg tip h))

def exchange (p : Frame G M) : Frame G M :=
  ⟨p.tip,p.root,p.edge.symm,S.flip_non p.other⟩

lemma exchange_twice (p : Frame G M) : exchange S (exchange S p) = p := rfl
lemma via_exchange (g : G ≃g G) (p : Frame G M) :
    via S g (exchange S p) = exchange S (via S g p) := rfl

lemma pin (C : Coupled G M) {p q : Frame G M} (e : q.root=M p.root)
    (g : G ≃g G) (h : via S g p=p) : via S g q=q := by
  have r : g p.root=p.root := congrArg root h
  have a := q.edge
  have b := q.other
  rw [e] at a b
  rw [S.inv] at b
  refine ext ?_ (C _ _ _ p.edge p.other a b g r (congrArg tip h))
  change g q.root=q.root
  rw [e,← S.equiv,r]

def Transfer (A : Frame G M → Frame G M) : Prop :=
  (∀ p, (A p).root=M p.root) ∧ ∀ (g : G ≃g G) p, via S g (A p) = A (via S g p)

lemma transfer (C : Coupled G M) (x : V) : ∃ A, Transfer S A := by
  obtain ⟨p,_⟩ := onto S x
  obtain ⟨q,e⟩ := onto S (M p.root)
  choose g h using reach S p
  let A : Frame G M → Frame G M := fun r => via S (g r) q
  have unique (r : Frame G M) (k : G ≃g G) (f : via S k p=r) : via S k q=A r := by
    have fixed : via S (k.trans (g r).symm) p=p := by
      have d := f.trans (h r).symm
      apply ext
      · change (g r).symm (k p.root) = p.root
        rw [show k p.root = g r p.root from congrArg root d];simp
      · change (g r).symm (k p.tip) = p.tip
        rw [show k p.tip = g r p.tip from congrArg tip d];simp
    have z := pin S C e _ fixed
    apply ext
    · exact (g r).symm_apply_eq.mp (congrArg root z)
    · exact (g r).symm_apply_eq.mp (congrArg tip z)
  refine ⟨A,?_,?_⟩
  · intro r
    change g r q.root=M r.root
    rw [e,← S.equiv,show g r p.root = r.root from congrArg root (h r)]
  · intro k r
    apply unique _ ((g r).trans k)
    exact congrArg (via S k) (h r)

variable {S} {A : Frame G M → Frame G M}

lemma Transfer.inj (T : Transfer S A) (C : Coupled G M) : Injective A := by
  intro p q eq
  obtain ⟨g,h⟩ := reach S p q
  have fix := (T.2 g p).trans ((congrArg A h).trans eq.symm)
  exact (pin S C (S.flip_match (T.1 p)) g fix).symm.trans h

lemma Transfer.rev (T : Transfer S A) (C : Coupled G M) (p : Frame G M) :
    A (Frame.rev S p) = Frame.rev S (A p) :=
  fiber S (by rw [T.1,T.1,rev_root]) (T.inj C |>.ne (rev_ne S p))

lemma Transfer.square (T : Transfer S A) (p : Frame G M) :
    ∃ t : Bool, ∀ q, A (A q) = swap (Frame.rev S) t q := by
  have e : (A (A p)).root = p.root := by rw [T.1,T.1,S.inv]
  obtain ⟨t,b⟩ : ∃ t : Bool, A (A p) = swap (Frame.rev S) t p := by
    by_cases h : A (A p)=p
    · exact ⟨false,h⟩
    exact ⟨true,fiber S e h⟩
  refine ⟨t,?_⟩
  intro q
  obtain ⟨g,rfl⟩ := reach S p q
  rw [← T.2,← T.2,b]
  cases t
  · rfl
  exact via_rev S g p

end Frame
end TwentyTwo.Framed
