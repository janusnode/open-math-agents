import GarlandList
import G20Tiling

/-!
# Two-stage collision reductions

We first shorten an alleged subloop by the original length-20 relation.
The resulting shorter relation is available as a second multiplier.
One branch also allows a twentyfold repeat of the same directed label.
This gives a partition into 20-cycles directly.
-/
namespace Twenty.Labels.Garland
open SimpleGraph
open Fin.NatCast
variable {V : Type} {G : SimpleGraph V} {d : Bool} {f : Letter → V → V}
variable {w : Word}

def extra (d : Bool) (w v : Word) (data : ℕ) : Word :=
  let k := data%16
  let z := data/16
  let u := run d w v k v z
  run d w u 16 u (z >>> (16*k))

theorem extraClosed (hi : Inverts d f) (h : Closed f w) {v : Word} (hv : Closed f v)
    (z : ℕ) : Closed f (extra d w v z) :=
  runClosed hi h (runClosed hi h hv _ hv _) _ (runClosed hi h hv _ hv _) _

def Row (d : Bool) (w : Word) (B : Book) (j : ℕ) : Prop :=
  let a := B.edge d w
  ∀ i : Fin 128, Distinct d a i.val (20+2*j) →
    let v := (a.rotate i.val).take (20+2*j)
    let q := extra d w v (B.read i.val j)
    bad d q = true ∨ (d=true ∧ q = avoiding true)

instance (d : Bool) (w : Word) (B : Book) (j : ℕ) : Decidable (Row d w B j) := by
  unfold Row Distinct
  infer_instance

def Extended (d : Bool) (w : Word) : Prop := ∃ B : Book,
    (B.edge d w).length = 128 ∧ Reduced d (B.edge d w) 128 ∧
    ∀ j : Fin 23, j.val ≠ 6 → Row d w B j.val

variable [Fintype V] [DecidableRel G.Adj]

theorem repeats (U : Uniform G true f) (x : V) (hg : Girth G) (hd : ∀ x, G.degree x=3)
    (h : Closed f (avoiding true)) : Tiling G := by
  obtain ⟨p,H⟩ := h.loop (n:=20) rfl x
  have step (i : Fin 20) : p (i+1) = f 1 (p i) := by
    have pick : ∀ j : Fin 20, atLetter (avoiding true) j.val = 1 := by decide
    rw [H.letter,pick i]
  have adj (i : Fin 20) : G.Adj (p i) (p (i+1)) := by rw [step]; exact U.adj _ _
  have nback (i : Fin 20) : p i ≠ p (i+2) := by
    intro e
    have t := U.inv 1 (p i)
    rw [← step] at t
    rw [show (2:Fin 20)=1+1 by decide,← add_assoc,step (i+1)] at e
    exact (by decide : back true 1 ≠ 1) (U.inj _ (t.trans e))
  have good : Good G p := ⟨shortRing hg p adj nback (by decide),adj⟩
  have face : Face G true f p (fun _ => 1) := ⟨U,good,fun i => (step i).symm⟩
  exact face.tiling rfl hd

theorem extended (U : Uniform G d f) (x : V) (hg : Girth G) (hd : ∀ x, G.degree x=3)
    (odd : ∀ m : ℕ, 1 ≤ m → ¬cycleGraph (2*m+1) ⊑ G)
    (no : ∀ k : ℕ, 2 ≤ k → ¬cycleGraph (2^k) ⊑ G)
    (h : Extended d w) (hw : Closed f w) : Tiling G := by
  by_contra nt
  obtain ⟨B,s,r,rows⟩ := h
  have h32 : ¬cycleGraph 32 ⊑ G := no 5 (by decide)
  have a : Closed f (B.edge d w) := runClosed U.inv hw hw _ hw _
  apply no 7 (by decide)
  change cycleGraph 128 ⊑ G
  apply U.certify x hg odd h32 a s r
  intro i k hk hk' he hn hdif hv
  let j : Fin 23 := ⟨(k-20)/2,by omega⟩
  have eq : k=20+2*j.val := by dsimp [j];omega
  rw [eq] at hdif hv
  have hz := extraClosed U.inv hw hv (B.read i.val j.val)
  rcases rows j (by omega) i hdif with badq|⟨rfl,eqv⟩
  · exact no_bad U.inj U.adj U.inv hg h32 x hz badq
  · rw [eqv] at hz
    exact nt (repeats U x hg hd hz)

end Twenty.Labels.Garland
#print axioms Twenty.Labels.Garland.extended
