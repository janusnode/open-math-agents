import TwinPetal
import TwinTests
/-!
# Triangle-free intersection graphs of exterior faces

At most two choices are marked at each slot. When both are marked
their intersection must be the interval of three slots centered on the
attachment. Reuse a triangle or a quadrangle through the central face
to exclude every three pairwise meeting choices.
-/
open SimpleGraph Function
open Fin.NatCast
namespace Twenty.Twin
open Halo
variable {V : Type} {G : SimpleGraph V} {M : V → V}
variable {a b c d : Ring V} {p q r : Pin} {i j k : Slot}

lemma consistent (gc : Injective c) (ab : Bond a b p) (ac : Bond a c q) (bc : Bond b c r) :
    coherent p q r := by
  intro h
  have w := ac.eq (pos (p.r-q.r))
    (by rw [pos_val];unfold Pin.size;omega)
  rw [← pos_add,sub_add_cancel,← pos_add,ab.zero] at w
  have l := bc.only _ _ w
  have m := bc.matchAt gc w
  rw [← pos_sub,pos_val] at l
  rw [← pos_sub,← pos_sub] at m
  exact ⟨by unfold Pin.size at l;omega, pos_inj m⟩

variable [Fintype V] [DecidableRel G.Adj] (S : Rules G M)
include S

lemma compatible_of (ga : Face G M a) (gb : Face G M b) (gc : Face G M c)
    (ab : Bond a b p) (ac : Bond a c q) (bc : Bond b c r) : compatible p q r := by
  have x := ga.good.inj
  have y := gb.good.inj
  have z := gc.good.inj
  have ba := ab.sym y
  have ca := ac.sym z
  have cb := bc.sym z
  exact ⟨consistent z ab ac bc,consistent y ac ab cb,
    consistent z ba bc ac,consistent x bc ba ca,
    consistent y ca cb ab,consistent x cb ca ba,tri S ga gb gc ab bc ca⟩

lemma excludeSibling (f : Face G M a) (B : Petal G M a i b)
    (C : Petal G M a i c) (D : Petal G M a j d) (ne : i ≠ j)
    (bc : Bond b c sibling) (bd : Meets b d) (cd : Meets c d) : False := by
  obtain ⟨q,hq,e⟩ := B.contact S f D ne bd
  obtain ⟨r,hr,t⟩ := C.contact S f D ne cd
  exact noSibling _ _ hq _ hr (compatible_of S B.toFace C.toFace D.toFace bc e t)

lemma excludeOrdered (f : Face G M a) (B : Petal G M a i b)
    (C : Petal G M a j c) (D : Petal G M a k d)
    (ij : i≠j) (ik : i≠k) (jk : j≠k) (lt : (j-i).val < (k-i).val)
    (bc : Meets b c) (bd : Meets b d) (cd : Meets c d) : False := by
  obtain ⟨p,hp,t⟩ := B.contact S f C ij bc
  obtain ⟨q,hq,u⟩ := B.contact S f D ik bd
  obtain ⟨r,hr,v⟩ := C.contact S f D jk cd
  have e : (k-i)-(j-i)=k-j := by abel
  rw [← e] at hr
  apply noThree _ _ lt p hp q hq r hr
  let F := f.shift S i
  have X : Petal G M (atIndex a (pos i)) 0 b := by simpa using B.shift i
  have Y := C.shift i
  have Z := D.shift i
  have w := Y.edge.sym C.good.inj
  have z := Z.edge.sym D.good.inj
  exact ⟨compatible_of S B.toFace C.toFace D.toFace t u v,
    quad S F B.toFace C.toFace D.toFace X.edge t v z,
    quad S F B.toFace D.toFace C.toFace X.edge u (v.sym D.good.inj) w,
    quad S F C.toFace B.toFace D.toFace Y.edge (t.sym C.good.inj) u z⟩

lemma excludeTriple (f : Face G M a) (B : Petal G M a i b)
    (C : Petal G M a j c) (D : Petal G M a k d)
    (ij : i≠j) (ik : i≠k) (jk : j≠k)
    (bc : Meets b c) (bd : Meets b d) (cd : Meets c d) : False := by
  rcases lt_or_gt_of_ne (show (j-i).val ≠ (k-i).val from
      fun h => jk (sub_left_inj.mp (Fin.ext h))) with l|l
  · exact excludeOrdered S f B C D ij ik jk l bc bd cd
  · exact excludeOrdered S f B D C ik ij jk.symm l bd bc cd.symm

omit S [Fintype V] [DecidableRel G.Adj] in
def slotOf (i : Pos) : Slot := ⟨i.val/2,by omega⟩

omit S [Fintype V] [DecidableRel G.Adj] in
def twinOf (i : Pos) : Bool := decide (i.val%2=1)

structure Twins (G : SimpleGraph V) (M : V → V) (a : Ring V) (D : Pos → Ring V) : Prop where
  leaves : ∀ i, Petal G M a (slotOf i) (D i)
  twins : ∀ i j, i≠j → slotOf i=slotOf j → Bond (D i) (D j) sibling

lemma Twins.free {D : Pos → Ring V} (f : Face G M a) (T : Twins G M a D)
    (i j k : Pos) (ij : i≠j) (ik : i≠k) (jk : j≠k) (e : Meets (D i) (D j))
    (h : Meets (D i) (D k)) (l : Meets (D j) (D k)) : False := by
  have ni : slotOf i ≠ slotOf j ∨ slotOf i ≠ slotOf k := by
    exact (by decide +kernel : ∀ u v w : Pos, u≠v → u≠w → v≠w →
      slotOf u ≠ slotOf v ∨ slotOf u ≠ slotOf w) i j k ij ik jk
  by_cases p : slotOf i=slotOf j
  · exact excludeSibling S f (T.leaves i) (p.symm ▸ T.leaves j) (T.leaves k)
      (ni.resolve_left (not_not.mpr p)) (T.twins i j ij p) h l
  by_cases q : slotOf i=slotOf k
  · exact excludeSibling S f (T.leaves i) (q.symm ▸ T.leaves k) (T.leaves j)
      p (T.twins i k ik q) e l.symm
  by_cases r : slotOf j=slotOf k
  · exact excludeSibling S f (T.leaves j) (r.symm ▸ T.leaves k) (T.leaves i)
      (Ne.symm p) (T.twins j k jk r) e.symm h.symm
  exact excludeTriple S f (T.leaves i) (T.leaves j) (T.leaves k) p q r e h l

end Twenty.Twin
#print axioms Twenty.Twin.Twins.free
