import Thread22Output
open SimpleGraph Function Finset
open Fin.NatCast
namespace TwentyTwo.Thread
open ZigRoute
open Zig (evenDir toll)
open Ports.Run
variable {V : Type} {G : SimpleGraph V} {M : V → V}
variable {L : Layout} {f : ℕ → Ring V} {w : ℕ → Word}

def Color (M : V → V) (P : Route G) (j : ℕ) := P.v (j+1)=M (P.v j)

def Arc.markIdx (A : Arc) (j : ℕ) := if A.d then A.idx j else A.idx (j+1)

lemma Arc.mark {a : Ring V} (inv : ∀ x, M (M x)=x)
    (A : Arc) (g : Good G a) (j : ℕ) :
    Color M (A.route g) j ↔ Mark M a (A.markIdx j) := by
  change a (A.idx (j+1)) = M (a (A.idx j)) ↔ _
  unfold markIdx Mark
  rw [A.next]
  split
  · rfl
  rw [sub_add_cancel]
  exact ⟨fun h => by rw [h,inv],fun h => by rw [h,inv]⟩

structure Ink (M : V → V) (L : Layout) (f : ℕ → Ring V) (w : ℕ → Word) : Prop where
  start : Glyph M (f 0) (reindex (leftCode (w 0)) ↑L.C.x true)
  mid : ∀ i, 1 ≤ i → i ≤ L.m →
    (Mark M (f i) (if evenDir true i then 1 else 21) ↔ (w i).testBit 1)
  endEdge : Mark M (f L.m) (if evenDir true L.m then 2 else 20) ↔
    (w (L.m+1)).testBit 0
  last : Glyph M (f (L.m+1)) (rightCode L.m (w (L.m+1)))

structure Painted (G : SimpleGraph V) (M : V → V) (L : Layout)
    (f : ℕ → Ring V) (w : ℕ → Word) : Prop extends ArrayRing G L f, Ink M L f w

namespace Painted
variable (H : Painted G M L f w) (d e : Bool) {P : Route G}
  (inv : ∀ x, M (M x)=x)
  (pieces : Indexed P (H.path (L.choices d e)) (L.m+1))
include pieces inv

lemma at_piece {i j : ℕ} (hi : i≤L.m+1) (hj : j < (L.piece d e i).len) :
    Color M P (L.offset d e i+j) ↔ Mark M (f i) ((L.piece d e i).markIdx j) := by
  have a : P.v (L.offset d e i+j)=(H.path (L.choices d e) i).v j :=
    (pieces i hi j hj.le).2
  have b : P.v (L.offset d e i+(j+1))=(H.path (L.choices d e) i).v (j+1) :=
    (pieces i hi (j+1) hj).2
  rw [← Arc.mark inv (L.piece d e i) (H.face i) j,Color,add_assoc,b,a]
  rfl

lemma front {j : ℕ} (hj : j < headLen L.C d) :
    Color M P j ↔ letter (leftCode (w 0)) (leftIdx L.C d j) := by
  have a := H.at_piece d e inv pieces (i:=0) (j:=j) (by omega) (by rwa [L.head])
  rw [L.offset_zero,zero_add] at a
  rw [a,H.start.edge,reindex,pack_at]
  cases d <;> simp [Layout.piece,Layout.form,Arc.markIdx,Arc.idx,Arc.src,tip,
    Layout.width,Layout.choices,leftIdx]

lemma body {j : ℕ} (hj : j<L.m) :
    Color M P (headLen L.C d + j) ↔ (Middle w L.m).testBit j := by
  have a := H.at_piece d e inv pieces (i:=j+1) (j:=0) (by omega) (L.piece d e _).bounds.1
  rw [L.offset_mid d e j hj,add_zero] at a
  have z : (L.piece d e (j+1)).markIdx 0 = if evenDir true (j+1) then 1 else 21 := by
    simp only [Layout.piece,Layout.form,Arc.markIdx,Arc.idx,Arc.src,tip,
      Layout.width,L.hi d e (by omega : 0 < j+1) hj,if_neg (Nat.succ_ne_zero j)]
    cases evenDir true (j+1) <;> rfl
  rw [a,z,H.mid (j+1) (by omega) hj,Middle,encode_at]
  simp [hj]

lemma seam (hej : extra L.m e=1) :
    Color M P (headLen L.C d+L.m) ↔ (w (L.m+1)).testBit 0 := by
  have m := L.hm
  have a := H.at_piece d e inv pieces (i:=L.m) (j:=1) (by omega)
    (by rw [L.body _ _ m le_rfl,if_pos rfl,hej];omega)
  have o := L.offset_mid d e (L.m-1) (by omega)
  rw [Nat.sub_add_cancel m] at o
  rw [o,add_assoc,Nat.sub_add_cancel m] at a
  have z : (L.piece d e L.m).markIdx 1 = if evenDir true L.m then 2 else 20 := by
    simp only [Layout.piece,Layout.form,Arc.markIdx,Arc.idx,Arc.src,tip,
      Layout.width,L.hi d e m le_rfl,if_neg m.ne']
    cases evenDir true L.m <;> rfl
  rw [a,z,H.endEdge]

lemma tail {j : ℕ} (hj : j < (L.piece d e (L.m+1)).len) :
    Color M P (headLen L.C d+L.m+extra L.m e+j) ↔
      letter (rightCode L.m (w (L.m+1))) (rightIdx e j) := by
  have a := H.at_piece d e inv pieces le_rfl hj
  rw [L.offset_last] at a
  rw [a,H.last.edge]
  cases e <;> simp [Layout.piece,Layout.form,Arc.markIdx,Arc.idx,Arc.src,tip,
    Layout.width,Layout.choices,rightIdx]

lemma color {i : ℕ} (hi : i < L.total (L.choices d e)) :
    Color M P i ↔ letters L.m L.C (w 0) (w (L.m+1)) (Middle w L.m) d e i := by
  simp only [letters]
  split
  · exact H.front d e inv pieces (by assumption)
  split
  · have b := H.body d e inv pieces (j:=i-headLen L.C d) (by omega)
    rwa [Nat.add_sub_of_le (by omega : headLen L.C d ≤ i)] at b
  split
  · have h : extra L.m e ≤ 1 := by unfold extra toll;split <;> omega
    have s := H.seam d e inv pieces (by omega)
    rwa [show i=headLen L.C d+L.m by omega]
  change i < L.offset d e (L.m+1+1) at hi
  rw [L.offset_succ,L.offset_last] at hi
  have a := H.tail d e inv pieces (j:=i-(headLen L.C d+L.m+extra L.m e)) (by omega)
  rwa [Nat.add_sub_of_le (by omega : headLen L.C d+L.m+extra L.m e ≤ i)] at a

include H
omit pieces in
lemma transfer (hg : Girth G) : ruled G M L.m L.C (w 0) (w (L.m+1)) (Middle w L.m) := by
  intro d e short
  obtain ⟨P,hn,close,t⟩ := H.assembled (L.choices d e) hg
  have hp : P.n=22 := hn.trans ((L.short_len d e).trans short)
  refine ⟨_,good_wrap P close hp,?_⟩
  intro i
  have q := H.color d e inv t (i:=i.val) (by omega)
  have y : P.v (i+1).val=P.v (i.val+1) := by
    rw [Fin.val_add,show (1:Pos).val=1 by decide]
    by_cases u : i.val+1<22
    · rw [Nat.mod_eq_of_lt u]
    rw [show i.val+1=22 by omega,Nat.mod_self]
    exact (show P.v 22=P.v 0 by rwa [← hp]).symm
  change P.v (i+1).val=M (P.v i.val) ↔ _
  rw [y,output,encode_at]
  simpa [Color,i.isLt] using q

end Painted
end TwentyTwo.Thread
