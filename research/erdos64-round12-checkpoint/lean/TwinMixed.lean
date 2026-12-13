import TwinPiece
/-!
# Local mixed-cycle tests

Three or four consecutive aligned contacts supply a closed walk for
each choice of directions. Additional contacts are unrestricted.
At length 20 every direction must be the same.
-/
open SimpleGraph Function
open Fin.NatCast
namespace Twenty.Twin
variable {V : Type} {G : SimpleGraph V} {M : V → V}
variable {a b c d : Ring V} {p q r s : Pin}

def legal (n : ℕ) (x z : Bool) := 20 ≤ n ∧ n ≠ 32 ∧ (n=20 → z=x)
instance (n : ℕ) (x z : Bool) : Decidable (legal n x z) := by unfold legal;infer_instance

def Tri (p q r : Pin) :=
  space r p → space p q → space q r → ∀ x y z : Bool,
    let n := cost r p x y + cost p q y z + cost q r z x
    legal n x z ∧ legal n y x

def Quad (p q r s : Pin) :=
  space s p → space p q → space q r → space r s → ∀ x y z w : Bool,
    let n := cost s p x y + cost p q y z + cost q r z w + cost r s w x
    legal n x w ∧ legal n y x ∧ legal n z y

instance (p q r : Pin) : Decidable (Tri p q r) := by unfold Tri;infer_instance
instance (p q r s : Pin) : Decidable (Quad p q r s) := by unfold Quad;infer_instance

variable [Fintype V] [DecidableRel G.Adj] (S : Rules G M)
include S

private lemma triOne (ga : Face G M a) (gb : Face G M b) (gc : Face G M c)
    (ab : Bond a b p) (bc : Bond b c q) (ca : Bond c a r)
    (A : space r p) (B : space p q) (C : space q r) (x y z : Bool) :
    legal (cost r p x y + cost p q y z + cost q r z x) x z := by
  let P := piece ga A x y
  let Q := piece gb B y z
  let R := piece gc C z x
  have pq : P.Fits Q := fits ga gb A B ab _ _ _
  have qr : Q.Fits R := fits gb gc B C bc _ _ _
  have rp : R.Fits P := fits gc ga C A ca _ _ _
  obtain ⟨T,nT,fT,oT,pT,bT⟩ := P.join Q pq
  have tr : T.Fits R := ⟨by rw [bT,qr.meet],by rw [pT];exact qr.ne⟩
  obtain ⟨U,nU,fU,oU,pU,bU⟩ := T.join R tr
  have cl : U.Fits U := ⟨by rw [bU,fU,fT,rp.meet],by rw [pU,oU,oT];exact rp.ne⟩
  have low : 3 ≤ U.n := by have := P.big; have := Q.big; have := R.big; omega
  obtain ⟨lo,ne,fin⟩ := U.test S cl low (by rw [oU,oT,fU,fT];exact firstN S ga A x y)
  change legal (P.n+Q.n+R.n) _ _
  rw [← nT,← nU]
  refine ⟨lo,ne,fun e => lastN S gc C z x ?_⟩
  change R.prev=M R.back
  simpa only [pU,bU] using fin e

lemma tri (ga : Face G M a) (gb : Face G M b) (gc : Face G M c)
    (ab : Bond a b p) (bc : Bond b c q) (ca : Bond c a r) : Tri p q r := by
  intro A B C x y z
  exact ⟨triOne S ga gb gc ab bc ca A B C x y z,
    by simpa only [add_comm,add_left_comm,add_assoc] using triOne S gb gc ga bc ca ab B C A y z x⟩

private lemma quadOne (ga : Face G M a) (gb : Face G M b) (gc : Face G M c) (gd : Face G M d)
    (ab : Bond a b p) (bc : Bond b c q) (cd : Bond c d r) (da : Bond d a s)
    (A : space s p) (B : space p q) (C : space q r) (D : space r s) (x y z w : Bool) :
    legal (cost s p x y + cost p q y z + cost q r z w + cost r s w x) x w := by
  let P := piece ga A x y
  let Q := piece gb B y z
  let R := piece gc C z w
  let T := piece gd D w x
  have pq : P.Fits Q := fits ga gb A B ab _ _ _
  have qr : Q.Fits R := fits gb gc B C bc _ _ _
  have rt : R.Fits T := fits gc gd C D cd _ _ _
  have tp : T.Fits P := fits gd ga D A da _ _ _
  obtain ⟨U,nU,fU,oU,pU,bU⟩ := P.join Q pq
  obtain ⟨W,nW,fW,oW,pW,bW⟩ := R.join T rt
  have uw : U.Fits W := ⟨by rw [bU,fW,qr.meet],by rw [pU,oW];exact qr.ne⟩
  obtain ⟨Y,nY,fY,oY,pY,bY⟩ := U.join W uw
  have cl : Y.Fits Y := ⟨by rw [bY,bW,fY,fU,tp.meet],by rw [pY,pW,oY,oU];exact tp.ne⟩
  have low : 3 ≤ Y.n := by have := P.big; have := Q.big; have := W.big; omega
  obtain ⟨lo,ne,fin⟩ := Y.test S cl low (by rw [oY,oU,fY,fU];exact firstN S ga A x y)
  change legal (P.n+Q.n+R.n+T.n) _ _
  rw [add_assoc _ R.n T.n,← nU,← nW,← nY]
  refine ⟨lo,ne,fun h => lastN S gd D w x ?_⟩
  change T.prev=M T.back
  simpa only [pY,pW,bY,bW] using fin h

lemma quad (ga : Face G M a) (gb : Face G M b) (gc : Face G M c) (gd : Face G M d)
    (ab : Bond a b p) (bc : Bond b c q) (cd : Bond c d r) (da : Bond d a s) :
    Quad p q r s := by
  intro A B C D x y z w
  refine ⟨quadOne S ga gb gc gd ab bc cd da A B C D x y z w,?_,?_⟩
  · simpa only [add_comm,add_left_comm,add_assoc] using
      quadOne S gb gc gd ga bc cd da ab B C D A y z w x
  · simpa only [add_comm,add_left_comm,add_assoc] using
      quadOne S gc gd ga gb cd da ab bc C D A B z w x y

end Twenty.Twin
#print axioms Twenty.Twin.quad
