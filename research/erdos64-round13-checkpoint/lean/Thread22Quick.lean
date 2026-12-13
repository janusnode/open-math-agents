import Thread22Output
open Fin.NatCast
namespace TwentyTwo.Thread

def nthR (m b i : ℕ) := b.testBit (if m%2=0 then (22-i%22)%22 else i%22)

lemma right_read (m b : ℕ) (i : Pos) : letter (rightCode m b) i = nthR m b i.val := by
  unfold rightCode nthR
  rw [Nat.mod_eq_of_lt i.isLt]
  split
  · rw [reindex,pack_at]
    change letter b (1-i-1)=_
    rw [show 1-i-1= -i by abel]
    have e := (by decide : ∀ j : Pos, (-j).val=(22-j.val)%22) i
    rw [letter,e]
  · rfl

lemma left_read (a : ℕ) (i : Pos) : letter (leftCode a) i = a.testBit ((i.val+2)%22) := by
  rw [leftCode,reindex,pack_at]
  rfl

def quick (C : Corner) (m : ℕ) (a b : Word) :=
  let q := fun i : ℕ => nthR m b (i+C.y)
  let p := fun i : ℕ => a.testBit
    ((if C.u then i+C.x+2 else C.t+23+C.x-i) % 22)
  ((List.range C.t).all fun i => q i == p i) &&
  (q 0 || (q 21 != p 21)) &&
  (q (C.t-1) || (q C.t != p C.t))

lemma upper {C : Corner} (o : C.okay) : C.t < 22 := by unfold Corner.okay at o;omega

lemma quick_eq {C : Corner} (o : C.okay) (m a b : ℕ) :
    C.compatible m a b=quick C m a b := by
  have t := upper o
  have r (i : Pos) : letter (reindex (rightCode m b) ↑C.y true) i=nthR m b (i.val+C.y) := by
    rw [reindex,pack_at]
    change letter (rightCode m b) (i+↑C.y)=_
    rw [right_read,nthR,nthR,Fin.val_add,Fin.val_natCast]
    simp [Nat.add_mod]
  let w := reindex (leftCode a) ↑C.x true
  have l (i : Pos) : letter (if C.u then w else reindex w ↑C.t false) i =
      a.testBit ((if C.u then i.val+C.x+2 else C.t+23+C.x-i.val)%22) := by
    have k (j : Pos) : letter w j=a.testBit ((j.val+C.x+2)%22) := by
      rw [show w=reindex (leftCode a) ↑C.x true from rfl,reindex,pack_at]
      change letter (leftCode a) (j+↑C.x)=_
      rw [left_read,Fin.val_add,Fin.val_natCast]
      congr 1
      omega
    split
    · exact k i
    rw [reindex,pack_at]
    change letter w (↑C.t-i-1)=_
    rw [k,Fin.val_sub,Fin.val_sub,Fin.val_natCast,show (1:Pos).val=1 by rfl]
    congr 1
    omega
  have t0 : ((↑C.t:Pos)-1).val=C.t-1 := by
    have := o.1
    rw [Fin.val_sub,Fin.val_natCast,show (1:Pos).val=1 by rfl];omega
  have t1 : (↑C.t:Pos).val=C.t := Nat.mod_eq_of_lt t
  unfold w at l
  unfold Corner.compatible
  simp only [sync,quick,r,l,t0,t1,show (0:Pos).val=0 by rfl,show (21:Pos).val=21 by rfl]
  congr 2
  apply Bool.eq_iff_iff.mpr
  rw [List.all_eq_true,List.all_eq_true]
  constructor <;> intro h i hi <;>
    simpa only [Fin.val_natCast,Nat.mod_eq_of_lt ((List.mem_range.mp hi).trans t)] using h i hi

def rapid (m : ℕ) (C : Corner) (a b mid : Word) (d e : Bool) (i : ℕ) :=
  let n := headLen C d
  if i < n then a.testBit ((if d then C.t+i+C.x+2 else C.x+23-i)%22)
  else if i < n+m then mid.testBit (i-n)
  else if i < n+m+extra m e then b.testBit 0
  else let k := i-(n+m+extra m e)
       nthR m b (if e then 1+k else 21-k)

lemma rapid_eq (m : ℕ) (C : Corner) (a b mid : Word) (d e : Bool) :
    output m C a b mid d e = encode (rapid m C a b mid d e) 22 := by
  have h (i : ℕ) (hi : i<22) :
      letters m C a b mid d e i = rapid m C a b mid d e i := by
    simp only [letters,rapid]
    split
    · rw [left_read,leftIdx]
      split
      · rw [Fin.val_add,Fin.val_add,Fin.val_natCast,Fin.val_natCast,Fin.val_natCast]
        congr 1;omega
      · rw [show -(↑(i+1:ℕ):Pos)+↑C.x=↑C.x-↑(i+1:ℕ) by abel,Fin.val_sub,Fin.val_natCast,
          Fin.val_natCast]
        congr 1;omega
    split
    · rfl
    split
    · rfl
    rw [right_read,rightIdx]
    let j := i-(headLen C d+m+extra m e)
    have lt : j<22 := by unfold j;omega
    split
    · rw [Fin.val_add,Fin.val_natCast,show (1:Pos).val=1 by rfl,nthR,nthR]
      simp [Nat.add_mod]
    · have e : (-(↑(j+1:ℕ):Pos)).val = 21-j := by
        rw [show -(↑(j+1:ℕ):Pos)=0-↑(j+1:ℕ) by abel,Fin.val_sub,Fin.val_natCast,Fin.val_zero];omega
      exact congrArg (nthR m b) e
  apply Nat.eq_of_testBit_eq
  intro i
  rw [output,encode_at,encode_at]
  by_cases hi : i<22
  · rw [h i hi]
  · simp [hi]

end TwentyTwo.Thread
