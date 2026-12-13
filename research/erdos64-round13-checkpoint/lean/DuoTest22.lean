import DuoCompat22
import Tree22
open Fin.NatCast
namespace TwentyTwo.Double
open TwentyTwo.Word (Fits readBit avail)
variable {k : Bool} {w v : W} {s t : List Bool}

def clash (s t : List Bool) (i j : ℕ) (b : Bool) : Bool :=
  if b then
    avail s (i+10) && avail t (j+10) &&
    (List.range 10).all (fun r => readBit s (i+r) == readBit t (j+r)) &&
    !(readBit s (i+10) == readBit t (j+10))
  else
    avail s (i+5) && avail t (j+5) &&
    (readBit s (i+1) == readBit t (j+1)) && (readBit s (i+2) == readBit t (j+2)) &&
    (readBit s (i+3) == readBit t (j+3)) &&
    (readBit s (i+4) == readBit t (j+4)) &&
    !(readBit s i == readBit t j) && !(readBit s (i+5) == readBit t (j+5))

lemma Compatible.no_clash (c : Compatible w v) (h : Fits s w) (g : Fits t v)
    (i j : ℕ) (b : Bool) (hc : clash s t i j b) : False := by
  cases b <;> simp only [clash,Bool.false_eq_true,if_false,if_true,Bool.and_eq_true,
    beq_iff_eq,Bool.not_eq_true',beq_eq_false_iff_ne,List.all_eq_true,List.mem_range] at hc
  · obtain ⟨⟨⟨⟨⟨⟨⟨u,a⟩,e⟩,f⟩,p⟩,q⟩,l⟩,r⟩ := hc
    rw [h.get u (by omega),g.get a (by omega),Nat.cast_add,Nat.cast_add,Nat.cast_one] at e
    rw [h.get u (by omega),g.get a (by omega),Nat.cast_add,Nat.cast_add,Nat.cast_ofNat] at f
    rw [h.get u (by omega),g.get a (by omega),Nat.cast_add,Nat.cast_add,Nat.cast_ofNat] at p
    rw [h.get u (by omega),g.get a (by omega),Nat.cast_add,Nat.cast_add,Nat.cast_ofNat] at q
    rw [h.get u (by omega),g.get a (by omega)] at l
    rw [h.get u (by omega),g.get a (by omega),Nat.cast_add,Nat.cast_add,Nat.cast_ofNat] at r
    exact r ((c.mid _ _ e f p q).resolve_left l)
  · obtain ⟨⟨⟨u,a⟩,e⟩,r⟩ := hc
    rw [h.get u (by omega),g.get a (by omega),Nat.cast_add,Nat.cast_add,Nat.cast_ofNat] at r
    apply r
    apply c.long
    intro j hj
    specialize e j hj
    rwa [h.get u (by omega),g.get a (by omega),Nat.cast_add,Nat.cast_add] at e

abbrev Test := List Bool → ℕ → Bool

def tree (E : Test) : ℕ → List Bool → ℕ → Bool
  | 0, _, _ => false
  | n+1, s, q =>
    if q%4 = 1 then
      let m := q/4%65536
      tree E n (s++[false]) ((q >>> 18) % (2^m)) &&
      tree E n (s++[true]) (q >>> (18+m))
    else if q%4 = 3 then E s (q/4) else clash s s (q/4/22) (q/4%22) (q%4==2)

inductive Checked (E : Test) : List Bool → Prop where
  | block {n : ℕ} {s : List Bool} {q : ℕ} : tree E n s q → Checked E s
  | branch {s : List Bool} : Checked E (s++[false]) → Checked E (s++[true]) → Checked E s

variable {E : Test}
lemma Compatible.no_tree (c : Compatible w w)
    (stop : ∀ t z, Fits t w → E t z → False) {n q : ℕ} (h : Fits s w)
    (ht : tree E n s q) : False := by
  induction n generalizing s q with
  | zero => simp [tree] at ht
  | succ n ih =>
    rw [tree] at ht
    split at ht
    · obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp ht
      have h' := h.extend
      cases e : w ↑s.length
      · rw [e] at h'
        exact ih h' l
      · rw [e] at h'
        exact ih h' r
    split at ht
    · exact stop _ _ h ht
    · exact c.no_clash h h _ _ _ ht

lemma Compatible.no_checked (c : Compatible w w)
    (stop : ∀ t z, Fits t w → E t z → False) (h : Fits s w) (ht : Checked E s) : False := by
  induction ht with
  | block ok => exact c.no_tree stop h ok
  | @branch s _ _ ih jh =>
    have h' := h.extend
    cases e : w ↑s.length
    · rw [e] at h'
      exact ih h'
    · rw [e] at h'
      exact jh h'

def showBits (w : W) := (List.range 22).map fun i : ℕ => w ↑i

lemma fitsFull (w : W) : Fits (showBits w) w := by
  intro i hi
  rw [List.getElem?_eq_getElem hi]
  simp [showBits]

def vs (k : Bool) (w : W) : Test := fun s z =>
  clash s (showBits (if z%2=0 then w else rev k w)) (z/4/22) (z/4%22) (z/2%2==1)

lemma no_meet {z : ℕ} (a : Compatible v w) (b : Compatible v (rev k w))
    (hs : Fits s v) (e : vs k w s z) : False := by
  unfold vs at e
  split at e
  · exact a.no_clash hs (fitsFull _) _ _ _ e
  · exact b.no_clash hs (fitsFull _) _ _ _ e
end TwentyTwo.Double
