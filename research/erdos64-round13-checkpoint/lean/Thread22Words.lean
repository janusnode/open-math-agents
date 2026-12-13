import Thread22Overlap
open SimpleGraph Function
open Fin.NatCast
namespace TwentyTwo.Thread
open Ports.Run
variable {V : Type} {G : SimpleGraph V} {M : V → V}
variable {a b : Ring V} {p q : Word}

def encode (f : ℕ → Bool) : ℕ → Word
  | 0 => 0
  | n+1 => encode f n ||| ((f n).toNat <<< n)

lemma encode_at (f : ℕ → Bool) (n i : ℕ) :
    (encode f n).testBit i = (decide (i<n) && f i) := by
  induction n with
  | zero => simp [encode]
  | succ n ih =>
    rw [encode,Nat.testBit_or,ih,Nat.testBit_shiftLeft]
    rcases lt_trichotomy i n with h|h|h
    · simp [h,Nat.not_le_of_gt h,show i<n+1 by omega]
    · subst i
      cases f n <;> simp
    · have hn : n+1 ≤ i := by omega
      have hd : i-n ≠ 0 := by omega
      cases f n <;> simp [h.le,show ¬ i<n+1 by omega,show ¬ i<n by omega]
      change (2^0 : ℕ).testBit (i-n) = false
      rw [Nat.testBit_two_pow]; simp [hd.symm]

def letter (w : Word) (i : Pos) := w.testBit i.val

def pack (f : Pos → Bool) := encode (fun i => f ↑i) 22

lemma pack_at (f : Pos → Bool) (i : Pos) : letter (pack f) i=f i := by
  simp [letter,pack,encode_at,i.isLt]

def reindex (w : Word) (r : Pos) (u : Bool) :=
  pack fun i => letter w (if u then i+r else r-i-1)

lemma Glyph.edge (h : Glyph M a p) (i : Pos) : Mark M a i ↔ letter p i := h i

lemma Glyph.rotate (h : Glyph M a p) (r : Pos) :
    Glyph M (atIndex a r) (reindex p r true) := by
  intro i
  rw [rotMark,h.edge]
  change _ ↔ letter (reindex p r true) i
  rw [reindex,pack_at];rfl

variable [Fintype V] [DecidableRel G.Adj] (S : Setting G M)
include S
lemma Glyph.reverse (h : Glyph M a p) (r : Pos) :
    Glyph M (flip (atIndex a r)) (reindex p r false) := by
  intro i
  rw [turnMark S,h.edge]
  change _ ↔ letter (reindex p r false) i
  rw [reindex,pack_at];rfl

lemma Glyph.rev (h : Glyph M a p) : Glyph M (TwentyTwo.rev a) (reindex p 1 false) := by
  have eq : TwentyTwo.rev a=flip (atIndex a 1) := by
    funext i
    simp [TwentyTwo.rev,flip,atIndex,sub_eq_neg_add]
  rw [eq]
  exact h.reverse S 1

lemma Glyph.map (h : Glyph M a p) (g : G ≃g G) : Glyph M (g ∘ a) p := by
  intro i
  rw [match_map S,h.edge];rfl

lemma Glyph.orient (h : Glyph M a p) (t : ℕ) (u : Bool) :
    Glyph M (Thread.orient a t u) (if u then p else reindex p ↑t false) := by
  cases u
  · exact h.reverse S _
  · exact h

omit S [Fintype V] [DecidableRel G.Adj] in
lemma Glyph.unique (h : Glyph M a p) (k : Glyph M a q) (i : Pos) : letter p i=letter q i := by
  exact Bool.eq_iff_iff.mpr ((h.edge i).symm.trans (k.edge i))

def leftCode (a : Word) := reindex a 2 true
def rightCode (m : ℕ) (b : Word) := if m%2=0 then reindex b 1 false else b

def sync (t : ℕ) (q p : Word) : Bool :=
  ((List.range t).all fun i => letter q i == letter p i) &&
  (letter q 0 || (letter q 21 != letter p 21)) &&
  (letter q (↑t-1) || (letter q ↑t != letter p ↑t))

lemma Direct.sync_test {t : ℕ} (h : Direct a b t) (ga : Good G a) (gb : Good G b)
    (f : Glyph M a q) (g : Glyph M b p) : sync t q p := by
  have e0 : a 0=b 0 := h.eq 0 (Nat.zero_le _)
  have e1 : a 1=b 1 := h.eq 1 h.lo
  have et : a ↑t=b ↑t := h.eq _ le_rfl
  have em : a (↑t-1)=b (↑t-1) := by
    have tr : (↑t:Pos)-1=↑(t-1:ℕ) := by
      apply sub_eq_iff_eq_add.mpr
      rw [← Nat.cast_succ,show (t-1).succ=t from Nat.sub_add_cancel h.lo]
    rw [tr]
    exact h.eq _ (by omega)
  simp only [sync,Bool.and_eq_true,List.all_eq_true,List.mem_range,beq_iff_eq,
    Bool.or_eq_true,bne_iff_ne]
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro j hj
    apply Bool.eq_iff_iff.mpr
    rw [← f.edge,← g.edge,Mark,Mark,h.eq _ hj.le,← Nat.cast_succ,h.eq _ hj]
  · by_cases ma : Mark M a 0
    · exact Or.inl ((f.edge _).mp ma)
    right
    intro ee
    have mn : Mark M a 21 ↔ Mark M b 21 := by rw [f.edge,g.edge,ee]
    apply h.left
    have eq : a 0=M (a 1) → False := fun eq => ma (S.flip_match eq)
    have opp : Mark M (TwentyTwo.rev a) 1 ↔ Mark M (TwentyTwo.rev b) 1 :=
      ⟨fun u => S.flip_match (mn.mp (S.flip_match u)),
       fun u => S.flip_match (mn.mpr (S.flip_match u))⟩
    exact line S ga.rev gb.rev 0 e1 e0 eq opp
  · by_cases ma : Mark M a (↑t-1)
    · exact Or.inl ((f.edge _).mp ma)
    right
    intro ee
    apply h.right
    have eq : Mark M a ↑t ↔ Mark M b ↑t := by rw [f.edge,g.edge,ee]
    have val := line S ga gb (↑t-1) em (by simpa using et) ma (by simpa using eq)
    rwa [sub_add_cancel] at val

def Corner.compatible (C : Corner) (m : ℕ) (a b : Word) : Bool :=
  let q := reindex (rightCode m b) ↑C.y true
  let p := reindex (leftCode a) ↑C.x true
  sync C.t q (if C.u then p else reindex p ↑C.t false)

lemma Closing.compatible {C : Corner} {m : ℕ} (h : Closing a b C)
    (ga : Good G a) (gb : Good G b) (f : Glyph M a (leftCode p))
    (g : Glyph M b (rightCode m q)) : C.compatible m p q :=
  Direct.sync_test S h (gb.atIndex _) (orient_good (ga.atIndex _) _ _)
    (g.rotate _) ((f.rotate _).orient S _ _)

end TwentyTwo.Thread
