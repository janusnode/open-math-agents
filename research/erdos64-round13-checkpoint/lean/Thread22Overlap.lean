import Petal22
import Thread22Spec
open SimpleGraph Function
open Fin.NatCast
namespace TwentyTwo.Thread
open Ports.Run
variable {V : Type} {G : SimpleGraph V} {M : V → V}
variable {P Q a b : Ring V} {t : ℕ}

def orient (a : Ring V) (t : ℕ) (u : Bool) :=
  if u then a else flip (atIndex a ↑t)

lemma orient_good (g : Good G a) (t : ℕ) (u : Bool) : Good G (orient a t u) := by
  cases u
  · exact (g.atIndex _).flip
  · exact g

lemma orient_range (a : Ring V) (t : ℕ) (u : Bool) :
    Set.range (orient a t u)=Set.range a := by
  cases u <;> simp [orient,ZigRoute.flip_range,ZigRoute.rot_range]

structure Direct (a b : Ring V) (t : ℕ) : Prop where
  lo : 1 ≤ t
  hi : t ≤ 11
  eq : ∀ j : ℕ, j ≤ t → a j=b j
  left : a 21≠b 21
  right : a (↑t+1)≠b (↑t+1)

lemma Direct.symm (h : Direct a b t) : Direct b a t :=
  ⟨h.lo,h.hi,fun i le => (h.eq i le).symm,h.left.symm,h.right.symm⟩

lemma Direct.only (h : Direct a b t) (hg : Girth G) (ga : Good G a) (gb : Good G b)
    {i j : Pos} (he : a i=b j) : i.val ≤ t ∧ i=j := by
  have e : Star.Petal G b 0 t a :=
    ⟨gb,ga,h.lo,h.hi,fun k hk => by simpa using h.eq k hk,h.left,by simpa using h.right⟩
  simpa [eq_comm] using e.only hg he

lemma direct_exists (g : Good G a) (h : Good G b) (hg : Girth G)
    (e : a 0=b 0) (f : a 1=b 1) (d : a 21≠b 21) :
    ∃ t, Direct a b t := by
  classical
  have stop : a 12 ≠ b 12 :=
    g.flip.apart h.flip hg e d 10 10 (by decide) (by decide) (by decide)
  have q : ∃ n : ℕ, a ↑n≠b ↑n := ⟨12,stop⟩
  let n := Nat.find q
  have ne : a ↑n≠b ↑n := Nat.find_spec q
  have low : 2≤n := by
    by_contra! lo
    rcases (show n=0 ∨ n=1 by omega) with v|v
    · rw [v] at ne;exact ne e
    · rw [v] at ne;exact ne f
  have high : n ≤ 12 := Nat.find_min' q stop
  refine ⟨n-1,by omega,by omega,?_,d,?_⟩
  · intro j hj
    exact of_not_not (fun bad => Nat.find_min q (by change j < n; omega) bad)
  · rw [← Nat.cast_succ,show (n-1).succ=n by omega]
    exact ne

/-- Q traverses the closing interval in increasing order. Its orientation
determines which way to read the interval on P. -/
def Closing (P Q : Ring V) (C : Corner) :=
  Direct (atIndex Q ↑C.y) (orient (atIndex P ↑C.x) C.t C.u) C.t

lemma free_bounds {k : Pos} (hi : t ≤ 11)
    (away : ∀ i : ℕ, i≤t → (i : Pos)+k ≠ 0 ∧ (i : Pos)+k ≠ 1) :
    2 ≤ k.val ∧ k.val+t < 22 := by
  have u := away 0 (by omega)
  have a : 2 ≤ k.val :=
    (by decide : ∀ j : Pos, (↑(0:ℕ):Pos)+j≠0 ∧ (↑(0:ℕ):Pos)+j≠1 → 2 ≤ j.val) k u
  refine ⟨a,?_⟩
  by_contra! bad
  apply (away (22-k.val) (by omega)).1
  apply Fin.ext
  rw [Fin.val_add,Fin.val_natCast,Nat.mod_eq_of_lt (by omega : 22-k.val<22),
    Nat.sub_add_cancel (by omega : k.val ≤ 22),Nat.mod_self]
  rfl

variable [Fintype V] [DecidableRel G.Adj] (S : Setting G M)
include S

lemma not_six (g : Good G a) (h : Good G b) (u : Direct a b t) : t≠6 := by
  rintro rfl
  rcases g.hover h S.hg S.h32 (u.eq 0 (by decide)) (u.eq 1 (by decide)) (u.eq 2 (by decide))
    (u.eq 3 (by decide)) (u.eq 4 (by decide)) (u.eq 5 (by decide)) (u.eq 6 (by decide)) with e|e
  · exact u.right e
  · exact u.left e

lemma pick_closing (p : Good G P) (q : Good G Q)
    (fp : P 0 ∉ Set.range Q ∧ P 1 ∉ Set.range Q)
    (fq : Q 0 ∉ Set.range P ∧ Q 1 ∉ Set.range P)
    (meeting : Zig.Meets Q P) :
    ∃ C : Corner, C.okay ∧ Closing P Q C := by
  obtain ⟨i,⟨j,e⟩,out⟩ := ZigRoute.first_entrance ⟨Q,q⟩ ⟨P,p⟩
    (fun sub => fq.1 (sub ⟨0,rfl⟩)) meeting
  change P j=Q i at e
  change Q (i-1) ∉ Set.range P at out
  let A := atIndex Q i
  let B := atIndex P j
  have g : Good G A := q.atIndex _
  have b : Good G B := p.atIndex _
  have x : A 0=B 0 := by simpa [A,B,atIndex] using e.symm
  have left (k : Pos) : A 21 ≠ B k := by
    intro hit
    apply out
    exact ⟨_,by simpa [A,B,atIndex,show (21:Pos)= -1 by decide,sub_eq_neg_add] using hit.symm⟩
  have choose : ∃ (t : ℕ) (r : Pos) (u : Bool), Direct A (orient (atIndex P r) t u) t := by
    have d1 : G.Adj (B 0) (A 1) := x ▸ g.step 0
    have d2 : G.Adj (B 0) (A 21) := x ▸ (g.step 21).symm
    rcases three S.hd (b.step 0) (b.step 21).symm d2 d1 (b.inj.ne (by decide))
      (left _).symm (left _).symm with r|r|r
    · obtain ⟨t,h⟩ := direct_exists g b S.hg x r (left _)
      exact ⟨t,j,true,h⟩
    · obtain ⟨t,h⟩ := direct_exists g b.flip S.hg x r (left _)
      have ee : flip B = orient (atIndex P (j-↑t)) t false := by
        funext k
        simp [B,orient,flip,atIndex]
      exact ⟨t,j-↑t,false,ee ▸ h⟩
    · exact (g.inj.ne (by decide : (1:Pos)≠21) r).elim
  obtain ⟨t,r,u,h⟩ := choose
  have f : Good G (orient (atIndex P r) t u) := orient_good (p.atIndex _) _ _
  have sub (k : Pos) : orient (atIndex P r) t u k ∈ Set.range P := by
    rw [← ZigRoute.rot_range P r,← orient_range (atIndex P r) t u]
    exact ⟨_,rfl⟩
  have boundsQ := free_bounds (k:=i) h.hi (by
    intro l hl
    have z : Q (↑l+i) ∈ Set.range P := by
      change A ↑l ∈ _
      rw [h.eq l hl]
      exact sub _
    exact ⟨fun e => fq.1 (e ▸ z),fun e => fq.2 (e ▸ z)⟩)
  have boundsP := free_bounds (k:=r) h.hi (by
    intro l hl
    have z : P (↑l+r) ∈ Set.range Q := by
      cases u
      · refine ⟨↑(t-l:ℕ)+i,?_⟩
        have ee := h.eq (t-l) (by omega)
        have hcast : (↑(t-l:ℕ):Pos)+↑l=↑t := by rw [← Nat.cast_add,Nat.sub_add_cancel hl]
        simpa only [A,atIndex,orient,Bool.false_eq_true,if_false,flip,← hcast,
          neg_add_cancel_left] using ee
      · exact ⟨_,h.eq _ hl⟩
    exact ⟨fun e => fp.1 (e ▸ z),fun e => fp.2 (e ▸ z)⟩)
  exact ⟨⟨r.val,i.val,t,u⟩,⟨h.lo,h.hi,not_six S g f h,boundsP.1,boundsP.2,boundsQ⟩,
    by simpa [Closing,A] using h⟩

end TwentyTwo.Thread
