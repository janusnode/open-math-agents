import TurnSigns
/-!
# Two obstructions to a pair of shortest closed turn words

With five intervening equal turns, opposite turns at both ends give
a 32-cycle. Eleven equal turns in a row determine the preceding turn,
as the opposite choice would give a relation of length below 22.
-/
namespace TwentyTwo.Dial.Turn
variable {u : Word} {x y p : Text} {a b : Bool} {A : Arena .dart u}

def Appears (A : Arena .dart u) (x : Text) :=
  ∃ t, (x++t).length=22 ∧ Relation A (x++t)

private lemma diverge (h : Relation A (a::(p++b::x)))
    (k : Relation A ((!a)::(p++(!b)::y)))
    (hx : (a::(p++b::x)).length=22) (hy : ((!a)::(p++(!b)::y)).length=22)
    (z : p.length=5 ∨ 11 ≤ p.length) : False := by
  apply A.S.reject A.x A.hg A.no32
    (A.S.splice_ok (a:=a) (b:=b) (p:=p) (x:=x) (y:=y) (e:=zero) (g:=zero) h k)
  simp only [Bad,splice,comb_zero,reverseD,List.length_map,List.length_reverse,
    List.length_cons,List.length_append] at hx hy ⊢
  omega

private lemma noLong (h : Relation A (a::(p++x)))
    (k : Relation A ((!a)::(p++y)))
    (hx : (a::(p++x)).length=22) (hy : ((!a)::(p++y)).length=22)
    (z : 11 ≤ p.length) : False := by
  induction x generalizing p y with
  | nil =>
    have ry : y=[] := List.eq_nil_of_length_eq_zero (by
      simp only [List.length_cons,List.length_append,List.length_nil] at hx hy
      omega)
    subst y
    have eq : turn A.R a=turn A.R (!a) := by
      simp only [Relation,Closed,draw] at h k
      exact mul_right_cancel (mul_right_cancel (mul_right_cancel (h.trans k.symm)))
    have e := A.S.turns a
    rw [eq,mul_inv_cancel] at e
    exact A.S.diff A.x (!a) (by rw [← e,act_one])
  | cons b x ih =>
    cases y with
    | nil =>
      simp only [List.length_cons,List.length_append,List.length_nil] at hx hy
      omega
    | cons c y =>
      by_cases eq : b=c
      · subst c
        apply ih (p:=p++[b]) (y:=y)
        · simpa using h
        · simpa using k
        · simpa using hx
        · simpa using hy
        · simp;omega
      have r : c=(!b) := by cases b <;> cases c <;> simp_all
      subst c
      exact diverge h k hx hy (.inr z)

def clash (long : Bool) : Text → Text → Bool
  | a::x,c::y =>
    if a=c then false
    else if long then decide (11 ≤ x.length ∧ x.take 11 = y.take 11)
    else decide (x.take 5 = y.take 5 ∧
      ∃ b : Bool, x[5]? = some b ∧ y[5]? = some (!b))
  | _,_ => false

private lemma sep {α} (s : List α) {b : α} (e : s[5]? = some b) :
    s = s.take 5 ++ b::s.drop 6 := by
  have h := List.getElem?_eq_some_iff.mp e
  obtain ⟨le,rfl⟩ := h
  conv_lhs => rw [← List.take_append_drop 6 s,List.take_succ_eq_append_getElem le]
  simp

lemma Appears.reject (h : Appears A x) (k : Appears A y) (long : Bool)
    (hit : clash long x y = true) : False := by
  cases x with
  | nil => simp [clash] at hit
  | cons a x =>
    cases y with
    | nil => simp [clash] at hit
    | cons c y =>
      rw [clash] at hit
      split at hit
      · contradiction
      rename_i ne
      have r : c=(!a) := (by decide : ∀ a c : Bool, a ≠ c → c=(!a)) _ _ ne
      subst c
      obtain ⟨s,n,h⟩ := h
      obtain ⟨t,m,k⟩ := k
      simp only [List.cons_append] at n m h k
      cases long
      · obtain ⟨e,b,ex,ey⟩ := of_decide_eq_true hit
        have nx : 5<x.length := (List.getElem?_eq_some_iff.mp ex).choose
        rw [sep x ex,List.append_assoc,List.cons_append] at n h
        rw [sep y ey,← e,List.append_assoc,List.cons_append] at m k
        exact diverge h k n m (.inl (by rw [List.length_take,min_eq_left nx.le]))
      obtain ⟨nx,e⟩ := of_decide_eq_true hit
      rw [← List.take_append_drop 11 x,List.append_assoc] at n h
      rw [← List.take_append_drop 11 y,← e,List.append_assoc] at m k
      exact noLong h k n m (by rw [List.length_take,min_eq_left nx])
end TwentyTwo.Dial.Turn
