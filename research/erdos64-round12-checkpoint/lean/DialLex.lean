import DialPrefix
/-!
# Minimality and forbidden common intervals

Rank the binary directions on a 20-cycle as a binary number. Two
occurrences of the same three successive turns with opposite choices
on both sides give two 20-cycles sharing exactly four edges. Their
splice has 32 edges, which is impossible in a counterexample.
-/
namespace Twenty.Dial

def rank : Text → ℕ
  | [] => 0
  | a::x => rank x + if a then 2^x.length else 0

def earlier : Text → Text → Bool
  | a::x,b::y => if a=b then earlier x y else b
  | _,_ => false

def clash : Text → Text → Bool
  | a::b::c::d::e::_,p::q::r::s::t::_ =>
    decide (p=(!a) ∧ q=b ∧ r=c ∧ s=d ∧ t=(!e))
  | _,_ => false

lemma rank_small (x : Text) : rank x < 2^x.length := by
  induction x with
  | nil => decide
  | cons a x ih =>
    rw [rank,List.length_cons,pow_succ]
    split <;> omega

lemma earlier_rank {x y : Text} (e : earlier x y=true)
    (s t : Text) (ln : (x++s).length=(y++t).length) :
    rank (x++s)<rank (y++t) := by
  induction x generalizing y with
  | nil => simp [earlier] at e
  | cons a x ih =>
    cases y with
    | nil => simp [earlier] at e
    | cons b y =>
      rw [earlier] at e
      simp only [List.cons_append,List.length_cons,Nat.succ.injEq] at ln
      simp only [List.cons_append,rank]
      split at e
      · rename_i h
        rw [h,ln]
        exact Nat.add_lt_add_right (ih e ln) _
      · rename_i h
        have ha : a=false := by cases a <;> simp_all
        rw [ha,e]
        have := rank_small (x++s)
        rw [ln] at this
        simp only [Bool.false_eq_true,if_false,if_true]
        omega

variable {d : Mode} {u w v : Word} {x y : Text} {A : Arena d u}

def Least (A : Arena d u) (w : Word) :=
  Admitted A w ∧ ∀ t, Admitted A t → rank w.w ≤ rank t.w

lemma Least.forbid (p : Least A w) (b : Begins A x) (e : earlier x y=true)
    (t : Text) (he : w.w=y++t) : False := by
  obtain ⟨s,h,c⟩ := b
  have l : (x++s).length=(y++t).length := by rw [← he,p.1.1];exact c.1
  have f := p.2 _ c
  rw [he] at f
  exact (earlier_rank e s t l).not_ge f

lemma Begins.no_clash (a : Begins A x) (b : Begins A y) (c : clash x y=true) : False := by
  unfold clash at c
  split at c
  · rename_i r s t p q xs g i j k l ys
    obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := of_decide_eq_true c
    obtain ⟨x,h,hx⟩ := a
    obtain ⟨y,e,hy⟩ := b
    have sx := hx.1
    have sy := hy.1
    simp only [List.cons_append,List.length_cons,List.length_append] at sx sy
    apply A.S.reject A.x A.hg A.no32
      (A.S.splice_ok (a:=r) (b:=q) (e:=h) (g:=e) (p:=[i,j,k]) (x:=xs++x) (y:=ys++y) hx.2.2 hy.2.2)
    right
    simp only [splice,List.length_cons,List.length_append,tb_len,List.length_reverse]
    omega
  · contradiction

def partialWord (d : Mode) (x : Text) (j : ℕ) :=
  let v := if j%2=1 then (turnback d zero x.reverse).w else x
  (mask d (flag (j/2)) v).w.drop (j/8)

lemma Begins.partialWord (a : Begins A x) (j : ℕ) (e : ok d (flag (j/2))) :
    Begins A (partialWord d x j) := by
  apply Begins.shifted
  apply Begins.masked _ e
  split
  · exact a.reversed
  · exact a

lemma Admitted.variant (a : Admitted A w) (j : ℕ) (e : ok d (flag (j/2))) :
    Admitted A (variant d w j) := by
  apply Admitted.rotated
  apply Admitted.mirrored _ e
  split
  · exact a.reflected
  · exact a

theorem exists_least (b : Admitted A u) : ∃ w, Least A w := by
  classical
  let p (n : ℕ) := ∃ w, Admitted A w ∧ rank w.w=n
  have h : ∃ n, p n := ⟨_,u,b,rfl⟩
  obtain ⟨w,a,e⟩ := Nat.find_spec h
  exact ⟨w,a,fun t ht => e.symm ▸ Nat.find_min' h (show p (rank t.w) from ⟨t,ht,rfl⟩)⟩

end Twenty.Dial
#print axioms Twenty.Dial.Begins.no_clash
