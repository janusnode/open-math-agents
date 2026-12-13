import TurnClash
namespace TwentyTwo.Dial.Turn
def rank : Text → ℕ
  | [] => 0
  | a::x => rank x + if a then 2^x.length else 0

def earlier : Text → Text → Bool
  | a::x,b::y => if a=b then earlier x y else b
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

variable {x y p : Text} {u : Word} {A : Arena .dart u}

def First (x : Text) := Fresh x ∧ ∀ y, Fresh y → rank x ≤ rank y

lemma first_of (h : Fresh x) : ∃ y, First y := by
  classical
  have e : ∃ r, ∃ t, Fresh t ∧ rank t=r := ⟨_,_,h,rfl⟩
  obtain ⟨y,c,z⟩ := Nat.find_spec e
  exact ⟨y,c,fun q k => z.symm ▸ Nat.find_min' e (show ∃ t, Fresh t ∧ rank t=rank q from
    ⟨_,k,rfl⟩)⟩

def fromPos (x : Text) (i : ℕ) : Text :=
  if x.length=22 then x.drop i ++ x.take i else x.drop i

lemma shifted (px : p <+: x) (len : x.length=22) (i : ℕ) :
    fromPos p i <+: x.rotate (min i p.length) := by
  have small := px.length_le
  rw [List.rotate_eq_drop_append_take (by omega),fromPos]
  split
  · rename_i h
    obtain rfl := px.eq_of_length (h.trans len.symm)
    by_cases l : i ≤ p.length
    · rw [min_eq_left l]
    rw [min_eq_right (by omega),List.drop_length,List.take_length,
      List.drop_eq_nil_of_le (by omega),List.take_of_length_le (by omega)]
  by_cases l : i ≤ p.length
  · rw [min_eq_left l]
    exact (px.drop i).trans (List.prefix_append _ _)
  rw [List.drop_eq_nil_of_le (by omega)]
  exact List.nil_prefix

lemma flipPre (px : p <+: x) : p.reverse <+: x.reverse.rotate (x.length-p.length) := by
  obtain ⟨r,rfl⟩ := px
  rw [List.reverse_append,List.length_append,Nat.add_sub_cancel_left,← List.length_reverse (as:=r),
    List.rotate_append_length_eq]
  exact List.prefix_append _ _

def sample (p : Text) (k : ℕ) : Text :=
  fromPos (if k%2=0 then p else p.reverse.map Bool.not) (k/2)

lemma First.shift (h : First x) (px : p <+: x) (k : ℕ) :
    ∃ z, Fresh z ∧ sample p k <+: z := by
  unfold sample
  split
  · exact ⟨_,h.1.turn _,shifted px h.1.1 _⟩
  have c := (h.1.reverse.turn (x.length-p.length)).flip
  exact ⟨_,c.turn _,shifted ((flipPre px).map _) c.1 _⟩

lemma First.small (h : First x) (px : p <+: x) (k : ℕ) (neg : Bool)
    (bad : earlier (if neg then (sample p k).map Bool.not else sample p k) p = true) :
    False := by
  obtain ⟨z,hz,pz⟩ := h.shift px k
  have aux : ∃ y, Fresh y ∧ (if neg then (sample p k).map Bool.not else sample p k) <+: y := by
    cases neg
    · exact ⟨_,hz,pz⟩
    exact ⟨_,hz.flip,pz.map _⟩
  obtain ⟨y,hy,t,rfl⟩ := aux
  obtain ⟨r,rfl⟩ := px
  exact (earlier_rank bad t r (hy.1.trans h.1.1.symm)).not_ge (h.2 _ hy)

lemma Appears.move (e : Relation A x) (n : x.length=22)
    (px : p <+: x) (k : ℕ) : Appears A (sample p k) := by
  have l {t s : Text} (len : t.length=22) (u : Relation A t) (sub : s <+: t) :
      Appears A (fromPos s (k/2)) := by
    obtain ⟨r,g⟩ := shifted sub len (k/2)
    refine ⟨r,?_,?_⟩
    · rw [g,List.length_rotate,len]
    rw [g]
    exact Relation.rotated u _
  unfold sample
  split
  · exact l n e px
  exact l (by simp [n]) (Relation.rotated (Relation.reversed e) (x.length-p.length))
    (by rw [← List.map_rotate];exact (flipPre px).map _)

lemma First.overlap (h : First x) (px : p <+: x) (i j : ℕ) (b : Bool)
    (bad : clash b (sample p i) (sample p j)=true) : False := by
  obtain ⟨A⟩ := h.1.2.2
  have s := Appears.move (A:=A) A.start h.1.1 px
  exact (s i).reject (s j) b bad
end TwentyTwo.Dial.Turn
