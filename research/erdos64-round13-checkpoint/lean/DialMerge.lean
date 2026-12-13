import DialSwarm
/-!
# Test two closed words by splicing at their first divergence

A splice requires opposite turns at position zero. Then follow the
two coincident walks until they first diverge. Replacing the common
segment by the other two sides of the relation gives a shorter test
word. Failed instructions return the trivial word.
-/
namespace TwentyTwo.Dial

def flag (k : ℕ) : Phase := (decide (k%2=1),decide (k/2%2=1))
def variant (d : Mode) (u : Word) (j : ℕ) : Word :=
  rot d (mirror d (if j%2=1 then reflect d u else u) (flag (j/2))) (j/8)

/-- First mismatch after leaving the initial vertex. -/
def fork : Text → Text → Option (Bool × Text × Text)
  | a::u,b::v => if a=b then fork u v else some (a,u,v)
  | _,_ => none

def merge (d : Mode) (u v : Word) : Word :=
  match u.w,v.w with
  | a::x,b::y =>
    if a=b then empty else
      match fork x y with
      | none => empty
      | some (c,x',y') => splice d u.h v.h a c x' y'
  | _,_ => empty

lemma fork_spec {u v x y : Text} {b : Bool} (e : fork u v=some (b,x,y)) :
    ∃ p, u=p++b::x ∧ v=p++(!b)::y := by
  induction u generalizing v with
  | nil => simp [fork] at e
  | cons a u ih =>
    cases v with
    | nil => simp [fork] at e
    | cons t v =>
      rw [fork] at e
      split at e
      · rename_i h
        obtain ⟨p,h1,h2⟩ := ih e
        exact ⟨a::p,by simp [h1],by simp [h,h2]⟩
      · rename_i h
        have f : t=(!a) := by cases a <;> cases t <;> simp_all
        simp only [Option.some.injEq,Prod.mk.injEq] at e
        obtain ⟨rfl,rfl,rfl⟩ := e
        exact ⟨[],rfl,by simp [f]⟩

namespace Laws
variable {A : Type*} [Group A] {R T : A} {H : Phase → A} {d : Mode} {u v : Word}
variable (S : Laws d R T H)
include S

lemma empty_ok : Closed R T H empty := by simp [Closed,empty,draw,S.unit]

lemma variant_ok (hu : Closed R T H u) (j : ℕ) :
    Closed R T H (variant d u j) := by
  apply S.rot_ok
  apply S.mirror_ok
  split
  · exact S.reflect_ok hu
  · exact hu

lemma merge_ok (hu : Closed R T H u) (hv : Closed R T H v) :
    Closed R T H (merge d u v) := by
  rcases u with ⟨_|⟨a,x⟩,e⟩
  · exact S.empty_ok
  rcases v with ⟨_|⟨b,y⟩,g⟩
  · exact S.empty_ok
  simp only [merge]
  split
  · exact S.empty_ok
  rename_i h
  have f : b=(!a) := by cases a <;> cases b <;> simp_all
  subst b
  split
  · exact S.empty_ok
  rename_i hf
  obtain ⟨p,rfl,rfl⟩ := fork_spec hf
  exact S.splice_ok hu hv

end Laws

/-- A short argument starts with the contested word. Each instruction
selects a rotation of the current word and a variant of either the
original contested word or the fixed 22-letter relation. -/
def combineStep (d : Mode) (seed base w : Word) (q : ℕ) : Word :=
  merge d (rot d w (q%64)) (variant d (if q/16384%2=0 then seed else base) (q/64%256))

def fight (d : Mode) (seed base : Word) : ℕ → Word → ℕ → Word
  | 0,w,_ => w
  | n+1,w,q =>
    let z := combineStep d seed base w q
    fight d seed base n z (q/32768)

namespace Laws
variable {A : Type*} [Group A] {R T : A} {H : Phase → A} {d : Mode} {u v w : Word}
variable (S : Laws d R T H)
include S

lemma step_ok (hu : Closed R T H u) (hv : Closed R T H v) (hw : Closed R T H w)
    (q : ℕ) : Closed R T H (combineStep d u v w q) := by
  apply S.merge_ok (S.rot_ok hw _)
  apply S.variant_ok
  split <;> assumption

lemma fight_ok (hu : Closed R T H u) (hv : Closed R T H v) (hw : Closed R T H w)
    (n q : ℕ) : Closed R T H (fight d u v n w q) := by
  induction n generalizing w q with
  | zero => exact hw
  | succ n ih =>
    rw [fight]
    exact ih (S.step_ok hu hv hw q) _

end Laws
end TwentyTwo.Dial
#print axioms TwentyTwo.Dial.Laws.fight_ok
