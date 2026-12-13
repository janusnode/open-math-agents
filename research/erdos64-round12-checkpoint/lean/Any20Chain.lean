import TwentyMatching
/-!
# An induced ring of 20-cycle supports

Each icosagon meets the next on the oriented edge 2–3 = 0–1.
The cycles take distinct exits at each endpoint. The earliest return
between nonconsecutive supports therefore cuts out an induced ring
with no hypothesis on the last intersection.
-/
open SimpleGraph Function Finset
open Fin.NatCast
open scoped Classical
namespace Twenty.Any
variable {V : Type} {G : SimpleGraph V}

structure Face (G : SimpleGraph V) where
  c : Ring V
  ok : Good G c

def Face.car (A : Face G) := Set.range A.c

lemma Face.mem (A : Face G) (i : Fin 20) : A.c i ∈ A.car := ⟨i,rfl⟩

lemma rot_range (a : Ring V) (i : Fin 20) : Set.range (atIndex a i) = Set.range a := by
  ext x
  constructor
  · rintro ⟨j,rfl⟩
    exact ⟨j+i,rfl⟩
  · rintro ⟨j,rfl⟩
    exact ⟨j-i,by simp [atIndex]⟩

lemma flip_range (a : Ring V) : Set.range (flip a) = Set.range a := by
  ext x
  constructor
  · rintro ⟨j,rfl⟩
    exact ⟨-j,rfl⟩
  · rintro ⟨j,rfl⟩
    exact ⟨-j,by simp [flip]⟩

/-- The c2–c3 port becomes the next c0–c1 port, with a new exit at c3. -/
structure Next (A B : Face G) : Prop where
  h0 : A.c 2 = B.c 0
  h1 : A.c 3 = B.c 1
  h2 : A.c 4 ≠ B.c 2

  h19 : A.c 1 ≠ B.c 19


lemma Next.only {A B : Face G} (h : Next A B) (hg : Girth G)
    {x : V} (ha : x ∈ A.car) (hb : x ∈ B.car) : x = A.c 2 ∨ x = A.c 3 := by
  have hcar : x ∈ Set.range (atIndex A.c 2) := by rw [rot_range];exact ha
  obtain ⟨i,rfl⟩ := hcar
  obtain ⟨j,hj⟩ := hb
  rcases (A.ok.atIndex 2).separate B.ok hg h.h0 h.h1 h.h2 h.h19 i j hj.symm with h|h
  · subst i; exact Or.inl rfl
  · subst i; exact Or.inr rfl

lemma Next.only' {A B : Face G} (h : Next A B) (hg : Girth G)
    {x : V} (ha : x ∈ A.car) (hb : x ∈ B.car) : x = B.c 0 ∨ x = B.c 1 := by
  rw [← h.h0,← h.h1]
  exact h.only hg ha hb

/-- The final index is m+1. Its support meets the first one, and all
strictly shorter non-neighbor pairs are disjoint. -/
structure Chord (f : ℕ → Face G) (m : ℕ) : Prop where
  pos : 1 ≤ m
  follows : ∀ i, Next (f i) (f (i+1))
  meet : ∃ x, x ∈ (f 0).car ∧ x ∈ (f (m+1)).car
  disjoint : ∀ i j, i+2 ≤ j → j ≤ i+m → ∀ x, x ∈ (f i).car → x ∉ (f j).car

lemma chord_exists [Fintype V] (stream : ∃ f : ℕ → Face G, ∀ i, Next (f i) (f (i+1))) : ∃ (f : ℕ → Face G) (m : ℕ), Chord f m := by
  obtain ⟨F,hF⟩ := stream
  let P (n : ℕ) := 2 ≤ n ∧ ∃ i x, x ∈ (F i).car ∧ x ∈ (F (i+n)).car
  have hp : ∃ n, P n := by
    have ne := not_injective_infinite_finite (fun i : ℕ => (F (2*i)).c 0)
    unfold Injective at ne
    push Not at ne
    obtain ⟨i,j,he,hij⟩ := ne
    have aux : ∀ s t : ℕ, s < t → (F (2*s)).c 0 = (F (2*t)).c 0 → ∃ n, P n := by
      intro s t h e
      refine ⟨2*t-2*s,by omega,2*s,_,(F _).mem 0,?_⟩
      rw [show 2*s + (2*t-2*s) = 2*t by omega,e]
      exact (F _).mem 0
    rcases hij.lt_or_gt with h|h
    · exact aux i j h he
    · exact aux j i h he.symm
  obtain ⟨h2,i,x,hx,hx'⟩ := Nat.find_spec hp
  refine ⟨fun j => F (i+j), Nat.find hp-1,by omega,fun j => hF (i+j),?_ ,?_⟩
  · refine ⟨x,hx,?_⟩
    rwa [show Nat.find hp - 1 + 1 = Nat.find hp by omega]
  · intro j k hj hk y hy hy'
    apply Nat.find_min hp (m := k-j) (by omega)
    refine ⟨by omega,i+j,y,hy,?_⟩
    rw [show i+j+(k-j) = i+k by omega]
    exact hy'

end Twenty.Any
