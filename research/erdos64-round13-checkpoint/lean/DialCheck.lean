import DialMerge
/-!
# Excluding all possible short return intervals

Each row tests one starting position, each entry a possible even return
length. For each such interval we examine the two possible first turns
and all legal terminal phases. The script stores the instructions for
these tests consecutively, least significant bits first.
-/
open SimpleGraph
namespace TwentyTwo.Dial

abbrev Script := ℕ → ℕ → Option ℕ

def times (s : Script) : ℕ → Script
  | 0,_,q => some q
  | n+1,i,q =>
    match s i q with
    | none => none
    | some r => times s n (i+1) r

lemma times_spec {s : Script} (n i q r : ℕ) (e : times s n i q=some r)
    (t : ℕ) (lo : i ≤ t) (hi : t < i+n) : ∃ p z, s t p=some z := by
  induction n generalizing i q with
  | zero => omega
  | succ n ih =>
    rw [times] at e
    split at e
    · contradiction
    rename_i p eq
    rcases lo.eq_or_lt with h|h
    · exact ⟨q,p,h ▸ eq⟩
    · exact ih _ _ e (by omega) (by omega)

def ways : Mode → ℕ
  | .dart => 2
  | .pair | .twisted => 4
  | .triple => 8

def attempt (d : Mode) (seed : Word) (x : Text) : Script := fun i q =>
  let v : Word := ⟨decide (i%2=1)::x,flag (i/2)⟩
  let n := q%4+1
  if Bad (fight d seed v n v (q/4)) then some (q >>> (2+15*n)) else none

def entry (d : Mode) (seed : Word) (s : Text) : Script := fun j =>
  times (attempt d seed ((s.take (22+2*j)).tail)) (ways d) 0

def rows (d : Mode) (seed w : Word) (count : ℕ) : Script := fun i =>
  times (entry d seed (rot d w i).w) count 0

def check (d : Mode) (seed w : Word) (count i n q : ℕ) :=
  (times (rows d seed w count) n i q).isSome

lemma ways_spec (d : Mode) (a : Bool) (h : Phase) (e : ok d h) :
    ∃ i : ℕ, i < ways d ∧ decide (i%2=1)=a ∧ flag (i/2)=h := by
  let i := a.toNat+2*h.1.toNat+4*h.2.toNat
  refine ⟨i,?_⟩
  rcases h with ⟨b,c⟩
  cases d <;> cases a <;> cases b <;> cases c <;> first | decide | contradiction

def Verified (d : Mode) (seed w : Word) (count i n : ℕ) :=
  ∀ t, i ≤ t → t < i+n → ∃ p z, rows d seed w count t p=some z

theorem verified {d : Mode} {seed w : Word} {count i n q : ℕ}
    (hc : check d seed w count i n q=true) : Verified d seed w count i n := by
  obtain ⟨r,hr⟩ := Option.isSome_iff_exists.mp hc
  exact times_spec _ _ _ _ hr

theorem Verified.append {d : Mode} {seed w : Word} {count i n m : ℕ}
    (a : Verified d seed w count i n) (b : Verified d seed w count (i+n) m) :
    Verified d seed w count i (n+m) := by
  intro t h1 h2
  by_cases ht : t < i+n
  · exact a t h1 ht
  · exact b t (by omega) (by omega)

namespace Frame
variable {V F : Type} {G : SimpleGraph V} {d : Mode} {π : F → V}
  {R T : Op F} {H : Phase → Op F} {seed w : Word} {count : ℕ}

theorem tests (S : Frame G d π R T H) (x : F) (hg : Girth G) (h32 : ¬cycleGraph 32 ⊑ G)
    (hs : Closed R T H seed) (hc : Verified d seed w count 0 w.w.length)
    (bound : w.w.length ≤ 64 ∧ w.w.length ≤ 43+4*count ∨ w.w.length=64 ∧ count=5) :
    Tested d R T H w := by
  intro i k hk hn he hne a h eh hv
  have hi := i.isLt
  obtain ⟨q,r,e⟩ := hc i.val (Nat.zero_le _) (by omega)
  obtain ⟨p,z,f⟩ := times_spec _ _ _ _ e ((k-22)/2) (Nat.zero_le _) (by omega)
  obtain ⟨t,ht,ea,eq⟩ := ways_spec d a h eh
  obtain ⟨b,c,g⟩ := times_spec _ _ _ _ f t (Nat.zero_le _) (by omega)
  unfold attempt at g
  rw [ea,eq,show 22+2*((k-22)/2)=k by omega] at g
  dsimp only at g
  split at g
  · rename_i bad
    exact S.reject x hg h32 (S.fight_ok hs hv hv _ _) bad
  · contradiction

end Frame
end TwentyTwo.Dial
#print axioms TwentyTwo.Dial.Frame.tests
