import G22Filter
import G22Mixed
import FourTurns22

open SimpleGraph
open Fin.NatCast
namespace TwentyTwo.Labels
variable {V : Type} {G : SimpleGraph V} {A B : Ring V}
  {f : Letter → V → V} {l m : Line}

lemma orient_alternating {z : ℕ} (h : Alternating (orient false l z)) : Alternating l := by
  intro i
  by_cases hz : z < 22
  · simpa [orient,slot,hz,← add_assoc] using h (i-↑z)
  · have e := h (↑z-(i+1))
    have e' : l (i+1) = 0 ↔ ¬l i = 0 := by
      simp only [orient,slot,if_neg hz,back, Bool.false_eq_true,if_false,sub_sub_cancel] at e
      rw [show (↑z : Index) - (↑z - (i+1) + 1) = i by abel] at e
      exact e
    tauto

lemma Orbit.liftAlt (o : Orbit false l m) (F : Face G false f A l) :
    ∃ r : Fin 6, ∃ B, Face G false f B (fun i => perm false r (m i)) ∧
      (Alternating (fun i => perm false r (m i)) → Alternating l) := by
  induction o with
  | start => exact ⟨0,A,F,id⟩
  | @move v _ z r ih =>
    obtain ⟨s,B,M,ha⟩ := ih
    obtain ⟨C,N⟩ := M.rebase z
    obtain ⟨t,ht⟩ : ∃ t : Fin 6, ∀ i, perm false t (perm false r i)=perm false s i :=
      (by decide : ∀ r s, ∃ t, ∀ i, perm false t (perm false r i)=perm false s i) r s
    refine ⟨t,C,?_⟩
    have e : (fun i => perm false t (perm false r (orient false v z i))) =
        orient false (fun i => perm false s (v i)) z := by
      funext i
      rw [ht]
      by_cases hz : z < 22 <;> simp [orient,hz,perm_back]
    rw [e]
    exact ⟨N,fun h => ha (orient_alternating h)⟩

instance (l : Line) : Decidable (Alternating l) := by unfold Alternating; infer_instance

def renamed (v : Word) (r : Fin 6) : Line := fun i => perm false r (read v i)

def scanRow (w v : Word) (z : ℕ) : Bool :=
  decide (∀ r : Fin 6,
    let n := renamed v r
    let q := (z >>> (40*r.val)) % 1099511627776
    if q=0 then Alternating n else inspectMixed false (read w) n q = true)

def scanRows (w : Word) : List Word → List ℕ → Bool
  | [], _ => true
  | _, [] => false
  | v::vs, z::zs => scanRow w v z && scanRows w vs zs

def Tested (w v : Word) : Prop := ∀ r : Fin 6,
    Alternating (renamed v r) ∨ ∃ q, inspectMixed false (read w) (renamed v r) q = true

lemma scan_sound {w v : Word} {vs : List Word} {zs : List ℕ} (h : scanRows w vs zs = true)
    (hv : v ∈ vs) : Tested w v := by
  induction vs generalizing zs with
  | nil => simp at hv
  | cons b bs ih =>
    cases zs with
    | nil => simp [scanRows] at h
    | cons z zs =>
      rw [scanRows,Bool.and_eq_true] at h
      rcases List.mem_cons.mp hv with rfl|hv
      · intro r
        have hh := of_decide_eq_true h.1 r
        dsimp only at hh
        split at hh
        · exact .inl hh
        · exact .inr ⟨_,hh⟩
      · exact ih h.2 hv

def exceptional : List Word :=
  [[0,1,0,1,0,1,0,1,0,1,0,2,0,1,0,2,0,2,0,1,0,2],
   [0,1,0,1,0,1,0,1,0,2,0,1,0,2,0,2,0,2,0,1,0,2],
   [0,1,0,1,0,1,0,1,0,2,0,2,0,1,0,2,0,1,0,2,0,2]]

abbrev Across := ∀ w ∈ exceptional, ∀ v ∈ (survivors false).tail, Tested w v

theorem exception_turns (w : Word) (e : w ∈ exceptional) : FourTurns (read w) := by
  simp only [exceptional,List.mem_cons,List.not_mem_nil,or_false] at e
  rcases e with rfl|rfl|rfl <;> decide

variable [Fintype V] [DecidableRel G.Adj]

theorem Face.no_exception (H : Face G false f A l) (hd : ∀ x, G.degree x=3) (hg : Girth G)
    (odd : ∀ n : ℕ, 1 ≤ n → ¬cycleGraph (2*n+1) ⊑ G) (all : Census false)
    (across : Across) (no : ¬Solved G) (nt : ¬Tiling G) : letters l ∉ exceptional := by
  intro hx
  have turns := exception_turns (letters l) hx
  rw [read_letters] at turns
  apply no
  apply H.four turns hd hg odd
  intro a ha i
  obtain ⟨v,F⟩ := H.U.face hd ha
  obtain ⟨m,g,C,o,M,mem⟩ := F.filtered hd hg odd all no
  have allowed : letters m ∈ (survivors false).tail := by
    rcases List.mem_cons.mp mem with hw|hw
    · apply False.elim
      apply nt
      apply M.tiling _ hd
      rw [hw]
      decide
    · exact hw
  obtain ⟨r,B,K,keep⟩ := o.liftAlt F
  have e := across _ hx _ allowed r
  unfold renamed at e
  rw [read_letters,read_letters] at e
  rcases e with a0|⟨q,ok⟩
  · have he (j : Index) : a (j+1) = f 0 (a j) ↔ v j = 0 := by
      rw [← F.step]
      exact (H.U.inj _).eq_iff
    rw [he i,show i+2=i+1+1 by abel,ne_eq,he (i+1)]
    exact keep a0 i
  · have no32 : ¬ cycleGraph 32 ⊑ G := fun h => no ⟨5,by decide,h⟩
    exact (no ⟨6,by decide,H.mixedStarCode K hg hd odd no32 ok⟩).elim

end TwentyTwo.Labels
