import DialSimple
/-!
# Certifying a simultaneous set of substitutions

Each block consists of the turns on either side of an edge, followed by
a fixed spacer. Its alternate instruction detours around a 22-cycle.
The table accompanying a construction assigns to every pair of blocks
a certified representative up to rotation and phase.
-/
namespace TwentyTwo.Dial

abbrev Slots := List (ℕ × Text)

def block (d : Mode) (u : Word) (s : ℕ × Text) : Word × Word :=
  match variant d u s.1 with
  | ⟨a::b::x,(false,false)⟩ =>
    (join d ⟨[!a,!b],zero⟩ ⟨s.2,zero⟩,join d (detour d (!a) (!b) x) ⟨s.2,zero⟩)
  | _ => (empty,empty)

def pieces (d : Mode) (u : Word) (ss : Slots) : Blocks :=
  ss.map (block d u)

def Stables (d : Mode) (u : Word) (ws : List Word) := ∀ w ∈ ws, Stable d u w

variable {d : Mode} {u w : Word} {ws : List Word}

theorem Stables.nil : Stables d u [] := by simp [Stables]

theorem Stables.cons (s : Stable d u w) (rest : Stables d u ws) : Stables d u (w::ws) := by
  intro v hv
  rcases List.mem_cons.mp hv with rfl|h
  · exact s
  · exact rest _ h

lemma Arena.same (A : Arena d u) (ss : Slots) (z : Word × Word) (h : z ∈ pieces d u ss) :
    value A.R A.T A.H z.1=value A.R A.T A.H z.2 := by
  obtain ⟨s,_,rfl⟩ := List.mem_map.mp h
  have t := A.S.variant_ok A.start s.1
  unfold block
  split
  · rename_i a b x e
    rw [e] at t
    simp only [A.S.join_value]
    rw [A.S.detour_value]
    simpa only [Bool.not_not,zero] using t
  · rfl

def ticket (d : Mode) (ws : List Word) (w : Word) (p : ℕ) :=
  let h := flag p
  let j := p/4%64
  let k := p/256%16
  decide (j < w.w.length ∧ ws[k]?=some (rot d (mirror d w h) j))

def inspectPairs (d : Mode) (ws : List Word) (zs : Blocks) (q : ℕ) :=
  (List.range zs.length).all fun i =>
    (List.range zs.length).all fun j =>
      let w := weave d zs (duo i j)
      if i=j then decide (2 ≤ w.w.length ∧ w.w.length < 44)
      else if i < j then ticket d ws w (q >>> (12*(i*zs.length+j))) else true

lemma ticket_ok (a : Stables d u ws) {p : ℕ} (t : ticket d ws w p=true) : Stable d u w := by
  have h := of_decide_eq_true t
  apply Stable.mirror_back (flag p)
  apply Stable.rot_back (p/4%64)
  · simpa only [mirror,mask_len] using h.1
  exact a _ (List.mem_of_getElem? h.2)

lemma pairs_ok (a : Stables d u ws) {zs : Blocks} {q : ℕ}
    (h : inspectPairs d ws zs q=true) (i j : ℕ) (ij : i ≤ j) (hj : j < zs.length) :
    Stable d u (weave d zs (duo i j)) := by
  have t := List.all_eq_true.mp (List.all_eq_true.mp h i (List.mem_range.mpr (by omega))) j
    (List.mem_range.mpr hj)
  dsimp only at t
  rcases ij.eq_or_lt with hij|hij
  · rw [if_pos hij] at t
    have b := of_decide_eq_true t
    exact Stable.short b.1 b.2
  rw [if_neg hij.ne,if_pos hij] at t
  exact ticket_ok a t

theorem deny_star (ss : Slots) (a : Stables d u ws) {q : ℕ}
    (h : inspectPairs d ws (pieces d u ss) q=true)
    (e : weave d (pieces d u ss) allOff=u)
    (s : (weave d (pieces d u ss) allOn).w.length=128) : Denied d u := by
  intro A
  have hc (f) : Closed A.R A.T A.H (weave d (pieces d u ss) f) := by
    change value A.R A.T A.H _=1
    rw [A.S.weave_value (A.same ss) f allOff,e]
    exact A.start
  apply A.finish (hc allOn) _ (Or.inr s)
  apply A.S.swarm _ (A.same ss)
  exact fun i j hij hj => pairs_ok a h i j hij hj A (hc _) _

def letters : ℕ → ℕ → Text
  | 0,_ => []
  | n+1,k => decide (k%2=1)::letters n (k/2)

def raw (n k h : ℕ) : Word := ⟨letters n k,flag h⟩

end TwentyTwo.Dial
#print axioms TwentyTwo.Dial.deny_star
