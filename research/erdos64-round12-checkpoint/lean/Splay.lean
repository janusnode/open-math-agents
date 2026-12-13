import MatchGaps
/-!
# Separation of the private portions of two faces

Two 20-cycles coinciding exactly along r edges leave two arcs of length
20 minus r. Any connection between their private portions which avoids
the common interval must have length at least r. Use whichever endpoint
of the interval gives the shorter route back.
-/
open SimpleGraph Function
open Fin.NatCast
namespace Twenty.Ports.Run
variable {V : Type} {G : SimpleGraph V} {a b c : Ring V} {r n : ℕ}
variable {x y u v z w : V}

lemma forkBound (hg : Girth G) {l m : ℕ} (P : Span G x u v z l)
    (Q : Span G x y w z m) (hne : u≠y) : 20 ≤ l+m := by
  obtain ⟨hl,p,hp,h0,h1,_,he⟩ := P
  obtain ⟨hm,q,hq,g0,g1,_,ge⟩ := Q
  by_contra! h
  exact Path.fork hg hp hq (h0.trans g0.symm) (by rw [h1,g1];exact hne) hl hm h (he.trans ge.symm)

lemma distBack (a : Ring V) (i : Fin 20) (hi : 0 < i.val) (ha : Good G a) :
    Span G (a 0) (a 19) (flip a (0+↑(20-i.val:ℕ)-1)) (a i) (20-i.val) := by
  have h := ha.flip.span 0 (show 0<20-i.val by omega)
  have eq : flip a (0+↑(20-i.val : ℕ))=a i := by
    unfold flip
    rw [zero_add]
    apply congrArg a
    exact (by decide : ∀ i : Fin 20, -(↑(20-i.val : ℕ) : Fin 20)=i) i
  rw [eq] at h
  exact h

lemma distFwd (a : Ring V) (i : Fin 20) (hi : r < i.val) (ha : Good G a) :
    Span G (a ↑r) (a (↑r+1)) (a (i-1)) (a i) (i.val-r) := by
  have h := ha.span (↑r) (show 0 < i.val-r by omega)
  rw [← Nat.cast_add,Nat.add_sub_of_le hi.le,Fin.cast_val_eq_self] at h
  exact h

lemma parts (hg : Girth G) (h : Hub G a b r) {i j : Fin 20}
    (hi : r < i.val) (hj : r < j.val) (hn : n<r) (p : Span G (a i) u v (b j) n)
    (hnm : u ∉ Set.range a) : False := by
  have A := distFwd a i hi h.ga
  have B := distFwd b j hj h.gb
  rw [← h.he] at B
  have lb := forkBound hg (A.append p (fun e => hnm ⟨_,e⟩)) B h.after
  have C := distBack a i (by omega) h.ga
  have D := distBack b j (by omega) h.gb
  rw [← h.h0] at D
  have ub := forkBound hg (C.append p (fun e => hnm ⟨_,e⟩)) D h.before
  omega

theorem bridge (hg : Girth G) (h : Hub G a b r) (hr : 5≤r) (hr' : r≤6)
    (hc : Good G c) (sep : ∀ k : Fin 20, k.val≤r → a k ∉ Set.range c)
    (start stop : ℕ) (_hs : stop<20) (hlo : start ≤ stop) (hlen : stop ≤ start+4)
    (ha : c ↑start ∈ Set.range a) (hb : c ↑stop ∈ Set.range b) : False := by
  have cut (k : Fin 20) (e : a k ∈ Set.range c) : r<k.val :=
    lt_of_not_ge (fun hk => sep k hk e)
  obtain ⟨j,ej⟩ := hb
  have hj : r < j.val := by
    by_contra! hj
    have q := h.common hg (by omega) j.val hj
    rw [Fin.cast_val_eq_self] at q
    exact sep j hj ⟨_,(q.trans ej).symm⟩
  induction hlo using Nat.decreasingInduction with
  | self =>
    obtain ⟨i,ei⟩ := ha
    exact (cut i ⟨_,ei.symm⟩).not_ge (h.only hg (by omega) (by omega) (ei.trans ej.symm))
  | of_succ k hk ih =>
    by_cases z : c ↑(k+1:ℕ) ∈ Set.range a
    · exact ih (by omega) z
    obtain ⟨i,ei⟩ := ha
    have P := hc.span ↑k (show 0 < stop-k by omega)
    have e : (↑k : Fin 20)+↑(stop-k:ℕ)=↑stop := by
      rw [← Nat.cast_add,Nat.add_sub_of_le hk.le]
    rw [e,← ei,← ej] at P
    rw [Nat.cast_succ] at z
    exact parts hg h (cut i ⟨_,ei.symm⟩) hj (by omega) P z

end Twenty.Ports.Run
#print axioms Twenty.Ports.Run.bridge
