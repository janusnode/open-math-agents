import TurnTree
open SimpleGraph
namespace TwentyTwo.Dial.Turn
def Routes (ms : List ℕ) : Prop := ∀ m ∈ ms, Denied .dart (raw 22 m 0)

theorem last : Routes [] := by intro m h; cases h

theorem step {m : ℕ} {ms : List ℕ} (h : Denied .dart (raw 22 m 0)) (k : Routes ms) :
    Routes (m::ms) := by
  intro a ha
  rcases List.mem_cons.mp ha with rfl|l
  · exact h
  exact k _ l

theorem union {s : List ℕ} {t : List (List ℕ)} (h : Routes s) (k : Routes t.flatten) :
    Routes (s::t).flatten := by
  intro a ha
  rcases List.mem_append.mp ha with l|l
  · exact h _ l
  exact k _ l

theorem rotate_eq (cov : Covered []) (hs : Routes pages.flatten)
    {x : Text} (n : x.length=22) (A : Arena .dart (Signed x)) :
    x.rotate 2=x := by
  by_contra h
  obtain ⟨y,r⟩ := first_of (x:=x) ⟨n,h,⟨A⟩⟩
  obtain ⟨m,hm,rfl⟩ := cov r List.nil_prefix
  obtain ⟨B⟩ := r.1.2.2
  exact hs m hm B

theorem periodic (cov : Covered []) (hs : Routes pages.flatten)
    {V F : Type} {G : SimpleGraph V} {π : F → V} {R T : Op F} {H : Phase → Op F}
    (x : F) (S : Frame G .dart π R T H)
    (hg : Girth G) (odd : ∀ m : ℕ, 1 ≤ m → ¬cycleGraph (2*m+1) ⊑ G)
    (n32 : ¬cycleGraph 32 ⊑ G) (n64 : ¬cycleGraph 64 ⊑ G) (n128 : ¬cycleGraph 128 ⊑ G)
    (w : Word) (len : w.w.length=22) (ho : ok .dart w.h) (c : Closed R T H w)
    (j : Fin 22) : w.w[j.val]?.getD false = w.w[(j+2).val]?.getD false := by
  have e : w = Signed w.w := by
    cases w
    change _ = zero at ho
    simpa [Signed] using ho
  have k : Closed R T H (Signed w.w) := e ▸ c
  have eq := rotate_eq cov hs len ⟨V,F,G,π,R,T,H,x,S,hg,odd,n32,n64,n128,k⟩
  have y := List.getElem?_rotate (n:=2) (l:=w.w) (m:=j.val) (by rw [len];exact j.isLt)
  rw [eq,len] at y
  rw [y,Fin.val_add]
  rfl
end TwentyTwo.Dial.Turn
#print axioms TwentyTwo.Dial.Turn.periodic
