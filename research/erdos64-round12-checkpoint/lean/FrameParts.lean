import FrameCheck
namespace Twenty.Framed.Check

def Segment (t : Bool) (w u : Tagged) (j : ℕ) (A : Entry) (k : ℕ) : Prop :=
  ∀ r : Fin 16, ∀ e : Bool,
    let i := 16*k+r.val
    let v : Tagged := ((rotate u i).1.take (20+2*j), e)
    cyclic v = true →
    let q := extra t w v (A.read i e)
    bad q = true ∨ q.1 = List.replicate 20 1 ∨ q.1 = List.replicate 20 2

instance (t : Bool) (w u : Tagged) (j : ℕ) (A : Entry) (k : ℕ) :
    Decidable (Segment t w u j A k) := by unfold Segment; infer_instance

theorem combine {t : Bool} {w u : Tagged} {j : ℕ} {A : Entry}
    (h : ∀ k : Fin 8, Segment t w u j A k.val) : Row t w u 128 j A := by
  intro i e
  have z := h ⟨i.val/16,by omega⟩ ⟨i.val%16,by omega⟩ e
  dsimp only at z
  rw [show 16*(i.val/16)+i.val%16=i.val by omega] at z
  exact z

end Twenty.Framed.Check
