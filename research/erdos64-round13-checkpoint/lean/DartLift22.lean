import DartFrame22
/-!
# Lift every shortest cycle to a closed word

Starting with the dart from vertex zero to vertex one, record the chosen
sign of every turn. The last step is the original dart. Transitivity
turns this return into a word identity. Thus a classification of the
identities controls the turn sequence on every shortest cycle.
-/
open SimpleGraph Function
open Fin.NatCast
namespace TwentyTwo.Single
open TwentyTwo.Dial

variable {V : Type} {G : SimpleGraph V} {f : Ring V → Bool}
variable [Fintype V] [DecidableRel G.Adj]

theorem Coloring.lift (h : Coloring G f) (T : Ports.ArcTrans G)
    (hd : ∀ x, G.degree x=3) (nt : ¬Duo G) :
    ∃ (F : Type) (π : F → V) (R U : Dial.Op F) (H : Dial.Phase → Dial.Op F),
      Function.Surjective π ∧ Dial.Frame G .dart π R U H ∧
      ((∀ w : Dial.Word, w.w.length=22 → Dial.ok .dart w.h → Dial.Closed R U H w →
         ∀ j : Fin 22, w.w[j.val]?.getD false = w.w[(j+2).val]?.getD false) →
       ∀ a, Good G a → ∀ i : Fin 22, f (atIndex a (i+2))=f (atIndex a i)) := by
  obtain ⟨R,U,M,rev,pick⟩ := h.frame T hd nt
  refine ⟨Arrow G,Arrow.x,R,U,fun _ => 1,?_,M,?_⟩
  · intro x
    obtain ⟨y,e⟩ := (G.degree_pos_iff_exists_adj x).mp (by rw [hd];decide)
    exact ⟨⟨x,y,e⟩,rfl⟩
  intro words a ga i
  let dart (j : Fin 22) : Arrow G := ⟨a (j+1),a j,(ga.step j).symm⟩
  let sign (j : Fin 22) := f (atIndex a j)
  let w := List.ofFn sign
  have step (j : Fin 22) : dart j ⬝ᵣ Dial.turn R (sign j) ⬝ᵣ U=dart (j+1) := by
    have m : Arrow.Picks f (sign j) (dart j) (dart (j+1)).reverse := by
      refine ⟨rfl,_,ga.atIndex j,?_,?_,?_,rfl⟩
      · simp only [atIndex,dart,zero_add]
      · simp only [atIndex,dart,add_comm (1:Fin 22) j]
      · simp only [atIndex,dart,Arrow.reverse,add_assoc,
          show (1:Fin 22)+1=2 by decide,add_comm (2:Fin 22) j]
    rw [(pick _ _).unique m h,rev]
    rfl
  have len : w.length=22 := by simp [w]
  have along (n : ℕ) (hn : n ≤ 22) :
      dart 0 ⬝ᵣ draw R U (w.take n)=dart ↑n := by
    induction n with
    | zero => simp [draw]
    | succ n ih =>
      have lt : n<w.length := by omega
      have get : w[n]=sign ↑n := by
        simp only [w,List.getElem_ofFn]
        congr 1
        apply Fin.ext
        rw [Fin.val_natCast,Nat.mod_eq_of_lt (by omega)]
      rw [List.take_succ_eq_append_getElem lt,draw_append,draw,draw,mul_one,
          act_mul,act_mul,ih (by omega),get,step,Nat.cast_succ]
  have back := along 22 le_rfl
  rw [List.take_of_length_le len.le,show (↑(22:ℕ):Fin 22)=0 by decide] at back
  have closed := M.globalize (dart 0) w zero back
  have code (j : Fin 22) : w[j.val]?.getD false=sign j := by
    rw [List.getElem?_eq_getElem (show j.val < w.length by rw [len];exact j.isLt)]
    simp only [w,Option.getD_some,List.getElem_ofFn,Fin.eta]
  have e := words ⟨w,zero⟩ len rfl closed i
  exact (code (i+2)).symm.trans (e.symm.trans (code i))
end TwentyTwo.Single
#print axioms TwentyTwo.Single.Coloring.lift
