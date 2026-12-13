import DuoSpin22
import FourArc22
import RimOne22
/-!
# Two-edge transitivity and unique four-edge completion

The first two ears agree along the radial edge. If they agree on
three edges, comparison with an even rotation forces a repeated
four-edge segment. Thus they agree for exactly one or two edges.
A different schedule of ears works for each possibility.
-/
open SimpleGraph Function
open Fin.NatCast
namespace TwentyTwo
variable {V : Type} {G : SimpleGraph V} {a : Ring V} {B : Fin 22 → Ring V}
variable {f : Ring V → Bool} [Fintype V] [DecidableRel G.Adj]

namespace Double

lemma adjacent (h : Corona G a B) (H : Calm G) : B 0 1=B 2 19 := by
  have p := h.atPos 0
  have q := h.atPos 2
  exact third_eq H.hd
    (show G.Adj (a 2) (a 1) from (h.base.step 1).symm)
    (show G.Adj (a 2) (a 3) from h.base.step 2)
    p.rightAdj q.leftAdj (h.base.inj.ne (by decide)) p.top' p.top q.bot q.bot'

lemma shortTurn (h : Corona G a B) (H : Calm G) (z : Tag G f)
    (l : B 0 1=B 2 19) (m : B 0 2=B 2 18) : B 0 3≠B 2 17 := by
  intro r
  obtain ⟨g,_,e⟩ := h.rotate H 2 (by decide)
  obtain ⟨v,ep⟩ := H.spins _ (h.atPos 0).good 16 (by decide)
  obtain ⟨w,eq⟩ := H.spins _ (h.atPos 0).good 6 (by decide)
  let F := g.symm.trans w
  let D := v.trans g
  have k (i : Fin 22) : F (B 2 i)=B 0 (i+6) := by
    have u : g (B 0 i)=B 2 i := e 0 i
    change w (g.symm (B 2 i))=_
    rw [← u,g.symm_apply_apply,eq]
  have j (i : Fin 22) : D (B 0 i)=B 2 (i+16) := by
    change g (v (B 0 i))=_
    rw [ep,e]
    rfl
  have d : B 0 0=B 2 20 := (h.atPos 0).r.trans (h.atPos 2).l.symm
  let y := F.symm.trans D
  have p (u : Fin 22) (w' : B 0 u=B 2 (20-u)) :
      y (B 0 (20-u+6))=B 2 (u+16) := by
    change D (F.symm (B 0 (20-u+6)))=_
    rw [← k,F.symm_apply_apply,← w',j]
  have b1 : y (B 0 1)=B 0 1 := (p 3 r).trans l.symm
  have b2 : y (B 0 2)=B 0 2 := (p 2 m).trans m.symm
  have b3 : y (B 0 3)=B 0 3 := (p 1 l).trans r.symm
  have b4 : B 0 4=B 2 16 :=
    (z.rigid (h.atPos 0).good.shift y b1 b2 b3).symm.trans (p 0 d)
  have w' := H.u _ _ (h.atPos 0).good (h.atPos 2).good.mirror d l m r b4
  have out : B 0 21=B 2 21 := congrFun w' 21
  rw [(h.atPos _).m,(h.atPos _).m] at out
  exact h.base.inj.ne (by decide : (0:Fin 22)+1≠2+1) out

lemma joins (h : Corona G a B) (H : Calm G) (z : Tag G f) :
    Joins G B 1 ∨ Joins G B 2 := by
  have u := adjacent h H
  have e (i : Fin 22) : B i 0=B (i+2) 20 := (h.atPos i).r.trans (h.atPos (i+2)).l.symm
  have l (i : Fin 22) : B i 21≠B (i+2) 21 := by
    rw [(h.atPos i).m,(h.atPos (i+2)).m]
    exact h.base.inj.ne ((by decide : ∀ i : Fin 22, i+1≠i+2+1) i)
  by_cases m : B 0 2=B 2 18
  · have ne := shortTurn h H z u m
    right
    refine ⟨by decide,by decide,fun i hi => ?_⟩
    have v : B i 2=B (i+2) 18 := by simpa only [zero_add,add_comm 2 i] using h.move H i hi m
    have w : B i 3≠B (i+2) 17 := by simpa only [zero_add,add_comm 2 i] using h.moveNe H i hi ne
    exact ⟨(h.atPos i).good,(h.atPos (i+2)).good.mirror,e i,v,l i,w⟩
  left
  refine ⟨by decide,by decide,fun i hi => ?_⟩
  have v : B i 1=B (i+2) 19 := by simpa only [zero_add,add_comm 2 i] using h.move H i hi u
  have w : B i 2≠B (i+2) 18 := by simpa only [zero_add,add_comm 2 i] using h.moveNe H i hi m
  exact ⟨(h.atPos i).good,(h.atPos (i+2)).good.mirror,e i,v,l i,w⟩

end Double

theorem Duo.uniqueFour (T : Duo G) (hd : ∀ x, G.degree x=3)
    (hg : Girth G) (hb : G.IsBipartite) (nt : ¬Tri G) (U : Unique4 G) :
    cycleGraph 32 ⊑ G ∨ cycleGraph 128 ⊑ G := by
  by_cases h32 : cycleGraph 32 ⊑ G
  · exact .inl h32
  right
  obtain ⟨f,z⟩ := Double.tags T hd nt
  obtain ⟨k,c⟩ := z.color T
  have R := z.spins T U
  have H : Calm G := ⟨hd,hg,Scope.odd_free hb 11 (by decide),h32,R,U⟩
  obtain ⟨a,B,h⟩ := c.corona T R nt
  rcases Double.joins h H z with b|b
  · exact h.rim H b hb Rim.scheduleOne
  · exact h.rim H b hb Rim.schedule

end TwentyTwo
#print axioms TwentyTwo.Duo.uniqueFour
