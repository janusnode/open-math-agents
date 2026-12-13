import CubicBar
/-!
# Two-arc transitivity without three-arc transitivity

Choose one orbit of oriented three-edge paths to transport the ordering
across a pointed edge. Transporting twice either always preserves the
order or always exchanges the two other neighbors.
-/
open SimpleGraph Function
namespace Twenty.Compass
open Dial
variable {V : Type} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]

def pmode (δ : Bool) := if δ then Mode.twisted else Mode.pair

private def phase (p : Phase) (a : Fan G) := if p.1 then a.sw else a

private theorem makePair (hd : ∀ x, G.degree x=3) (hp : Pairs G) (t : Fan G → Fan G)
    (nat : ∀ a (g : G ≃g G), (t a).map g=t (a.map g))
    (point : ∀ a, (t a).x=a.y) (tog : ∀ a, t a.sw=(t a).sw)
    (δ : Bool) (square : ∀ a, t (t a)=if δ then a.sw else a) :
    Result G (pmode δ) := by
  have M : Machine G (pmode δ) (fun a : Fan G => a.x) (fun a => a.y)
      Fan.rot t phase := by
    refine ⟨fun _ => rfl,?_,fun _ => rfl,?_,?_,?_,fun _ => rfl,?_,fun a => a.e,point,
      fun a => a.yp,?_,?_⟩
    · intro a
      rw [square]
      cases δ <;> rfl
    · rintro ⟨p,q⟩ ⟨u,v⟩ a
      cases p <;> cases u <;> rfl
    · rintro ⟨p,q⟩ a
      cases p <;> cases δ
      · rfl
      · rfl
      · exact tog a
      · exact tog a
    · rintro ⟨p,q⟩ a
      cases p <;> cases δ <;> rfl
    · rintro ⟨p,q⟩ a
      cases p <;> rfl
    · intro a b e f
      rcases Fan.pair hd e f with k|k
      · exact ⟨(false,false),by cases δ <;> rfl,k.symm⟩
      · exact ⟨(true,false),by cases δ <;> rfl,congrArg Fan.sw k.symm⟩
    · intro a b
      obtain ⟨g,e⟩ := hp a b
      refine ⟨fun q => q.map g,e,fun _ => rfl,fun u => nat u g,?_⟩
      rintro u ⟨p,q⟩
      cases p <;> rfl
  exact M.result hd (fan_onto hd)

theorem pairCase (hd : ∀ x, G.degree x=3) (hp : Pairs G) (no : ¬Triples G) :
    ∃ δ, Result G (pmode δ) := by
  obtain ⟨sep,j,hj,rel,unique⟩ := selector (Bar.f (G:=G)) Bar.B Bar.Related
    Bar.equivalence (fun _ => rfl) (fun _ => rfl) (fun _ _ => Bar.Related.B)
    (Bar.extend hd) (Bar.pair hd) (Bar.related_or hd hp) no
  let t (a) := (j a).b
  have point (a) : (t a).x=a.y := by
    change (j a).b.x=a.y
    rw [← (j a).y,hj]
  have point' (a) : (t a).y=a.x := by
    change (j a).b.y=a.x
    rw [← (j a).x,hj]
  have nat (a) (g : G ≃g G) : (t a).map g=t (a.map g) := by
    have z := unique a ((j a).map g) ⟨g,rfl⟩
    change j ((j a).f.map g)=_ at z
    rw [hj] at z
    exact congrArg Bar.b z.symm
  have tog (a : Fan G) : t a.sw=(t a).sw := by
    rcases Fan.pair hd (a:=t a.sw) (b:=t a)
      ((point a.sw).trans (point a).symm) ((point' a.sw).trans (point' a).symm) with k|k
    · have val : j a.sw=(j a).L := Bar.equal (by change _=(j a).f.sw; rw [hj,hj]) k
      have z := (rel a a.sw).rev
      rw [val] at z
      exact (sep (j a).rev z).elim
    · exact k
  by_cases yes : ∀ a, t (t a)=a
  · exact ⟨false,makePair hd hp t nat point tog false yes⟩
  push Not at yes
  obtain ⟨a,ha⟩ := yes
  have q : t (t a)=a.sw := (Fan.pair hd ((point (t a)).trans (point' a))
    ((point' (t a)).trans (point a))).resolve_left ha
  refine ⟨true,makePair hd hp t nat point tog true ?_⟩
  intro b
  obtain ⟨g,rfl⟩ := hp a b
  rw [← nat,← nat,q]
  rfl

end Twenty.Compass
#print axioms Twenty.Compass.pairCase
