import DuoUnique22
import TriComplete22
/-!
# Transitivity restricted to paths occurring on shortest cycles

If three-edge overlaps occur, transitivity and four-edge uniqueness
allow both forward extensions at every occurring three-edge path.
Otherwise the two-edge overlaps already give ears, and consecutive
ears can share at most two radial edges.
-/
open SimpleGraph Function
open Fin.NatCast
namespace TwentyTwo
variable {V : Type} {G : SimpleGraph V} {a b c : Ring V} {B : Fin 22 → Ring V}

def Unique3 (G : SimpleGraph V) : Prop :=
  ∀ a b : Ring V, Good G a → Good G b →
    a 0=b 0 → a 1=b 1 → a 2=b 2 → a 3=b 3 → a=b

def Unique2 (G : SimpleGraph V) : Prop :=
  ∀ a b : Ring V, Good G a → Good G b → a 0=b 0 → a 1=b 1 → a 2=b 2 → a=b

lemma Tri.duo (T : Tri G) : Duo G := by
  intro a b ga gb
  obtain ⟨g,p,q,r,_⟩ := T a b ga gb
  exact ⟨g,p,q,r⟩

lemma Tri.ears (T : Tri G) (u : Unique3 G) (n : ¬Unique2 G) : AllEars G := by
  intro a ga
  unfold Unique2 at n
  push Not at n
  obtain ⟨p,q,gp,gq,p0,p1,p2,ne⟩ := n
  obtain ⟨g,e0,e1,e2,e3⟩ := T _ _ gp ga
  have x := (congrArg g p0.symm).trans e0
  have y := (congrArg g p1.symm).trans e1
  have z := (congrArg g p2.symm).trans e2
  have h : g (q 3)≠a 3 :=
    fun t => ne (u _ _ gp gq p0 p1 p2 (g.injective (e3.trans t.symm)))
  refine ⟨_,(gq.map g).atIndex 2,z,y,x,h,?_⟩
  intro k
  have w := u _ _ ((gq.map g).atIndex 21) (ga.atIndex 21) k x y z
  exact h (congrFun w 4)

lemma Tri.switch3 (T : Tri G) (u : Unique4 G) (n : ¬Unique3 G)
    (ga : Good G a) : ∃ b, Good G b ∧ b 0=a 0 ∧ b 1=a 1 ∧ b 2=a 2 ∧ b 3=a 3 ∧ b 4≠a 4 := by
  unfold Unique3 at n
  push Not at n
  obtain ⟨p,q,gp,gq,p0,p1,p2,p3,ne⟩ := n
  obtain ⟨g,e0,e1,e2,e3⟩ := T _ _ gp ga
  by_cases t : g (p 4)=a 4
  · exact ⟨_,gq.map g,(congrArg g p0.symm).trans e0,(congrArg g p1.symm).trans e1,
      (congrArg g p2.symm).trans e2,(congrArg g p3.symm).trans e3,
      fun v => ne (u _ _ gp gq p0 p1 p2 p3 (g.injective (t.trans v.symm)))⟩
  exact ⟨_,gp.map g,e0,e1,e2,e3,t⟩

lemma Tri.ears3 (T : Tri G) (u : Unique4 G) (n : ¬Unique3 G) : AllEars G := by
  intro a ga
  obtain ⟨b,gb,b0,b1,b2,b3,b4⟩ := T.switch3 u n (ga.atIndex 3).flip
  obtain ⟨c,gc,c0,c1,c2,c3,c4⟩ := T.switch3 u n (gb.atIndex 4).flip
  exact ⟨_,gc.atIndex 3,c3.trans b1,c2.trans b2,c1.trans b3,fun e => c4 (e.trans b0.symm),
    fun e => b4 (c0.symm.trans e)⟩

variable [Fintype V] [DecidableRel G.Adj]

lemma Tri.extend3 (T : Tri G) (u : Unique4 G) (n : ¬Unique3 G)
    (hd : ∀ x, G.degree x=3) (ga : Good G a) {x : V}
    (ax : G.Adj (a 3) x) (nx : x≠a 2) :
    ∃ b, Good G b ∧ b 0=a 0 ∧ b 1=a 1 ∧ b 2=a 2 ∧ b 3=a 3 ∧ b 4=x := by
  by_cases e : x=a 4
  · exact ⟨a,ga,rfl,rfl,rfl,rfl,e.symm⟩
  obtain ⟨b,gb,b0,b1,b2,b3,ne⟩ := T.switch3 u n ga
  exact ⟨b,gb,b0,b1,b2,b3,third_eq hd (show G.Adj (a 3) (a 2) from (ga.step 2).symm)
    (show G.Adj (a 3) (a 4) from ga.step 3)
    (b3 ▸ gb.step 3) ax (ga.inj.ne (by decide))
    (by rw [← b2];exact gb.inj.ne (by decide)) ne nx e⟩

lemma Tetra.corner (T : Tetra G) (n : ¬Unique3 G) (H : Calm G) (ga : Good G a) :
    ∃ b c, Corner G a b c := by
  obtain ⟨b,l,_⟩ := (T.tri.ears3 H.u n).leg ga
  have ad : G.Adj (b 0) (a 21) := l.e.symm ▸ (ga.step 21).symm
  obtain ⟨d,gd,_,d1,d2,d3,d4⟩ := T.tri.extend3 H.u n H.hd (l.good.atIndex 19) ad l.ne.symm
  change d 1=b 20 at d1
  change d 2=b 21 at d2
  change d 3=b 0 at d3
  have ad' : G.Adj (d 4) (a 20) := d4.symm ▸ (ga.step 20).symm
  have ne : a 20≠d 3 := by rw [d3,l.e]; exact ga.inj.ne (by decide)
  obtain ⟨f,gf,f0,f1,f2,f3,f4⟩ := T.tri.extend3 H.u n H.hd gd.shift ad' ne
  have z : f 1=b 21 := f1.trans d2
  refine ⟨b,_,ga,l,⟨gf.atIndex 2,f2.trans (d3.trans l.e),f3.trans d4,f4,?_⟩,
    z.symm,(f0.trans d1).symm⟩
  change f 1≠a 1
  rw [z,← l.e1]
  exact l.good.inj.ne (by decide)

lemma Tetra.corners (T : Tetra G) (n : ¬Unique3 G) (H : Calm G) (ga : Good G a) :
    Corners G a := by
  obtain ⟨b,c,j⟩ := T.corner n H ga
  obtain ⟨d,gd,h⟩ := j.aligned
  have align (e) (ge : Good G e) : Aligned G e :=
    Faces.aligned (T.map H.u gd ge) h
  exact fun i _ => ⟨align _ (ga.atIndex (i+2)),fun _ l _ => align _ l.good.flip⟩

lemma Corona.three (h : Corona G a B) (H : Calm G) (u : Unique3 G) :
    Joins G B 1 ∨ Joins G B 2 := by
  have v := Double.adjacent h H
  have e (i : Fin 22) : B i 0=B (i+2) 20 := (h.atPos i).r.trans (h.atPos (i+2)).l.symm
  have l (i : Fin 22) : B i 21≠B (i+2) 21 := by
    rw [(h.atPos i).m,(h.atPos (i+2)).m]
    exact h.base.inj.ne ((by decide : ∀ i : Fin 22, i+1≠i+2+1) i)
  by_cases m : B 0 2=B 2 18
  · right
    have ne : B 0 3≠B 2 17 := fun s =>
      l 0 (congrFun (u _ _ (h.atPos 0).good (h.atPos 2).good.mirror (e 0) v m s) 21)
    refine ⟨by decide,by decide,fun i hi => ?_⟩
    have a : B i 2=B (i+2) 18 := by simpa only [zero_add,add_comm 2 i] using h.move H i hi m
    have b : B i 3≠B (i+2) 17 := by simpa only [zero_add,add_comm 2 i] using h.moveNe H i hi ne
    exact ⟨(h.atPos i).good,(h.atPos (i+2)).good.mirror,e i,a,l i,b⟩
  left
  refine ⟨by decide,by decide,fun i hi => ?_⟩
  have a : B i 1=B (i+2) 19 := by simpa only [zero_add,add_comm 2 i] using h.move H i hi v
  have b : B i 2≠B (i+2) 18 := by simpa only [zero_add,add_comm 2 i] using h.moveNe H i hi m
  exact ⟨(h.atPos i).good,(h.atPos (i+2)).good.mirror,e i,a,l i,b⟩

theorem Tetra.nonunique (T : Tetra G) (hd : ∀ x, G.degree x=3)
    (hg : Girth G) (hb : G.IsBipartite) (n : ¬Unique2 G) :
    cycleGraph 32 ⊑ G ∨ cycleGraph 64 ⊑ G ∨ cycleGraph 128 ⊑ G := by
  by_cases h32 : cycleGraph 32 ⊑ G
  · exact .inl h32
  right
  have odd := Scope.odd_free hb 11 (by decide)
  by_cases u : Unique4 G
  · right
    have H : Calm G := ⟨hd,hg,odd,h32,(T.axes u).spins,u⟩
    have ex : ∃ a, Good G a := by
      by_contra! r
      exact n (fun a _ ga => (r a ga).elim)
    obtain ⟨a,ga⟩ := ex
    by_cases v : Unique3 G
    · obtain ⟨B,h⟩ := (T.tri.ears v n).corona ga
      rcases h.three H v with b|b
      · exact h.rim H b hb Rim.scheduleOne
      · exact h.rim H b hb Rim.schedule
    obtain ⟨B,h⟩ := (T.tri.ears3 u v).corona ga
    exact h.cycle H (T.corners v H ga) hb
  exact .inl ((T.multiple hd hg odd u).resolve_left h32)

end TwentyTwo
#print axioms TwentyTwo.Tetra.nonunique
