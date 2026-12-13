import DuoSafety22
/-!
# Closing the four exceptional binary words

Two adjacent secured cycles suffice for the shortest-cycle chain.
All guard tests are computed in the kernel over rotations, reversals,
and complements of the four words, with separate checks for periodic
words. A failed guard would contradict one of the local compatibility
conditions used in the tests.
-/
open SimpleGraph
open Fin.NatCast
namespace TwentyTwo.Double
variable {k : Bool} {w : W}

lemma Occurs.forbid (O : Occurs k w) (C : Spectrum) (i j p q x y z : ℕ)
    (sum : x+y+z=12) (hx : x≤10) (hy : y≤10) (hz : z≤10)
    (u : Hit (turn k w i) (turn k w j) x)
    (l : Hit (wind k (turn k w i)) (turn k w p) y)
    (r : Hit (wind k (turn k w j)) (turn k w q) z)
    (lp : TestBoth k w (turn k w p)) (bi : TestBoth k w (turn k w i)) : False := by
  obtain ⟨V,G,n,a',f,a,S,g,rfl⟩ := O
  obtain ⟨b,gb,eb⟩ := S.realize g i
  obtain ⟨c,gc,ec⟩ := S.realize g j
  obtain ⟨h,gh,eh⟩ := S.realize g p
  obtain ⟨t,gt,et⟩ := S.realize g q
  rw [← eb,← ec] at u
  obtain ⟨d,mid,ed⟩ := S.hub gb gc u
  rw [← eb,← eh,← S.color.winged gb] at l
  rw [← ec,← et,← ed,← S.color.winged mid.gb] at r
  obtain ⟨A,L,ea⟩ := S.hub gb.wing gh l
  obtain ⟨D,R,_⟩ := S.hub mid.gb.wing gt r
  have sa := S.secureBy C g L.gb (by rw [ea,eh];exact lp)
  have sb := S.secureBy C g gb (by rw [eb];exact bi)
  exact S.no64 (S.tiny.sideChain sa sb S.degree mid L R u.size.1 l.size.1 r.size.1 sum hx hy hz)

private theorem first (C : Spectrum) (O : Occurs false (bitsOf 2786640)) : False :=
  O.forbid C 6 0 7 3 2 3 7 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private theorem second (C : Spectrum) (O : Occurs false (bitsOf 3245616)) : False :=
  O.forbid C 2 6 4 0 4 3 5 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private theorem third (C : Spectrum) (O : Occurs false (bitsOf 3901296)) : False :=
  O.forbid C 0 3 3 0 3 7 2 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private theorem fourth (C : Spectrum) (O : Occurs false (bitsOf 2794836)) : False :=
  O.forbid C 4 5 7 1 2 7 3 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

theorem Occurs.noExceptional (h : Occurs false w) (C : Spectrum)
    (ex : Exceptional w) : False := by
  obtain ⟨n,hn,i,r,b,e⟩ := ex
  let t := if r then rev false (bitsOf n) else bitsOf n
  have o : Occurs false (rot t i) := by
    rw [e] at h
    cases b
    · exact h
    have q : neg (neg (rot t i))=rot t i := by funext j;simp [neg]
    rw [← q]
    exact h.opposite
  have u : Occurs false t := by
    have q := o.rotated (-i)
    have he : rot (rot t i) (-i)=t := by funext j;simp [rot,← add_assoc]
    rwa [he] at q
  have v : Occurs false (bitsOf n) := by
    unfold t at u
    cases r
    · exact u
    change Occurs false (rev false (bitsOf n)) at u
    have e' : rev false (rev false (bitsOf n))=bitsOf n := by
      funext j
      simp [rev]
    rw [← e']
    exact u.reversed
  simp only [hard,List.mem_cons,List.not_mem_nil,or_false] at hn
  rcases hn with rfl|rfl|rfl|rfl
  · exact first C v
  · exact second C v
  · exact third C v
  · exact fourth C v

theorem Spectrum.period (C : Spectrum) (o : Occurs k w) : ∀ i, w (i+2)=w i := by
  rcases C o with p|⟨rfl,e⟩
  · exact p
  exact (o.noExceptional C e).elim
end TwentyTwo.Double
#print axioms TwentyTwo.Double.Spectrum.period
