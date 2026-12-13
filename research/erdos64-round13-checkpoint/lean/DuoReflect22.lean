import DuoTest22

open SimpleGraph
open Fin.NatCast
namespace TwentyTwo.Double
open TwentyTwo.Word (Fits)
variable {k : Bool} {w : W} {s : List Bool}

def mirror (k : Bool) (s : List Bool) : List Bool := s.reverse.map fun b => b ^^ k

lemma fits_mirror (k : Bool) (h : Fits s w) :
    Fits (mirror k s) (rev k (rot w (↑s.length+2))) := by
  intro i hi
  simp only [mirror,List.length_map,List.length_reverse] at hi
  have e : (↑(s.length-1-i) : I) = ↑s.length+2+(-↑i-3) := by
    have a : (↑(s.length-1-i) : I) + ↑i + 1 = ↑s.length := by
      rw [← Nat.cast_add,← Nat.cast_succ,show (s.length-1-i+i).succ=s.length by omega]
    rw [← a]
    abel
  have f := h (s.length-1-i) (by omega)
  rw [List.getElem?_eq_getElem (by omega),Option.getD_some,e] at f
  rw [List.getElem?_eq_getElem (by simpa [mirror] using hi),Option.getD_some]
  simp only [mirror,List.getElem_map,List.getElem_reverse,rot,rev,f]

lemma Occurs.shiftReverse (o : Occurs k w) (i : I) :
    Compatible w (rev k (rot w i)) := by
  obtain ⟨V,G,n,a',f,a,S,g,rfl⟩ := o
  rw [← bits_rot,← S.color.flipped (g.atIndex i)]
  exact S.color.pair S.duo S.tiny.hg S.no32 g (g.atIndex i).flip

def oppose (k : Bool) : Test := fun s z =>
  clash s (mirror k s) (z/4/22) (z/4%22) (z/2%2==1)

lemma Occurs.denyReverse (o : Occurs k w) {z : ℕ}
    (hs : Fits s w) (e : oppose k s z) : False :=
  (o.shiftReverse _).no_clash hs (fits_mirror k hs) _ _ _ e

def raw (s : List Bool) : W := fun i => s[i.val]?.getD false
lemma raw_full (h : Fits s w) (hl : s.length=22) : raw s = w := by
  funext i
  simpa [raw] using h i.val (by rw [hl];exact i.isLt)
end TwentyTwo.Double
