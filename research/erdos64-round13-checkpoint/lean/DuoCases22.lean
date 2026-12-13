import DuoReflect22
open Fin.NatCast
namespace TwentyTwo.Double

def catalogue : Bool → List ℕ
  | false => [2656784, 3062288, 3111440, 3180048, 3845648, 3894800, 4021776, 2662672, 2793744, 2990352, 2655504, 2262288, 2639120, 3895440, 2393232, 3900560, 3913808, 2667600, 2718288, 3189072, 2786640, 3900752, 3785424, 3693264, 3048912, 3900880, 3061200, 3694032, 3093456, 3824688, 3245616, 3900976, 3819888, 3847536, 3901296, 3913584, 3848328, 3913864, 2376840, 3705480, 3845000, 3859016, 3029544, 3229224, 3812904, 2704680, 2714920, 3717352, 3720984, 2696484, 2958756, 2794836]
  | true => [3111440, 2394256, 2393232, 3816848, 3099856, 3048912, 3098064, 3875792, 3913864, 2376840, 3731080, 3729768, 3823976, 3717352]

def Relevant (k : Bool) (w : W) : Prop := k=false ∧ Exceptional w
def Restricted : Prop := ∀ k n, n ∈ catalogue k → Occurs k (bitsOf n) → Relevant k (bitsOf n)

def terminal (k : Bool) : Test := fun s z =>
  if z%2=0 then oppose k s (z/2) else
    let n := z/176
    let b := turn k (raw s) (z/4%44)
    let c := if z/2%2=1 then neg b else b
    decide (s.length=22 ∧ n ∈ catalogue k ∧ ∀ i : I, c i = bitsOf n i)

abbrev No001 := ∀ k, Checked (terminal k) [false,false,true]
end TwentyTwo.Double
