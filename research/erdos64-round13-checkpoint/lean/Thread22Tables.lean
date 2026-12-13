import Thread22Leaf0
import Thread22Leaf1
import Thread22Leaf2
import Thread22Leaf3
import Thread22Leaf4
import Thread22Leaf5
import Thread22Leaf6
import Thread22Leaf7
namespace TwentyTwo.Thread

private theorem four {e : Bool} {k n w : ℕ} (h : n < 22)
    (a : scan e k (n+2) (w ||| (1 <<< n))=true)
    (b : scan e k (n+3) (w ||| (1 <<< n))=true)
    (c : scan e k (n+4) (w ||| (1 <<< n))=true)
    (d : scan e k (n+longStep e) (w ||| (1 <<< n))=true) :
    scan e (k+1) n w=true := by
  rw [scan,if_pos h]
  dsimp only
  rw [a,b,c,d]
  rfl

private theorem part0 : scan false 10 2 1 = true :=
  @four false 9 2 1 (by decide) checked0 checked1 checked2 checked3

private theorem part1 : scan false 10 3 1 = true :=
  @four false 9 3 1 (by decide) checked4 checked5 checked6 checked7

private theorem part2 : scan false 10 4 1 = true :=
  @four false 9 4 1 (by decide) checked8 checked9 checked10 checked11

private theorem part3 : scan false 10 6 1 = true :=
  @four false 9 6 1 (by decide) checked12 checked13 checked14 checked15

private theorem part4 : scan true 10 2 1 = true :=
  @four true 9 2 1 (by decide) checked16 checked17 checked18 checked19

private theorem part5 : scan true 10 3 1 = true :=
  @four true 9 3 1 (by decide) checked20 checked21 checked22 checked23

private theorem part6 : scan true 10 4 1 = true :=
  @four true 9 4 1 (by decide) checked24 checked25 checked26 checked27

private theorem part7 : scan true 10 7 1 = true :=
  @four true 9 7 1 (by decide) checked28 checked29 checked30 checked31

theorem scan_all (e : Bool) : scan e 11 0 0 = true := by
  cases e
  · exact @four false 10 0 0 (by decide) part0 part1 part2 part3
  · exact @four true 10 0 0 (by decide) part4 part5 part6 part7
end TwentyTwo.Thread
