import Thread22Reps
/-! The smallest 22-bit mask read in either direction from any slot. -/
namespace TwentyTwo.Thread

def roll (w i : ℕ) : ℕ := ((w >>> i) ||| (w <<< (22-i))) % 4194304

def best (w : ℕ) : ℕ → ℕ
  | 0 => w
  | i+1 => min (best w i) (roll w (i+1))

def revN (w : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => (revN w n <<< 1) ||| ((w >>> n) % 2)

def canonical (w : Word) : Word :=
  min (best (w % 4194304) 21) (best (revN w 22) 21)

end TwentyTwo.Thread
