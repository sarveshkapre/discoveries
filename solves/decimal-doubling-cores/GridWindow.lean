import GridList

namespace DecimalGrid

def down (x : Nat) := pull 2 409600 19 x &&& pushMask 5 163840 18 x
def up (x : Nat) := pull 5 163840 18 x &&& pushMask 2 409600 19 x

/-- Index from the right end for a backward sweep. -/
def rightToLeft (f : Nat → Nat) : Nat → Nat
  | 0 => f 37
  | k+1 => f (37-(k+1)) &&& down (rightToLeft f k)

def leftToRight (f : Nat → Nat) : Nat → Nat
  | 0 => f 0
  | k+1 => f (k+1) &&& up (leftToRight f k)

def sweep (f : Nat → Nat) := leftToRight (fun t => rightToLeft f (37-t))

def strip : Nat → Nat → Nat
  | 0 => fun _ => start
  | k+1 => sweep (strip k)

def witness := 676363493236365
def den := 9999999999999999
def exception (i : Nat) := (10^i*(2^15*witness)%den, den)
def extra := (List.range 16).map exception
def candidates := entries ++ extra

def bucket (i : Nat) := (encode candidates >>> (10*(i/10))) &&& ones 10

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

theorem clear_buckets : candidates.all (fun p =>
    let i := atGrid p.1 p.2
    decide (bucket i = 2^(i%10))) = true := by decide +kernel

theorem window_checked : strip 7 15 = encode candidates := by decide +kernel

end DecimalGrid
#print axioms DecimalGrid.clear_buckets
#print axioms DecimalGrid.window_checked
