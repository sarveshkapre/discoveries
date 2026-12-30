import QuetAccess

/- Standalone execution, not part of the kernel proof. -/
open Quet.Fast

def main : IO Unit := do
  let out ← IO.getStdout
  for (n,k) in [(1,0),(2,2),(95,2),(10^6,2),(10^12,3),(10^24,4),
      (10^36,4),(10^45,5),(10^60,5),(10^70,5),(10^100,5)] do
    out.putStrLn s!"{n} {k} {value n k}"
    out.flush
