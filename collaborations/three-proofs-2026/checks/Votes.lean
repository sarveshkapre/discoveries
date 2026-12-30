import ElectionSearch

/- Exercise the executable at both cutoffs and larger sizes. -/
def main : IO Unit := do
  let out ← IO.getStdout
  for n in [1,2,3,4,5,24,42,341,342,343,344,364,452,2500,131071,131072,
      131073,10^6,10^9,10^12] do
    out.putStrLn s!"{n} {LastEven.Search.votes n}"
    out.flush
