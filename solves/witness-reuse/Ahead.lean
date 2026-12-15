import ReuseTree
namespace Reused

/-- The second window retains the rises since a previous cut. Its third
parameter after the older minimum is the remaining length before its bound. -/
def ahead : Nat → Nat → Int → Int → List Int → Int → Nat → List Int → Bool
  | 0,_,_,_,_,_,_,_ => false
  | n+1,k,lo,x,xs,old,r,ys =>
    let base := max (lo-(cap k : Int)) (old-r)
    (List.range (x+2-base).toNat).all fun i =>
      let y := base+i
      let seen := hit y (x::xs)
      let bot := min lo y
      if seen && !hit y ys then
        ahead n k bot y (x::xs) bot (cap k) []
      else if (seen || k != 0) && r != 0 then
        ahead n (if seen then k else k-1) bot y (x::xs) old (r-1) (y::ys)
      else true

def tenth := ahead 27 9 0 0 [] 0 (cap 9) []

end Reused
