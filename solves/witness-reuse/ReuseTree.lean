namespace Reused

/-- Only interpreted at arguments through nine. -/
def cap : Nat → Nat
  | 0 => 0
  | 1 => 1
  | 2 => 3
  | 3 => 6
  | 4 => 8
  | 5 => 11
  | 6 => 15
  | 7 => 17
  | 8 => 21
  | _ => 25

/-- Heights are stored with the latest rise first. -/
def allowed (y : Int) : List Int → Bool
  | [] => true
  | b::_ => decide (y ≤ b+1)

/-- Starting at equality is permitted. This accepts a rise that reuses an old start. -/
def scan (y : Int) : Int → List Int → Bool
  | _, [] => false
  | s, b::bs =>
    let t := s + (2*(b-y)+3)
    (t == 0 && decide (b ≤ y) && allowed (y-1) bs) || scan y t bs

def hit (y : Int) (bs : List Int) := scan y 0 bs

def tree : Nat → Nat → Int → Int → List Int → Bool
  | 0, _, _, _, _ => false
  | n+1,k,lo,x,xs =>
    let r := lo - (cap k : Int)
    (List.range (x+2-r).toNat).all fun j =>
      let y := r+j
      let seen := hit y (x::xs)
      if seen || k != 0 then
        tree n (if seen then k else k-1) (min lo y) y (x::xs)
      else true

def check (k : Nat) := tree (cap (k+1)) k 0 0 []
def verified := (List.range 9).all check

end Reused
