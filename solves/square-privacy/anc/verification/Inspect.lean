import Readout
open WeakPrivacy.Square

#print WeakPrivacy.Square.Planar
#print WeakPrivacy.Square.PrivateAt
#print WeakPrivacy.Square.QuadraticOver
#print WeakPrivacy.Square.mass
#print WeakPrivacy.Square.event
#print WeakPrivacy.Square.Secure
#print WeakPrivacy.Square.attainable
#check @exact_optimum
#check @fixed_dealer
#check @classify
#check @forced_split
#check @finite_improvement

-- Strictly higher is impossible even if the pair changes at each size.
example :
    let K := GaloisField 3 1
    let _ : Fintype K := Fintype.ofFinite _
    (41/100 : ℝ) ∉ attainable K := by
  intro K
  let _ : Fintype K := Fintype.ofFinite _
  dsimp only
  intro h
  have hle := (exact_optimum 3 1 (by decide) (by decide)).2 h
  norm_num at hle
