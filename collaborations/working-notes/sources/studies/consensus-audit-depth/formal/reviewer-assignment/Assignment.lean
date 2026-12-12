import Std

namespace ReviewerAssignment

abbrev Reviewer := Fin 5
abbrev Row (α : Type) := Vector α 5

structure Photo where
  index : Nat           -- position in the eligible roster, starting at zero
  agrees : Bool         -- the two predictions agree
  contrast : Row Int    -- ResNet50 credit minus DINO credit
  deriving DecidableEq, Repr

/-- Only values at eligible photo indices enter the experiment. -/
abbrev Assignment := Nat → Row Nat

def sum5 (f : Reviewer → Int) : Int := f 0 + f 1 + f 2 + f 3 + f 4

def total (ps : List Photo) (f : Photo → Int) : Int :=
  match ps with
  | [] => 0
  | p :: rest => f p + total rest f

def cells (ps : List Photo) (f : Photo → Reviewer → Int) : Int :=
  total ps fun p => sum5 (f p)

def count (x : Assignment) (p : Photo) (j : Reviewer) : Int := (x p.index)[j]

def score (ps : List Photo) (x : Assignment) : Int :=
  cells ps fun p j => p.contrast[j] * count x p j

/-- Natural subtraction charges each slot in excess of the original one. -/
def moved (ps : List Photo) (x : Assignment) : Int :=
  cells ps fun p j => (((x p.index)[j] - 1 : Nat) : Int)

def stratumSize (ps : List Photo) (agrees : Bool) : Nat :=
  (ps.filter (fun p => p.agrees == agrees)).length

def workload (ps : List Photo) (x : Assignment) (agrees : Bool) (j : Reviewer) : Int :=
  total ps fun p => if p.agrees = agrees then count x p j else 0

structure Feasible (ps : List Photo) (x : Assignment) : Prop where
  perPhoto : ∀ p ∈ ps, sum5 (count x p) = 5
  perReviewer : ∀ (agrees : Bool) (j : Reviewer),
    workload ps x agrees j = (stratumSize ps agrees : Int)

private theorem sum5_add (f g : Reviewer → Int) :
    sum5 (fun j => f j + g j) = sum5 f + sum5 g := by simp only [sum5]; omega

private theorem sum5_scale (k : Int) (f : Reviewer → Int) :
    sum5 (fun j => k * f j) = k * sum5 f := by simp [sum5, Int.mul_add]

private theorem sum5_congr {f g : Reviewer → Int} (h : ∀ j, f j = g j) :
    sum5 f = sum5 g := by simp [sum5, h]

private theorem sum5_mono {f g : Reviewer → Int} (h : ∀ j, f j ≤ g j) :
    sum5 f ≤ sum5 g := by
  have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3; have h4 := h 4
  unfold sum5
  omega

private theorem total_congr {ps : List Photo} {f g : Photo → Int}
    (h : ∀ p ∈ ps, f p = g p) : total ps f = total ps g := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [total]
    rw [h p (by simp), ih (fun q hq => h q (by simp [hq]))]

private theorem total_mono {ps : List Photo} {f g : Photo → Int}
    (h : ∀ p ∈ ps, f p ≤ g p) : total ps f ≤ total ps g := by
  induction ps with
  | nil => exact Int.le_refl 0
  | cons p ps ih =>
    exact Int.add_le_add (h p (by simp)) (ih (fun q hq => h q (by simp [hq])))

private theorem total_add (ps : List Photo) (f g : Photo → Int) :
    total ps (fun p => f p + g p) = total ps f + total ps g := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp only [total, ih]; omega

private theorem total_scale (ps : List Photo) (k : Int) (f : Photo → Int) :
    total ps (fun p => k * f p) = k * total ps f := by
  induction ps with
  | nil => simp [total]
  | cons p ps ih => simp [total, ih, Int.mul_add]

private theorem cells_add (ps : List Photo) (f g : Photo → Reviewer → Int) :
    cells ps (fun p j => f p j + g p j) = cells ps f + cells ps g := by
  simp [cells, sum5_add, total_add]

private theorem cells_scale (ps : List Photo) (k : Int) (f : Photo → Reviewer → Int) :
    cells ps (fun p j => k * f p j) = k * cells ps f := by
  simp [cells, sum5_scale, total_scale]

private theorem cells_by_reviewer (ps : List Photo) (f : Photo → Reviewer → Int) :
    cells ps f = sum5 (fun j => total ps (fun p => f p j)) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    change sum5 (f p) + cells ps f = sum5 (fun j => f p j + total ps (fun i => f i j))
    rw [sum5_add, ih]

abbrev RowPrice := Photo → Int
abbrev ReviewerPrice := Bool → Reviewer → Int

def rowTerm (ps : List Photo) (u : RowPrice) : Int := total ps fun p => u p * 5

def reviewerTerm (ps : List Photo) (v : ReviewerPrice) : Int :=
  sum5 fun j => v true j * (stratumSize ps true : Int) + v false j * (stratumSize ps false : Int)

/-- The price on a cell before accounting for the capacity of its free slot. -/
def price (u : RowPrice) (v : ReviewerPrice) (lam : Int) (p : Photo) (j : Reviewer) : Int :=
  u p + v p.agrees j + lam * p.contrast[j]

def correction (ps : List Photo) (u : RowPrice) (v : ReviewerPrice) (lam : Int) : Int :=
  cells ps fun p j => min 0 (-(price u v lam p j))

def DualFeasible (ps : List Photo) (q lam : Int) (u : RowPrice) (v : ReviewerPrice) : Prop :=
  ∀ p ∈ ps, ∀ j : Reviewer, price u v lam p j ≤ q

private theorem row_mass (ps : List Photo) (x : Assignment) (u : RowPrice)
    (hrows : ∀ p ∈ ps, sum5 (count x p) = 5) :
    cells ps (fun p j => u p * count x p j) = rowTerm ps u := by
  apply total_congr
  intro p hp
  rw [sum5_scale, hrows p hp]

private theorem reviewer_split (ps : List Photo) (x : Assignment) (v : ReviewerPrice) (j : Reviewer) :
    total ps (fun p => v p.agrees j * count x p j) =
      v true j * workload ps x true j + v false j * workload ps x false j := by
  induction ps with
  | nil => simp [workload, total]
  | cons p ps ih =>
    change v p.agrees j * count x p j + total ps _ =
      v true j * ((if p.agrees = true then count x p j else 0) + workload ps x true j) +
      v false j * ((if p.agrees = false then count x p j else 0) + workload ps x false j)
    rw [ih]
    cases h : p.agrees <;> simp [Int.mul_add] <;> omega

def PricedWorkloads (ps : List Photo) (x : Assignment) (v : ReviewerPrice) : Prop :=
  ∀ (g : Bool) (j : Reviewer),
    v g j * workload ps x g j = v g j * (stratumSize ps g : Int)

private theorem reviewer_mass (ps : List Photo) (x : Assignment) (v : ReviewerPrice)
    (hw : PricedWorkloads ps x v) :
    cells ps (fun p j => v p.agrees j * count x p j) = reviewerTerm ps v := by
  rw [cells_by_reviewer]
  apply sum5_congr
  intro j
  rw [reviewer_split, hw true j, hw false j]

/-- The first unit is free. Every further unit costs q in scaled units. -/
theorem cell_bound (n : Nat) (z q : Int) (hz : z ≤ q) :
    z * (n : Int) + min 0 (-z) ≤ q * ((n - 1 : Nat) : Int) := by
  cases n with
  | zero => simpa using Int.min_le_left 0 (-z)
  | succ n =>
    have hm := Int.mul_le_mul_of_nonneg_right hz (Int.natCast_nonneg n)
    have hmin := Int.min_le_right 0 (-z)
    simp [Int.natCast_succ, Int.mul_add]
    omega

/-- Only margins with nonzero reviewer prices contribute to the lower bound.
    Positive q clears a common denominator of rational dual prices. -/
theorem weak_duality_of_priced_workloads (ps : List Photo) (x : Assignment) (q lam target : Int)
    (u : RowPrice) (v : ReviewerPrice) (hrows : ∀ p ∈ ps, sum5 (count x p) = 5)
    (hw : PricedWorkloads ps x v)
    (hd : DualFeasible ps q lam u v) (hlam : 0 ≤ lam) (ht : target ≤ score ps x) :
    rowTerm ps u + reviewerTerm ps v + lam * target + correction ps u v lam ≤ q * moved ps x := by
  have hc : cells ps (fun p j => price u v lam p j * count x p j + min 0 (-price u v lam p j)) ≤
      cells ps (fun p j => q * (((x p.index)[j] - 1 : Nat) : Int)) := by
    apply total_mono
    intro p hp
    apply sum5_mono
    intro j
    exact cell_bound _ _ _ (hd p hp j)
  simp only [price, Int.add_mul, Int.mul_assoc, cells_add, cells_scale] at hc
  rw [row_mass ps x u hrows, reviewer_mass ps x v hw] at hc
  change rowTerm ps u + reviewerTerm ps v + lam * score ps x + correction ps u v lam ≤
    q * moved ps x at hc
  have hs := Int.mul_le_mul_of_nonneg_left ht hlam
  omega

/-- Weak duality for any five-reviewer panel and any feasible integer assignment. -/
theorem weak_duality (ps : List Photo) (x : Assignment) (q lam target : Int)
    (u : RowPrice) (v : ReviewerPrice) (hx : Feasible ps x)
    (hd : DualFeasible ps q lam u v) (hlam : 0 ≤ lam) (ht : target ≤ score ps x) :
    rowTerm ps u + reviewerTerm ps v + lam * target + correction ps u v lam ≤ q * moved ps x := by
  apply weak_duality_of_priced_workloads ps x q lam target u v hx.perPhoto _ hd hlam ht
  intro g j
  rw [hx.perReviewer g j]

end ReviewerAssignment
