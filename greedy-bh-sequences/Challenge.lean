module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Polynomial.Eval.Degree
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Algebra.Field.Rat

@[expose] public section

namespace A369818

/-- Sums of n members of the set determine the multiset, with repetitions allowed. -/
def IsBn (n : ℕ) (S : Finset ℕ) : Prop :=
  ∀ s t : Multiset ℕ, Multiset.card s = n → Multiset.card t = n → (∀ x ∈ s, x ∈ S) →
    (∀ x ∈ t, x ∈ S) → s.sum = t.sum → s = t

/-- The greedy list recurrence from the exact catalog statement. -/
noncomputable def greedy (n : ℕ) : ℕ → List ℕ
  | 0 => []
  | k+1 =>
    let L := greedy n k
    L ++ [sInf {x : ℕ | (∀ y ∈ L, y < x) ∧ IsBn n (insert x L.toFinset)}]

/-- The entry at index five when the initial zero is included. -/
noncomputable def fifthPositive (h : ℕ) : ℕ := (greedy h 6).getD 5 0

/-- Six times the proposed fifth positive entry, with the exceptional parameter four. -/
def sourceNumerator (h : ℕ) : ℕ :=
  if h = 4 then 918 else
  2*h^4 + match h % 6 with
  | 0 => 5*h^3+8*h^2+7*h+6
  | 1 => 5*h^3+7*h^2+7*h+9
  | 2 => 4*h^3+10*h^2+6*h+4
  | 3 => 7*h^3+5*h^2+9*h+3
  | 4 => 6*h^3+6*h^2+8*h+8
  | _ => 6*h^3+6*h^2+8*h+6

/-- Six residue classes and one exceptional value determine the fifth positive greedy entry. -/
theorem source_formula (h : ℕ) (hh : 1 ≤ h) :
    6*fifthPositive h = sourceNumerator h := by
  sorry

end A369818

namespace A369819

/-- Integer affine function of the quotient parameter. -/
structure Affine where
  slope : ℤ
  offset : ℤ
deriving Inhabited

def Affine.eval (x : Affine) (n : ℤ) : ℤ := x.slope*n+x.offset

instance : Add Affine := ⟨fun x y => ⟨x.slope+y.slope,x.offset+y.offset⟩⟩
instance : Neg Affine := ⟨fun x => ⟨-x.slope,-x.offset⟩⟩
instance : Sub Affine := ⟨fun x y => x+(-y)⟩

def scale (k : ℤ) (x : Affine) : Affine := ⟨k*x.slope,k*x.offset⟩
def point (k : ℤ) : Affine := ⟨0,k⟩

/-- Five digits in descending order of place value. -/
structure Five (α : Type) where
  top : α
  fourth : α
  third : α
  second : α
  units : α
deriving Inhabited

/-- Apply the same evaluation independently to each digit. -/
def Five.map {α β : Type} (f : α → β) (x : Five α) : Five β :=
  ⟨f x.top,f x.fourth,f x.third,f x.second,f x.units⟩

/-- Parameters used for the five place values. -/
structure Prefix (α : Type) where
  h : α
  a : α
  m : α
  e : α
  Q : α
  V : α
  U : α
  J : α

/-- Evaluate the parameters coordinatewise. -/
def Prefix.map {α β : Type} (f : α → β) (x : Prefix α) : Prefix β :=
  ⟨f x.h,f x.a,f x.m,f x.e,f x.Q,f x.V,f x.U,f x.J⟩

/-- Constants selected by the residue modulo six. -/
def quarticConstants (r : ℕ) : ℤ × ℤ × ℤ × ℤ :=
  match r with
  | 0 => (0,0,0,1)
  | 1 => (0,1,0,2)
  | 2 => (1,1,0,1)
  | 3 => (2,0,1,3)
  | 4 => (3,0,1,2)
  | _ => (3,1,1,5)

/-- The prefix digit data for each residue modulo thirty. -/
def prefixRow (r : ℕ) : Prefix Affine :=
  let odd := r%2=1
  let m : Affine := ⟨15,((r+1)/2 : ℕ)⟩
  let (q,v,u,j) := quarticConstants (r%6)
  let k : ℤ := r/6
  ⟨⟨30,r⟩,⟨30,(r+1 : ℕ)⟩,m,if odd then -m else m+point 1,
    ⟨20,4*k+q⟩,⟨5,k+v⟩,⟨5,k+u⟩,
    if odd then ⟨25,5*k+j⟩ else ⟨5,k+j⟩⟩

/-- Evaluate a prefix row at the quotient. -/
def prefixAt (r : ℕ) (n : ℤ) : Prefix ℤ := (prefixRow r).map (·.eval n)

/-- Explicit Euclidean digits for the sixth positive term, indexed by h mod 30. -/
def exactRow (r : ℕ) : Five Affine :=
  match r with
  | 0 => ⟨⟨16,0⟩,⟨6,-1⟩,⟨7,0⟩,⟨23,1⟩,⟨1,2⟩⟩
  | 1 => ⟨⟨16,0⟩,⟨8,0⟩,⟨6,1⟩,⟨18,1⟩,⟨24,2⟩⟩
  | 2 => ⟨⟨16,1⟩,⟨6,0⟩,⟨1,1⟩,⟨7,0⟩,⟨23,3⟩⟩
  | 3 => ⟨⟨16,1⟩,⟨6,0⟩,⟨7,0⟩,⟨23,3⟩,⟨7,1⟩⟩
  | 4 => ⟨⟨16,2⟩,⟨6,0⟩,⟨7,0⟩,⟨23,4⟩,⟨1,3⟩⟩
  | 5 => ⟨⟨16,2⟩,⟨8,1⟩,⟨6,2⟩,⟨18,3⟩,⟨24,5⟩⟩
  | 6 => ⟨⟨16,3⟩,⟨6,1⟩,⟨1,1⟩,⟨7,1⟩,⟨23,6⟩⟩
  | 7 => ⟨⟨16,4⟩,⟨6,0⟩,⟨7,2⟩,⟨23,6⟩,⟨7,2⟩⟩
  | 8 => ⟨⟨16,4⟩,⟨6,2⟩,⟨1,1⟩,⟨7,1⟩,⟨23,7⟩⟩
  | 9 => ⟨⟨16,4⟩,⟨6,1⟩,⟨7,2⟩,⟨23,8⟩,⟨7,2⟩⟩
  | 10 => ⟨⟨16,5⟩,⟨6,1⟩,⟨7,2⟩,⟨23,9⟩,⟨1,3⟩⟩
  | 11 => ⟨⟨16,5⟩,⟨8,3⟩,⟨6,3⟩,⟨18,7⟩,⟨24,10⟩⟩
  | 12 => ⟨⟨16,6⟩,⟨6,2⟩,⟨7,3⟩,⟨23,10⟩,⟨1,2⟩⟩
  | 13 => ⟨⟨16,7⟩,⟨6,2⟩,⟨1,1⟩,⟨23,10⟩,⟨7,4⟩⟩
  | 14 => ⟨⟨16,7⟩,⟨6,3⟩,⟨1,1⟩,⟨7,3⟩,⟨23,12⟩⟩
  | 15 => ⟨⟨16,7⟩,⟨8,4⟩,⟨6,4⟩,⟨18,9⟩,⟨24,13⟩⟩
  | 16 => ⟨⟨16,8⟩,⟨6,3⟩,⟨7,3⟩,⟨23,13⟩,⟨1,3⟩⟩
  | 17 => ⟨⟨16,9⟩,⟨6,2⟩,⟨7,4⟩,⟨23,14⟩,⟨7,4⟩⟩
  | 18 => ⟨⟨16,9⟩,⟨6,4⟩,⟨1,1⟩,⟨7,4⟩,⟨23,15⟩⟩
  | 19 => ⟨⟨16,10⟩,⟨6,3⟩,⟨7,5⟩,⟨23,15⟩,⟨7,5⟩⟩
  | 20 => ⟨⟨16,11⟩,⟨6,3⟩,⟨1,2⟩,⟨7,4⟩,⟨23,17⟩⟩
  | 21 => ⟨⟨16,10⟩,⟨8,6⟩,⟨6,5⟩,⟨18,13⟩,⟨24,18⟩⟩
  | 22 => ⟨⟨16,11⟩,⟨6,4⟩,⟨7,5⟩,⟨23,18⟩,⟨1,3⟩⟩
  | 23 => ⟨⟨16,12⟩,⟨6,4⟩,⟨7,5⟩,⟨23,18⟩,⟨7,6⟩⟩
  | 24 => ⟨⟨16,13⟩,⟨6,4⟩,⟨1,2⟩,⟨7,5⟩,⟨23,20⟩⟩
  | 25 => ⟨⟨16,13⟩,⟨6,5⟩,⟨1,1⟩,⟨23,19⟩,⟨7,7⟩⟩
  | 26 => ⟨⟨16,14⟩,⟨6,5⟩,⟨1,1⟩,⟨7,6⟩,⟨23,21⟩⟩
  | 27 => ⟨⟨16,14⟩,⟨6,4⟩,⟨7,6⟩,⟨23,22⟩,⟨7,6⟩⟩
  | 28 => ⟨⟨16,15⟩,⟨6,4⟩,⟨7,6⟩,⟨23,23⟩,⟨1,4⟩⟩
  | 29 => ⟨⟨16,15⟩,⟨6,5⟩,⟨7,7⟩,⟨23,23⟩,⟨7,7⟩⟩
  | _ => default

/-- Evaluate the final five digits at the quotient. -/
def exactAt (r : ℕ) (n : ℤ) : Five ℤ := (exactRow r).map (·.eval n)

/-- The residue-class quintic. All coefficients are given by the two digit tables. -/
def quintic (n r : ℕ) : ℤ :=
  let t := prefixAt r n
  let x := exactAt r n
  let a := t.a
  let c := t.h*a+1
  let d := t.m*c+t.m*a+t.e
  let G := t.Q*d+t.V*c+t.U*a+t.J
  x.top*G+x.fourth*d+x.third*c+x.second*a+x.units

/-- The first ten positive parameter values. -/
def initialValue : ℕ → ℤ
  | 1 => 6
  | 2 => 30
  | 3 => 124
  | 4 => 368
  | 5 => 926
  | 6 => 2214
  | 7 => 4181
  | 8 => 8043
  | 9 => 13818
  | 10 => 23614
  | _ => 0

/-- Use the exceptional table below eleven and the residue polynomial afterwards. -/
def a369819Value (h : ℕ) : ℤ :=
  if h < 11 then initialValue h else quintic (h/30) (h%30)

/-- The sixth positive term agrees with the full table and quintic rule for every positive parameter. -/
theorem a369819_all_indices (h : ℕ) (hh : 1 ≤ h) :
    ((A369818.greedy h 7).getLastD 0 : ℤ) = a369819Value h := by
  sorry

end A369819

namespace GreedyQuasipolynomial

open Polynomial

/-- At fixed positive position k+1 the greedy term eventually agrees on each residue class with a rational polynomial of exact degree k. -/
theorem greedy_terms_exact_degree (k : ℕ) :
    ∃ m > 0, ∃ N : ℕ, ∀ r : Fin m, ∃ P : Polynomial ℚ, P.natDegree=k ∧
      ∀ n ≥ N, n%m=r.val → ((A369818.greedy n (k+2)).getLastD 0:ℚ)=P.eval (n:ℚ) := by
  sorry

end GreedyQuasipolynomial
