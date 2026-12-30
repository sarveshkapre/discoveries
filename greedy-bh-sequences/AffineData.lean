module

public import CoverBudget

@[expose] public section

namespace A369818

/-- The numerator in O'Bryant's published Conjecture 9. -/
def sourceNumerator (h : ℕ) : ℕ :=
  if h = 4 then 918 else
  2*h^4 + match h % 6 with
  | 0 => 5*h^3+8*h^2+7*h+6
  | 1 => 5*h^3+7*h^2+7*h+9
  | 2 => 4*h^3+10*h^2+6*h+4
  | 3 => 7*h^3+5*h^2+9*h+3
  | 4 => 6*h^3+6*h^2+8*h+8
  | _ => 6*h^3+6*h^2+8*h+6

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

@[simp] theorem eval_add (x y : Affine) (n : ℤ) : (x+y).eval n=x.eval n+y.eval n := by
  change (x.slope+y.slope)*n+(x.offset+y.offset)=_
  unfold Affine.eval
  ring

@[simp] theorem eval_neg (x : Affine) (n : ℤ) : (-x).eval n= -(x.eval n) := by
  change (-x.slope)*n-x.offset=_
  unfold Affine.eval
  ring

@[simp] theorem eval_sub (x y : Affine) (n : ℤ) : (x-y).eval n=x.eval n-y.eval n := by
  change (x+(-y)).eval n=_
  simp [sub_eq_add_neg]

@[simp] theorem eval_scale (k : ℤ) (x : Affine) (n : ℤ) : (scale k x).eval n=k*x.eval n := by
  change (k*x.slope)*n+k*x.offset=_
  unfold Affine.eval
  ring

@[simp] theorem eval_point (k n : ℤ) : (point k).eval n=k := by simp [point,Affine.eval]

structure Five (α : Type) where
  top : α
  fourth : α
  third : α
  second : α
  units : α
deriving Inhabited

def Five.map {α β : Type} (f : α → β) (x : Five α) : Five β :=
  ⟨f x.top,f x.fourth,f x.third,f x.second,f x.units⟩

structure Prefix (α : Type) where
  h : α
  a : α
  m : α
  e : α
  Q : α
  V : α
  U : α
  J : α

def Prefix.map {α β : Type} (f : α → β) (x : Prefix α) : Prefix β :=
  ⟨f x.h,f x.a,f x.m,f x.e,f x.Q,f x.V,f x.U,f x.J⟩

def quarticConstants (r : ℕ) : ℤ × ℤ × ℤ × ℤ :=
  match r with
  | 0 => (0,0,0,1)
  | 1 => (0,1,0,2)
  | 2 => (1,1,0,1)
  | 3 => (2,0,1,3)
  | 4 => (3,0,1,2)
  | _ => (3,1,1,5)

def prefixRow (r : ℕ) : Prefix Affine :=
  let odd := r%2=1
  let m : Affine := ⟨15,((r+1)/2 : ℕ)⟩
  let (q,v,u,j) := quarticConstants (r%6)
  let k : ℤ := r/6
  ⟨⟨30,r⟩,⟨30,(r+1 : ℕ)⟩,m,if odd then -m else m+point 1,
    ⟨20,4*k+q⟩,⟨5,k+v⟩,⟨5,k+u⟩,
    if odd then ⟨25,5*k+j⟩ else ⟨5,k+j⟩⟩

def prefixAt (r : ℕ) (n : ℤ) : Prefix ℤ := (prefixRow r).map (·.eval n)

end A369819
