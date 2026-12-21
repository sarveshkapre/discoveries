import Std.Tactic

namespace PlaneApproximation.ErrorEndpoints

variable {P L A B : Type}

/-- A marked vertex keeps its physical identity. All other vertices keep their circuit type. -/
def encode (label : P → A) (mark : P → Prop) [DecidablePred mark] (p : P) : A ⊕ P :=
  if mark p then .inr p else .inl (label p)

def decode (label : P → A) : A ⊕ P → A := Sum.elim id label

def retain (errors : P → L → Prop) : A ⊕ P → B ⊕ L → Prop
  | .inr p, .inr l => ¬ errors p l
  | _, _ => True

def corrected (host : A → B → Prop) (points : P → A) (lines : L → B)
    (errors : P → L → Prop) (p : A ⊕ P) (l : B ⊕ L) : Prop :=
  host (decode points p) (decode lines l) ∧ retain errors p l

/-- Cutting the false cells on distinguished endpoints keeps exactly the true predictions.
    Several wrong cells may share an endpoint. Unmarked vertices can have repeated types. -/
theorem exact (host : A → B → Prop) (points : P → A) (lines : L → B)
    (inc : P → L → Prop) (pm : P → Prop) (lm : L → Prop)
    [DecidablePred pm] [DecidablePred lm]
    (marked : ∀ p l, host (points p) (lines l) → ¬ inc p l → pm p ∧ lm l) (p : P) (l : L) :
    corrected host points lines (fun x y => host (points x) (lines y) ∧ ¬ inc x y)
      (encode points pm p) (encode lines lm l) ↔ host (points p) (lines l) ∧ inc p l := by
  classical
  by_cases hp : pm p <;> by_cases hl : lm l <;>
    simp [corrected, encode, decode, retain, hp, hl, Sum.elim] <;>
    grind [marked p l]

def SquareFree (g : P → L → Prop) : Prop :=
  ∀ p r l s, p ≠ r → l ≠ s → g p l → g r l → g p s → g r s → False

theorem squareFree_of_le (g h : P → L → Prop)
    (sub : ∀ p l, g p l → h p l) (free : SquareFree h) : SquareFree g :=
  fun p r l s pr ls a b c d => free p r l s pr ls
    (sub p l a) (sub r l b) (sub p s c) (sub r s d)

/-- A finite capacity expressed without choosing an ordering of the physical vertices. -/
def Bounded {X : Type} (s : X → Prop) (d : Nat) : Prop :=
  ∃ code : {x // s x} → Fin d, ∀ x y, code x = code y → x = y

/-- All edges of one point type fit in a single degree budget, even when the type
    has arbitrarily many physical copies. This is the private-type charge. -/
theorem type_capacity (host : A → B → Prop) (points : P → A) (lines : L → B)
    (d : Nat) (t : A) (free : SquareFree fun p l => host (points p) (lines l))
    (rowCap : ∀ p, Bounded (fun l => host (points p) (lines l)) d)
    (colCap : ∀ l, Bounded (fun p => host (points p) (lines l)) d) :
    Bounded (fun e : P × L => points e.1 = t ∧ host t (lines e.2)) d := by
  classical
  let E := {e : P × L // points e.1 = t ∧ host t (lines e.2)}
  have cross (x y : E) : host (points x.val.1) (lines y.val.2) := by
    rw [x.property.1]
    exact y.property.2
  by_cases ne : Nonempty E
  · let e := Classical.choice ne
    by_cases same : ∀ x : E, x.val.1 = e.val.1
    · obtain ⟨code, inj⟩ := rowCap e.val.1
      let f (x : E) : {l // host (points e.val.1) (lines l)} :=
        ⟨x.val.2, cross e x⟩
      refine ⟨fun x => code (f x), ?_⟩
      intro x y eq
      have col := congrArg Subtype.val (inj (f x) (f y) eq)
      exact Subtype.ext (Prod.ext ((same x).trans (same y).symm) col)
    · obtain ⟨r, hr⟩ := Classical.not_forall.mp same
      have only (x : E) : x.val.2 = e.val.2 := by
        apply Classical.byContradiction
        intro diff
        exact free r.val.1 e.val.1 x.val.2 e.val.2 hr diff
          (cross r x) (cross e x)
          (cross r e) (cross e e)
      obtain ⟨code, inj⟩ := colCap e.val.2
      let f (x : E) : {p // host (points p) (lines e.val.2)} :=
        ⟨x.val.1, cross x e⟩
      refine ⟨fun x => code (f x), ?_⟩
      intro x y eq
      have row := congrArg Subtype.val (inj (f x) (f y) eq)
      exact Subtype.ext (Prod.ext row ((only x).trans (only y).symm))
  · exact ⟨fun x => False.elim (ne ⟨x⟩), fun x => False.elim (ne ⟨x⟩)⟩

/-- A rectangle with two points and three lines cannot survive even one erroneous column. -/
theorem no_two_by_three (inc : P → L → Prop) (free : SquareFree inc)
    (p r : P) (pr : p ≠ r) (a b c exceptional : L)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (ha : a ≠ exceptional → inc p a ∧ inc r a)
    (hb : b ≠ exceptional → inc p b ∧ inc r b)
    (hc : c ≠ exceptional → inc p c ∧ inc r c) : False := by
  by_cases ae : a = exceptional
  · subst exceptional
    have B := hb (Ne.symm ab)
    have C := hc (Ne.symm ac)
    exact free p r b c pr bc B.1 B.2 C.1 C.2
  · have A := ha ae
    by_cases be : b = exceptional
    · subst exceptional
      have C := hc (Ne.symm bc)
      exact free p r a c pr ac A.1 A.2 C.1 C.2
    · have B := hb be
      exact free p r a b pr ab A.1 A.2 B.1 B.2

/-- Column-pattern counts for two points. Their common line occurs at most once. -/
theorem two_rows (empty a b both : Nat) (unique : both ≤ 1) :
    let hits := a + b + 2*both
    let misses := 2*empty + a + b
    hits ≤ misses + 2 := by
  dsimp
  omega

/-- In three rows there are just three pairs of points to spend.
    Four or more columns force five misses. With at most three columns there are at most six hits. -/
theorem three_rows (empty a b c ab ac bc abc : Nat)
    (u : ab+abc ≤ 1) (v : ac+abc ≤ 1) (w : bc+abc ≤ 1) :
    let cols := empty+a+b+c+ab+ac+bc+abc
    let hits := a+b+c+2*(ab+ac+bc)+3*abc
    let misses := 3*empty+2*(a+b+c)+ab+ac+bc
    (4 ≤ cols → 5 ≤ misses) ∧ (cols ≤ 3 → hits ≤ 6) := by
  dsimp
  omega

theorem affine (slope offset degree errors : Int) (smallSlope : slope ≤ 10)
    (base : 4 * slope + offset ≤ 28 + errors) (range : 4 ≤ degree) :
    degree * slope + offset - errors ≤ 10 * degree - 12 := by
  have h := Int.mul_nonneg (a := degree-4) (b := 10-slope) (by omega) (by omega)
  simp [Int.mul_sub, Int.sub_mul] at h
  omega

end PlaneApproximation.ErrorEndpoints

#print axioms PlaneApproximation.ErrorEndpoints.exact
#print axioms PlaneApproximation.ErrorEndpoints.squareFree_of_le
#print axioms PlaneApproximation.ErrorEndpoints.type_capacity
#print axioms PlaneApproximation.ErrorEndpoints.no_two_by_three
#print axioms PlaneApproximation.ErrorEndpoints.two_rows
#print axioms PlaneApproximation.ErrorEndpoints.three_rows
#print axioms PlaneApproximation.ErrorEndpoints.affine
