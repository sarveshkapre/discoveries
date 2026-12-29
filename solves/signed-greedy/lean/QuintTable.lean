import QuintSpan

/-! A row certifies consecutive choices for a progression of centers y.
The four preceding choices end at y with gaps j,h,g. The next gap is d.
All coordinates in this module are relative to the start of a finite piece. -/
namespace SignedGreedy.Quint

structure Row where
  lo : ℤ
  hi : ℤ
  g : ℤ
  h : ℤ
  j : ℤ
  d : ℤ
  base : ℤ

def Row.centers (r : Row) : Span := ⟨r.lo,r.hi⟩
def Row.endpoints (r : Row) : Span := r.centers.move r.d
def Row.offset (r : Row) : ℤ := r.base - 6*r.d
def Row.outputs (r : Row) : Span := r.centers.move r.offset

structure Table where
  m : ℤ
  exception : ℤ
  rows : List Row
  last : ℤ
  hole : ℤ
  floor : ℤ
  extra : ℤ
  beyond : List ℤ

namespace Table

def first : List Span := [Span.point 0, Span.point 1, Span.point 2, Span.point 3]

def choices (T : Table) : List Span := first ++ T.rows.map Row.endpoints
def outputs (T : Table) : List Span := T.rows.map Row.outputs

def picked (T : Table) := Span.inList T.choices
def marked (T : Table) := Span.inList T.outputs

def predecessors (T : Table) (s : Row) : List Span :=
  (if s.g=1 ∧ s.h=1 ∧ s.j=1 then [Span.point 3] else []) ++
  (T.rows.filter (fun r => decide (r.d=s.g ∧ r.g=s.h ∧ r.h=s.j))).map Row.endpoints

/-- A source for an old mark must finish no later than the center.
The extra exclusion is already present at the start of a piece, if positive. -/
def old (T : Table) (i : ℤ) : List Span :=
  Span.point T.extra :: (T.rows.filter (fun r => decide (r.d+i ≤ r.offset))).map Row.outputs

def block (T : Table) (s : Row) (i : ℤ) : Bool :=
  let v := s.base - 6*i
  decide (v=i) ||
  (decide (v≤0) && (s.centers.move v).covered T.choices) ||
  (s.centers.move i).covered (T.old i)

/-- When a single center jumps a long way, the failed trials after
the first one inspect two lanes in decreasing steps of twelve. -/
def lane (T : Table) (s : Row) (i : ℤ) : Bool :=
  let z := s.lo + s.base - 6*i
  (Span.mk (z-12*((s.d-1-i)/2)) z).covered T.choices

def skips (T : Table) (s : Row) : Bool :=
  if s.d ≤ 6 then (List.range (s.d-1).toNat).all (fun k => T.block s (k+1))
  else decide (s.lo=s.hi ∧ s.base≤12) && T.block s 1 && T.lane s 2 && T.lane s 3

/-- Every mark below zero must fall in a known empty range or at
the one exceptional coordinate treated separately. -/
def outside (T : Table) (r : Row) : Bool :=
  decide (T.floor ≤ r.outputs.l ∨ (r.outputs.l = T.exception ∧ r.lo=r.hi))

def remaining (T : Table) (r : Row) : Bool :=
  decide (r.outputs.h ≤ T.last ∨
    ((r.lo=r.hi ∨ r.outputs.h - 12 ≤ T.last) ∧ r.outputs.h ∈ T.beyond))

def checkRow (T : Table) (s : Row) : Bool :=
  decide (3 ≤ s.lo ∧ s.lo ≤ s.hi ∧ s.hi%12 = s.lo%12 ∧
      0 < s.d ∧ s.hi+s.d ≤ T.last ∧ 0 < s.g ∧ 0 < s.h ∧ 0 < s.j ∧
      s.base = (7-T.m)*s.g+T.m*s.j) &&
  s.centers.covered (T.predecessors s) &&
  s.endpoints.misses (Span.point T.extra) &&
  T.choices.all (fun t => s.outputs.misses t) &&
  T.outside s && T.remaining s && T.skips s

def checkEnd (T : Table) : Bool :=
  decide (3 < T.hole ∧ T.hole < T.last ∧ T.extra ≤ T.last) &&
  T.choices.all (fun t => (Span.point T.hole).misses t) &&
  (Span.mk (T.hole+6) T.last).covered T.choices &&
  (Span.mk (T.hole+12) T.last).covered T.choices &&
  T.beyond.all (fun x => (Span.point x).covered T.outputs) &&
  T.rows.any (fun r => decide (r.hi + r.d=T.last ∧ r.d=2 ∧ r.g=1 ∧ r.h=2))

def check (T : Table) : Bool := T.checkEnd && T.rows.all T.checkRow
end Table

end SignedGreedy.Quint
