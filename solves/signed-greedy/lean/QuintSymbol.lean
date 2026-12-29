import QuintCover

/-! Tables whose coordinates are polynomials in a common nonnegative parameter.
The entries g, h and j are the last three gaps, newest first. -/
namespace SignedGreedy.Quint
open Q (const)
structure Pattern where
  lo : Q
  hi : Q
  g : Q
  h : Q
  j : Q
  d : Q
  base : Q

namespace Pattern

def val (s : Pattern) (n : ℕ) : Row :=
  ⟨s.lo.val n,s.hi.val n,s.g.val n,s.h.val n,s.j.val n,s.d.val n,s.base.val n⟩

def centers (s : Pattern) : Lane := ⟨s.lo,s.hi⟩
def endpoints (s : Pattern) := s.centers.move s.d
def offset (s : Pattern) := s.base.sub (s.d.scale 6)
def outputs (s : Pattern) := s.centers.move s.offset

def formula (s : Pattern) (m : Q) :=
  decide (s.g.c=0 ∧ s.j.c=0 ∧ m.c=0 ∧
      s.base.a=7*s.g.a+m.a*(s.j.a-s.g.a) ∧
      s.base.b=7*s.g.b+m.a*(s.j.b-s.g.b)+m.b*(s.j.a-s.g.a) ∧
      s.base.c=m.b*(s.j.b-s.g.b))

@[simp] theorem center_val (s : Pattern) (n : ℕ) : s.centers.val n=(s.val n).centers := rfl
@[simp] theorem endpoint_val (s : Pattern) (n : ℕ) : s.endpoints.val n=(s.val n).endpoints := by
  rw [endpoints,Lane.move_val,center_val];rfl
@[simp] theorem offset_val (s : Pattern) (n : ℕ) : s.offset.val n=(s.val n).offset := by
  simp only [offset,Q.sub_val,Q.scale_val,mul_comm _ (6:ℤ)]; rfl
@[simp] theorem output_val (s : Pattern) (n : ℕ) : s.outputs.val n=(s.val n).outputs := by
  rw [outputs,Lane.move_val,center_val,offset_val];rfl

theorem base_val {s : Pattern} {m : Q} (h : s.formula m) (n : ℕ) :
    (s.val n).base=(7-m.val n)*(s.val n).g+m.val n*(s.val n).j := by
  simp only [formula,decide_eq_true_eq] at h
  obtain ⟨gc,jc,mc,a,b,c⟩ := h
  simp only [val,Q.val,gc,jc,mc,a,b,c]
  ring
end Pattern

structure Plan where
  m : Q
  special : Q
  rows : List Pattern
  last : Q
  hole : Q
  floor : Q
  extra : Q
  beyond : List Q

namespace Plan

def val (T : Plan) (n : ℕ) : Table :=
  ⟨T.m.val n,T.special.val n,T.rows.map (fun s => s.val n),T.last.val n,T.hole.val n,
    T.floor.val n,T.extra.val n,T.beyond.map (fun z => z.val n)⟩

def first := [Lane.point (const 0),Lane.point (const 1),Lane.point (const 2),Lane.point (const 3)]
def choices (T : Plan) := first ++ T.rows.map Pattern.endpoints
def outputs (T : Plan) := T.rows.map Pattern.outputs

def parents (T : Plan) (s : Pattern) : List Lane :=
  (if s.g=const 1 ∧ s.h=const 1 ∧ s.j=const 1 then [Lane.point (const 3)] else []) ++
  (T.rows.filter (fun r => decide (r.d=s.g ∧ r.g=s.h ∧ r.h=s.j))).map Pattern.endpoints

def old (T : Plan) (i : ℤ) :=
  Lane.point T.extra :: (T.rows.filter (fun r => (r.d.plus (const i)).le r.offset)).map Pattern.outputs

def block (T : Plan) (s : Pattern) (i : ℤ) : Bool :=
  let v := s.base.sub (const (6*i))
  decide (v=const i) ||
  (v.le (const 0) && (s.centers.move v).covers T.choices) ||
  (s.centers.move (const i)).covers (T.old i)

def lane (T : Plan) (s : Pattern) (i : ℤ) : Bool :=
  let z := (s.lo.plus s.base).sub (const (6*i))
  let len := s.d.sub (const (1+i))
  decide (len.b%2=0 ∧ len.c%2=0) &&
    (Lane.mk (z.sub (len.half.scale 12)) z).covers T.choices

def skips (T : Plan) (s : Pattern) : Bool :=
  if s.d.a ≤ 6 then
    decide (s.d=const s.d.a) && (List.range (s.d.a-1).toNat).all (fun k => T.block s (k+1))
  else (const 6).lt s.d && decide (s.lo=s.hi) && s.base.le (const 12) &&
        T.block s 1 && T.lane s 2 && T.lane s 3

def outside (T : Plan) (s : Pattern) :=
  T.floor.le s.outputs.lo || decide (s.outputs.lo=T.special ∧ s.lo=s.hi)

def remaining (T : Plan) (s : Pattern) :=
  s.outputs.hi.le T.last || ((decide (s.lo=s.hi) ||
    (s.outputs.hi.sub (const 12)).le T.last) && decide (s.outputs.hi ∈ T.beyond))

def checkRow (T : Plan) (s : Pattern) : Bool :=
  (const 3).le s.lo && s.lo.le s.hi && s.hi.same s.lo &&
  (const 0).lt s.d && (s.hi.plus s.d).le T.last &&
  (const 0).lt s.g && (const 0).lt s.h && (const 0).lt s.j &&
  s.formula T.m && s.centers.covers (T.parents s) &&
  s.endpoints.separate (Lane.point T.extra) &&
  T.choices.all (fun t => s.outputs.separate t) &&
  T.outside s && T.remaining s && T.skips s

def checkEnd (T : Plan) :=
  (const 3).lt T.hole && T.hole.lt T.last && T.extra.le T.last &&
  T.choices.all (fun t => (Lane.point T.hole).separate t) &&
  (Lane.mk (T.hole.plus (const 6)) T.last).covers T.choices &&
  (Lane.mk (T.hole.plus (const 12)) T.last).covers T.choices &&
  T.beyond.all (fun z => (Lane.point z).covers T.outputs) &&
  T.rows.any (fun r => decide (r.hi.plus r.d=T.last ∧
    r.d=const 2 ∧ r.g=const 1 ∧ r.h=const 2))

def check (T : Plan) := T.checkEnd && T.rows.all T.checkRow
end Plan
end SignedGreedy.Quint
