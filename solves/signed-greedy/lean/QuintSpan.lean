import QuintFrame

/-! Interval operations on a fixed lane modulo twelve.
The checker advances a cursor only past a fully covered interval. -/
namespace SignedGreedy.Quint

structure Span where
  l : ℤ
  h : ℤ

namespace Span

def Has (s : Span) (x : ℤ) : Prop := s.l ≤ x ∧ x ≤ s.h ∧ x % 12 = s.l % 12

def move (s : Span) (v : ℤ) : Span := ⟨s.l+v,s.h+v⟩

theorem shift (s : Span) (x v : ℤ) : (s.move v).Has x ↔ s.Has (x-v) := by
  unfold move Has
  dsimp
  omega

def misses (s t : Span) : Bool :=
  decide (s.h < t.l ∨ t.h < s.l ∨ s.l%12 ≠ t.l%12)

theorem apart {s t : Span} (h : s.misses t) {x : ℤ} (hs : s.Has x) (ht : t.Has x) : False := by
  simp only [misses, decide_eq_true_eq] at h
  unfold Has at hs ht
  omega

def advance (s : Span) (x : ℤ) : ℤ :=
  if s.l ≤ x ∧ x ≤ s.h ∧ x%12 = s.l%12 ∧ s.h%12 = x%12 then s.h+12 else x

theorem advance_ge (s : Span) (x : ℤ) :
    x ≤ s.advance x ∧ (s.advance x)%12 = x%12 := by
  unfold advance
  split <;> omega

def covered (s : Span) (data : List Span) : Bool :=
  decide (s.h < data.foldl (fun x t => t.advance x) s.l)

private theorem walk {data : List Span} {x z : ℤ}
    (hz : x ≤ z) (hc : z%12 = x%12)
    (lt : z < data.foldl (fun y s => s.advance y) x) : ∃ t ∈ data, Has t z := by
  induction data generalizing x with
  | nil => simp at lt; omega
  | cons t ts ih =>
    simp only [List.foldl_cons] at lt
    by_cases h : t.advance x ≤ z
    · obtain ⟨s,hs,r⟩ := ih h (hc.trans (t.advance_ge x).2.symm) lt
      exact ⟨s,List.mem_cons_of_mem _ hs,r⟩
    · refine ⟨t,List.mem_cons_self,?_⟩
      unfold Has
      unfold advance at h
      split at h <;> omega

theorem hit {s : Span} {data : List Span} (c : s.covered data) {x : ℤ} (h : s.Has x) :
    ∃ t ∈ data, Has t x := by
  simp only [covered,decide_eq_true_eq] at c
  exact walk h.1 h.2.2 (lt_of_le_of_lt h.2.1 c)

def point (x : ℤ) : Span := ⟨x,x⟩

theorem point_hit {x y : ℤ} : (point x).Has y ↔ y=x := by
  simp only [point, Has]
  omega

def inList (ts : List Span) (x : ℤ) : Prop := ∃ t ∈ ts, t.Has x

theorem missList {s : Span} {data : List Span}
    (ok : data.all (fun t => s.misses t)) {x : ℤ} (hs : s.Has x) : ¬ inList data x := by
  rintro ⟨t,ht,h⟩
  exact apart (List.all_eq_true.mp ok t ht) hs h

end Span
end SignedGreedy.Quint
