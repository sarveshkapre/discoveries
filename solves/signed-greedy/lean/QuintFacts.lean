import QuintTable

/-! Logical content of the finite checks. -/
namespace SignedGreedy.Quint

namespace Row
variable {s : Row} {y z : ℤ}

theorem center (h : s.centers.Has y) :
    s.lo ≤ y ∧ y ≤ s.hi ∧ y%12=s.lo%12 := h

theorem endpoint (h : s.centers.Has y) : s.endpoints.Has (y+s.d) := by
  rw [endpoints,Span.shift,add_sub_cancel_right]
  exact h

theorem output (h : s.centers.Has y) : s.outputs.Has (y+s.offset) := by
  rw [outputs,Span.shift,add_sub_cancel_right]
  exact h

theorem project (X i : ℤ) {m : ℤ} (hb : s.base = (7-m)*s.g+m*s.j) :
    dot m (X+y-s.g-s.h-s.j) (X+y-s.g-s.h) (X+y-s.g) (X+y) (X+y+i) =
      X+y+(s.base-6*i) := by
  rw [hb]
  unfold dot
  ring
end Row

namespace Table
variable {T : Table} {s : Row} {y z : ℤ}

structure ValidRow (T : Table) (s : Row) : Prop where
  lo : 3 ≤ s.lo
  ord : s.lo ≤ s.hi
  residue : s.hi%12 = s.lo%12
  d : 0 < s.d
  last : s.hi+s.d ≤ T.last
  g : 0 < s.g
  h : 0 < s.h
  j : 0 < s.j
  base : s.base = (7-T.m)*s.g+T.m*s.j
  parent : s.centers.covered (T.predecessors s)
  extra : s.endpoints.misses (Span.point T.extra)
  apart : T.choices.all (fun t => s.outputs.misses t)
  lower : T.floor ≤ s.outputs.l ∨ (s.outputs.l = T.exception ∧ s.lo=s.hi)
  upper : s.outputs.h ≤ T.last ∨
    ((s.lo=s.hi ∨ s.outputs.h - 12 ≤ T.last) ∧ s.outputs.h ∈ T.beyond)
  reject : T.skips s

theorem row (ok : T.check) (hs : s ∈ T.rows) : ValidRow T s := by
  have h := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 s hs
  simp only [checkRow,outside,remaining,Bool.and_eq_true,decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨l,m,n,d,k,u,v,w,bx⟩,f⟩,e⟩,a⟩,b⟩,c⟩,r⟩
  exact ⟨l,m,n,d,k,u,v,w,bx,f,e,a,b,c,r⟩

structure Ending (T : Table) : Prop where
  start : 3 < T.hole
  stop : T.hole < T.last
  extra : T.extra ≤ T.last
  miss : T.choices.all (fun t => (Span.point T.hole).misses t)
  even : (Span.mk (T.hole+6) T.last).covered T.choices
  odd : (Span.mk (T.hole+12) T.last).covered T.choices
  all : T.beyond.all (fun x => (Span.point x).covered T.outputs)
  final : ∃ r ∈ T.rows, r.hi+r.d=T.last ∧ r.d=2 ∧ r.g=1 ∧ r.h=2

theorem ending (ok : T.check) : Ending T := by
  have h := (Bool.and_eq_true_iff.mp ok).1
  simp only [checkEnd,Bool.and_eq_true,decide_eq_true_eq,List.any_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨⟨s,t,u⟩,m⟩,e⟩,o⟩,a⟩,f⟩
  exact ⟨s,t,u,m,e,o,a,f⟩

theorem pred_of (v : ValidRow T s) (yc : s.centers.Has y) :
    (y=3 ∧ s.g=1 ∧ s.h=1 ∧ s.j=1) ∨
    ∃ r ∈ T.rows, r.d=s.g ∧ r.g=s.h ∧ r.h=s.j ∧ r.centers.Has (y-s.g) := by
  obtain ⟨t,ht,h⟩ := Span.hit v.parent yc
  rcases List.mem_append.mp ht with a|b
  · left
    split at a
    · rename_i e
      simp only [List.mem_singleton] at a
      subst t
      exact ⟨Span.point_hit.mp h,e⟩
    · simp at a
  · obtain ⟨r,hr,rfl⟩ := List.mem_map.mp b
    simp only [List.mem_filter,decide_eq_true_eq] at hr
    rw [Row.endpoints,Span.shift,hr.2.1] at h
    exact .inr ⟨r,hr.1,hr.2.1,hr.2.2.1,hr.2.2.2,h⟩

theorem init_pick (T : Table) (h : 0 ≤ z) (h' : z ≤ 3) : T.picked z := by
  have hs : Span.point z ∈ first := by
    rcases (show z=0 ∨ z=1 ∨ z=2 ∨ z=3 by omega) with rfl|rfl|rfl|rfl <;> simp [first]
  exact ⟨_,List.mem_append_left _ hs,Span.point_hit.mpr rfl⟩

theorem pick (hs : s ∈ T.rows) (yc : s.centers.Has y) : T.picked (y+s.d) :=
  ⟨_,List.mem_append_right _ (List.mem_map_of_mem hs),Row.endpoint yc⟩

theorem issue (hs : s ∈ T.rows) (yc : s.centers.Has y) : T.marked (y+s.offset) :=
  ⟨_,List.mem_map_of_mem hs,Row.output yc⟩

theorem pick_from (pz : T.picked z) : (0 ≤ z ∧ z ≤ 3) ∨
    ∃ r ∈ T.rows, ∃ w, r.centers.Has w ∧ z=w+r.d := by
  obtain ⟨t,ht,h⟩ := pz
  rcases List.mem_append.mp ht with a|b
  · left
    simp only [first,List.mem_cons,List.not_mem_nil,or_false] at a
    rcases a with rfl|rfl|rfl|rfl <;> rw [Span.point_hit] at h <;> omega
  · obtain ⟨r,hr,rfl⟩ := List.mem_map.mp b
    rw [Row.endpoints,Span.shift] at h
    exact .inr ⟨r,hr,_,h,by omega⟩

theorem mark_from (hz : T.marked z) :
    ∃ r ∈ T.rows, ∃ w, r.centers.Has w ∧ z=w+r.offset := by
  obtain ⟨t,ht,h⟩ := hz
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp ht
  rw [Row.outputs,Span.shift] at h
  exact ⟨r,hr,_,h,by omega⟩

theorem exclusion (ok : T.check) (hz : T.marked z) : ¬ T.picked z := by
  obtain ⟨r,hr,w,h,rfl⟩ := mark_from hz
  exact Span.missList (row ok hr).apart (Row.output h)

theorem bottom (v : ValidRow T s) (yc : s.centers.Has y) :
    T.floor ≤ y+s.offset ∨ y+s.offset = T.exception := by
  have h : T.floor ≤ s.lo+s.offset ∨
    (s.lo+s.offset = T.exception ∧ s.lo=s.hi) := v.lower
  have := Row.center yc
  omega

theorem pending (ok : T.check) (hz : T.last < z) :
    T.marked z ↔ z ∈ T.beyond := by
  constructor
  · intro h
    obtain ⟨r,hr,w,hc,rfl⟩ := mark_from h
    have u : r.hi+r.offset ≤ T.last ∨
        ((r.lo=r.hi ∨ r.hi+r.offset-12 ≤ T.last) ∧ r.hi+r.offset ∈ T.beyond) := (row ok hr).upper
    have := Row.center hc
    have := (row ok hr).residue
    have eq : w=r.hi := by omega
    rw [eq] at *
    exact (u.resolve_left (by omega)).2
  · intro h
    exact Span.hit (List.all_eq_true.mp (ending ok).all z h) (Span.point_hit.mpr rfl)

theorem covered_col (e : Ending T) (hl : T.hole < z) (hr : z ≤ T.last)
    (hc : z%6=T.hole%6) : T.picked z := by
  by_cases h : z%12=(T.hole+6)%12
  · apply Span.hit e.even
    simp only [Span.Has]
    omega
  · apply Span.hit e.odd
    simp only [Span.Has]
    omega

end Table
end SignedGreedy.Quint
