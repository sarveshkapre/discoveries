import QuintFacts

/-! Why shorter trials are illegal. A future mark can reject a trial only
if the step issuing it has already ended. -/
namespace SignedGreedy.Quint.Table

variable {T : Table} {s : Row} {y i : ℤ}

def Reason (T : Table) (s : Row) (y i : ℤ) : Prop :=
  s.base-6*i=i ∨
  (s.base-6*i≤0 ∧ T.picked (y+(s.base-6*i))) ∨
  y+i=T.extra ∨
  ∃ r ∈ T.rows, ∃ w, r.centers.Has w ∧ w+r.d ≤ y ∧ w+r.offset = y+i

theorem blocked (yc : s.centers.Has y) (no : T.block s i) : T.Reason s y i := by
  simp only [block,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at no
  rcases no with (h|⟨h,u⟩)|v
  · exact .inl h
  · right;left
    exact ⟨h,Span.hit u (by rw [Span.shift,add_sub_cancel_right];exact yc)⟩
  · right;right
    obtain ⟨t,ht,h⟩ := Span.hit v (x:=y+i) (by rw [Span.shift,add_sub_cancel_right]; exact yc)
    rcases List.mem_cons.mp ht with a|b
    · subst t; exact .inl (Span.point_hit.mp h)
    · obtain ⟨r,hr,rfl⟩ := List.mem_map.mp b
      simp only [List.mem_filter,decide_eq_true_eq] at hr
      rw [Row.outputs,Span.shift] at h
      exact .inr ⟨r,hr.1,_,h,by omega,by omega⟩

theorem along {j : ℤ} (h : T.lane s j) (yc : s.centers.Has y)
    (same : s.lo=s.hi) (hi : j≤i) (lt : i<s.d) (parity : i%2=j%2) :
    T.picked (y+(s.base-6*i)) := by
  have := Row.center yc
  apply Span.hit h
  simp only [Span.Has]
  omega

theorem rejects (v : ValidRow T s) (yc : s.centers.Has y) (hi : 0<i) (lt : i<s.d) :
    T.Reason s y i := by
  have h := v.reject
  unfold skips at h
  split at h
  · have mem : (i-1).toNat ∈ List.range (s.d-1).toNat := List.mem_range.mpr (by omega)
    have r := List.all_eq_true.mp h _ mem
    rw [show ((i-1).toNat : ℤ)+1=i by omega] at r
    exact blocked yc r
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨e,b⟩,f⟩,u⟩,w⟩ := h
    by_cases a : i=1
    · subst i; exact blocked yc f
    right;left
    refine ⟨by omega,?_⟩
    by_cases p : i%2=0
    · exact along u yc e (by omega) lt (by omega)
    · exact along w yc e (by omega) lt (by omega)

end SignedGreedy.Quint.Table
