import QuintPoly

/-! A certified cover remains a cover when other intervals are inserted
in the list. This permits conservative filters for prior marks. -/
namespace SignedGreedy.Quint
namespace Lane
variable {n : ℕ}

def list (ts : List Lane) (n : ℕ) := ts.map (fun t => t.val n)

private theorem forward_list {x : Q} {y : ℤ} (ts : List Lane)
    (l : x.val n≤y) (c : x.val n%12=y%12) :
    (ts.foldl (fun a s => s.step a) x).val n ≤
      (list ts n).foldl (fun a s => s.advance a) y := by
  induction ts generalizing x y with
  | nil => exact l
  | cons s ts ih =>
    have f := forward s l c
    exact ih f.1 f.2

private theorem scalar (u : Span) {x y : ℤ} (l : x ≤ y) (c : x%12=y%12) :
    u.advance x ≤ u.advance y ∧ u.advance x%12=u.advance y%12 := by
  have := u.advance_ge x
  have := u.advance_ge y
  refine ⟨?_,by omega⟩
  unfold Span.advance
  split_ifs <;> omega

private theorem insert {xs ys : List Span} (h : xs.Sublist ys) {x y : ℤ}
    (l : x≤y) (c : x%12=y%12) :
    xs.foldl (fun a s => s.advance a) x ≤ ys.foldl (fun a s => s.advance a) y := by
  induction h generalizing x y with
  | slnil => exact l
  | cons s _ ih =>
    have := s.advance_ge y
    exact ih (y:=s.advance y) (by omega) (by omega)
  | cons_cons s _ ih =>
    have := scalar s l c
    exact ih this.1 this.2

theorem lift_cover {ts : List Lane} {s : Lane} {us : List Span}
    (h : s.covers ts) (sub : (list ts n).Sublist us) : (s.val n).covered us := by
  unfold covers at h
  unfold Span.covered
  apply decide_eq_true
  have l := forward_list (n:=n) (x:=s.lo) ts le_rfl rfl
  exact lt_of_lt_of_le (Q.lt_val h) (l.trans (insert sub le_rfl rfl))

theorem cover {ts : List Lane} {s : Lane} (h : s.covers ts) :
    (s.val n).covered (list ts n) :=
  lift_cover h (List.Sublist.refl _)

theorem apart_all {s : Lane} {ts : List Lane}
    (h : ts.all (fun t => s.separate t)) :
    (list ts n).all (fun t => (s.val n).misses t) := by
  apply List.all_eq_true.mpr
  intro t ht
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp ht
  exact sep (List.all_eq_true.mp h v hv)

def disjoint : List Lane → Bool
  | [] => true
  | s::ts => ts.all (fun t => s.separate t) && disjoint ts

theorem distinct {ts : List Lane} (h : disjoint ts) : Span.disjoint (list ts n) := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    simp only [disjoint,Bool.and_eq_true] at h
    exact Bool.and_eq_true_iff.mpr ⟨apart_all h.1,ih h.2⟩

end Lane

theorem subset_filter {α β : Type} (xs : List α) (f : α → β) (p : α → Bool)
    (q : β → Bool) (ok : ∀ a, p a → q (f a)) :
    ((xs.filter p).map f).Sublist ((xs.map f).filter q) := by
  induction xs with
  | nil => exact .refl _
  | cons s ts ih =>
    by_cases h : p s
    · simp only [List.filter_cons,List.map_cons,h,ok s h,ite_true]
      exact ih.cons_cons _
    · simp only [List.filter_cons,List.map_cons,if_neg h]
      split
      · exact ih.cons _
      · exact ih
end SignedGreedy.Quint
