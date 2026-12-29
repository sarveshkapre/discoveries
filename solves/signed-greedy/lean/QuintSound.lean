import QuintFilters

/-! If the symbolic test succeeds, every specialization passes the finite
table checker, including every unsuccessful intermediate trial. -/
namespace SignedGreedy.Quint.Plan
open Q (const)
variable {T : Plan} {s : Pattern} {n : ℕ}

private theorem lo_eval (p : Pattern) (u : ℕ) :
    p.outputs.lo.val u=(p.val u).outputs.l := by
  have h := congrArg Span.l (p.output_val u)
  exact h

private theorem hi_eval (p : Pattern) (u : ℕ) :
    p.outputs.hi.val u=(p.val u).outputs.h := by
  have h := congrArg Span.h (p.output_val u)
  exact h

theorem outside_val (h : T.outside s) : (T.val n).outside (s.val n) := by
  simp only [outside,Bool.or_eq_true,decide_eq_true_eq] at h
  unfold Table.outside
  apply decide_eq_true
  rcases h with u|⟨u,e⟩
  · have := Q.le_val (n:=n) u
    rw [lo_eval] at this
    exact .inl this
  · right
    rw [← lo_eval,u]
    exact ⟨rfl,congrArg (fun x => Q.val x n) e⟩

theorem remaining_val (h : T.remaining s) : (T.val n).remaining (s.val n) := by
  simp only [remaining,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
  unfold Table.remaining
  apply decide_eq_true
  rw [← hi_eval]
  rcases h with u|⟨u,e⟩
  · exact .inl (Q.le_val u)
  right
  refine ⟨?_,List.mem_map_of_mem e⟩
  rcases u with d|d
  · exact .inl (congrArg (fun x => Q.val x n) d)
  have := Q.le_val (n:=n) d
  rw [Q.sub_val,Q.fixed] at this
  exact .inr this

theorem row_val (h : T.checkRow s) : (T.val n).checkRow (s.val n) := by
  simp only [checkRow,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨l,ord⟩,z⟩,d⟩,b⟩,g⟩,h⟩,j⟩,r⟩,c⟩,e⟩,m⟩,o⟩,f⟩,i⟩ := h
  have cl := Lane.lift_cover c (parent_sub T s n)
  rw [Pattern.center_val] at cl
  have ep := Lane.sep (n:=n) e
  rw [Pattern.endpoint_val,Lane.point_val] at ep
  have all := Lane.apart_all (n:=n) m
  rw [choices_val,Pattern.output_val] at all
  simp only [Table.checkRow,Bool.and_eq_true,decide_eq_true_eq]
  refine ⟨⟨⟨⟨⟨⟨⟨?_,Q.le_val ord,Q.same_val z,?_,?_,?_,?_,?_,Pattern.base_val r n⟩,
    cl⟩,ep⟩,all⟩,outside_val o⟩,remaining_val f⟩,skips_val i⟩
  · simpa only [Q.fixed,Pattern.val] using Q.le_val (n:=n) l
  · simpa only [Q.fixed,Pattern.val] using Q.lt_val (n:=n) d
  · simpa only [Q.add_val,Pattern.val,val] using Q.le_val (n:=n) b
  · simpa only [Q.fixed,Pattern.val] using Q.lt_val (n:=n) g
  · simpa only [Q.fixed,Pattern.val] using Q.lt_val (n:=n) h
  · simpa only [Q.fixed,Pattern.val] using Q.lt_val (n:=n) j

theorem end_val (h : T.checkEnd) : (T.val n).checkEnd := by
  simp only [checkEnd,Bool.and_eq_true,List.any_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨l,h⟩,b⟩,m⟩,u⟩,v⟩,f⟩,t,ht,q,d,g,e⟩ := h
  have miss := Lane.apart_all (n:=n) m
  rw [choices_val,Lane.point_val] at miss
  have up := Lane.cover (n:=n) u
  have vp := Lane.cover (n:=n) v
  simp only [choices_val,Lane.val,Q.add_val,Q.fixed] at up vp
  simp only [Table.checkEnd,Bool.and_eq_true,List.any_eq_true,decide_eq_true_eq]
  refine ⟨⟨⟨⟨⟨⟨?_,Q.lt_val h,Q.le_val b⟩,miss⟩,up⟩,vp⟩,?_⟩,t.val n,List.mem_map_of_mem ht,?_⟩
  · simpa only [Q.fixed,val] using Q.lt_val (n:=n) l
  · apply List.all_eq_true.mpr
    intro y hy
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hy
    have := Lane.cover (n:=n) (List.all_eq_true.mp f z hz)
    rw [outputs_val,Lane.point_val] at this
    exact this
  · have eq := congrArg (fun x => Q.val x n) q
    simp only [Q.add_val] at eq
    simpa [Pattern.val,d,g,e,val] using eq

theorem sound (h : T.check) (k : ℕ) : (T.val k).check := by
  simp only [check,Bool.and_eq_true] at h
  refine Bool.and_eq_true_iff.mpr ⟨end_val h.1,List.all_eq_true.mpr ?_⟩
  intro r hr
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hr
  exact row_val (List.all_eq_true.mp h.2 _ hp)

end SignedGreedy.Quint.Plan
