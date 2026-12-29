import QuintSymbol

/-! The intervals selected by a polynomial test are available at each
parameter. Extra equalities at isolated parameters do no harm. -/
namespace SignedGreedy.Quint.Plan
open Q (const)
variable {T : Plan} {s : Pattern} {n : ℕ}

theorem choices_val (T : Plan) (k : ℕ) :
    Lane.list T.choices k=(T.val k).choices := by
  simp only [choices,Table.choices,Lane.list,List.map_append,List.map_map,val,
    Function.comp_def,Pattern.endpoint_val]
  simp [first, Table.first]

theorem outputs_val (T : Plan) (k : ℕ) :
    Lane.list T.outputs k=(T.val k).outputs := by
  simp only [outputs,Table.outputs,Lane.list,List.map_map,val,
    Function.comp_def,Pattern.output_val]

theorem parent_sub (T : Plan) (s : Pattern) (k : ℕ) :
    (Lane.list (T.parents s) k).Sublist ((T.val k).predecessors (s.val k)) := by
  unfold Lane.list parents Table.predecessors
  rw [List.map_append]
  apply List.Sublist.append
  · split
    · rename_i h
      simp only [Pattern.val,h.1,h.2.1,h.2.2,Q.fixed,and_self,ite_true,List.map_cons,List.map_nil,Lane.point_val]
      exact List.Sublist.refl _
    · exact List.nil_sublist _
  · have h := subset_filter T.rows (fun r => r.val k)
      (fun r => decide (r.d=s.g ∧ r.g=s.h ∧ r.h=s.j))
      (fun r => decide (r.d=(s.val k).g ∧ r.g=(s.val k).h ∧ r.h=(s.val k).j)) (by
        intro r t
        simp only [decide_eq_true_eq] at t
        simp only [Pattern.val,t.1,t.2.1,t.2.2,and_self,decide_true])
    have h' := h.map Row.endpoints
    simp only [List.map_map,Function.comp_def] at h'
    simp only [List.map_map,Function.comp_def,Pattern.endpoint_val]
    exact h'

theorem old_sub (T : Plan) (i : ℤ) (k : ℕ) :
    (Lane.list (T.old i) k).Sublist ((T.val k).old i) := by
  unfold Lane.list old Table.old
  rw [List.map_cons,Lane.point_val]
  apply List.Sublist.cons_cons
  have h := subset_filter T.rows (fun r => r.val k)
      (fun r => (r.d.plus (const i)).le r.offset)
      (fun r => decide (r.d+i≤r.offset)) (by
        intro r t
        have := Q.le_val (n:=k) t
        rw [Q.add_val,Q.fixed,Pattern.offset_val] at this
        exact decide_eq_true this)
  have h' := h.map Row.outputs
  simp only [List.map_map,Function.comp_def] at h'
  simp only [List.map_map,Function.comp_def,Pattern.output_val]
  exact h'

theorem block_val {i : ℤ} (h : T.block s i) :
    (T.val n).block (s.val n) i := by
  simp only [block,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
  simp only [Table.block,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq]
  rcases h with (h|⟨h,c⟩)|h
  · have := congrArg (fun p => Q.val p n) h
    simp only [Q.sub_val,Q.fixed] at this
    exact .inl (.inl this)
  · have b := Q.le_val (n:=n) h
    have l := Lane.cover (n:=n) c
    simp only [Q.sub_val,Q.fixed,Lane.move_val,Pattern.center_val,choices_val] at l b
    exact .inl (.inr ⟨b,l⟩)
  · have l := Lane.lift_cover h (old_sub T i n)
    rw [Lane.move_val,Pattern.center_val,Q.fixed] at l
    exact .inr l

theorem lane_val {i : ℤ} (h : T.lane s i) :
    (T.val n).lane (s.val n) i := by
  simp only [lane,Bool.and_eq_true,decide_eq_true_eq] at h
  have e := Q.half_val (n:=n) (p:=s.d.sub (const (1+i))) h.1
  have c := Lane.cover (n:=n) h.2
  simp only [choices_val,Lane.val,Q.sub_val,Q.add_val,Q.fixed,Q.scale_val,e] at c
  rw [mul_comm _ (12:ℤ),← sub_sub (s.d.val n) 1 i] at c
  exact c

theorem skips_val (h : T.skips s) : (T.val n).skips (s.val n) := by
  unfold skips at h
  unfold Table.skips
  split at h
  · rename_i b
    simp only [Bool.and_eq_true,decide_eq_true_eq] at h
    have eq : (s.val n).d=s.d.a := by
      change s.d.val n=_
      have := congrArg (fun p => Q.val p n) h.1
      exact this.trans (Q.fixed _ _)
    rw [if_pos (by omega : (s.val n).d ≤ 6),eq]
    exact List.all_eq_true.mpr (fun i hi => block_val (List.all_eq_true.mp h.2 i hi))
  · simp only [Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨lt,eq⟩,b⟩,x⟩,y⟩,z⟩ := h
    have a : 6 < (s.val n).d := by simpa [Pattern.val] using Q.lt_val (n:=n) lt
    rw [if_neg (not_le.mpr a)]
    simp only [Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨⟨⟨⟨congrArg (fun p => Q.val p n) eq,by simpa [Pattern.val] using Q.le_val (n:=n) b⟩,
      block_val x⟩,lane_val y⟩,lane_val z⟩

end SignedGreedy.Quint.Plan
