import Rows
namespace SignedGreedy.Dyadic

variable {d x y z n : ℕ} {w v : List ℕ} {f : ℕ → ℕ → Prop}

theorem emitSkip : emits skip w z ↔ Hole w z := by
  induction w generalizing z with
  | nil => simp [emits,Hole]
  | cons a w ih =>
    simp only [emits, skip, ih, Hole, List.sum_cons, graphHead]
    constructor
    · rintro (⟨h,h'⟩|⟨y,⟨hy,hn⟩,rfl⟩)
      · refine ⟨by omega, ?_⟩
        rintro ⟨d,(⟨_,_⟩|⟨i,_,_⟩)⟩ <;> omega
      · refine ⟨by omega, ?_⟩
        rintro ⟨d,(⟨hz,_⟩|⟨i,hi,hz⟩)⟩
        · cases w with
          | nil => simp at hy
          | cons b w =>
            exact hn ⟨b, graphHead.mpr (.inl ⟨by omega,rfl⟩)⟩
        · exact hn ⟨d,by rwa [show y=i by omega]⟩
    · rintro ⟨h,hn⟩
      have hz : z ≠ 0 := fun he => hn ⟨a,.inl ⟨he,rfl⟩⟩
      by_cases hh : z < a
      · exact .inl ⟨by omega,hh⟩
      · refine .inr ⟨z-a,⟨by omega,?_⟩,by omega⟩
        rintro ⟨d,hd⟩
        exact hn ⟨d,.inr ⟨_,hd,by omega⟩⟩

theorem emitJoin : emits f (w ++ v) z ↔ emits f w z ∨ ∃ y, emits f v y ∧ z = w.sum+y := by
  induction w generalizing z with
  | nil => simp [emits]
  | cons a w ih =>
    simp only [List.cons_append, emits, ih, List.sum_cons]
    constructor
    · rintro (h|⟨y,(h|⟨i,h,rfl⟩),rfl⟩)
      · exact .inl (.inl h)
      · exact .inl (.inr ⟨_,h,rfl⟩)
      · exact .inr ⟨_,h,by omega⟩
    · rintro ((h|⟨i,h,rfl⟩)|⟨i,h,rfl⟩)
      · exact .inl h
      · exact .inr ⟨_,.inl h,rfl⟩
      · exact .inr ⟨w.sum+i,.inr ⟨i,h,rfl⟩,by omega⟩

theorem emitCopies : emits f (copies w n) z ↔ ∃ i < n, ∃ y, emits f w y ∧ z = i*w.sum+y := by
  induction n with
  | zero => simp [copies, emits]
  | succ n ih =>
    rw [copies,emitJoin,ih,sumCopies]
    constructor
    · rintro (⟨i,hi,h⟩|h)
      · exact ⟨i,by omega,h⟩
      · exact ⟨n,by omega,h⟩
    · rintro ⟨i,hi,h⟩
      by_cases he : i=n
      · subst i; exact .inr h
      · exact .inl ⟨i,by omega,h⟩
end SignedGreedy.Dyadic
