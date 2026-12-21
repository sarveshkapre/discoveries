import StateSpace
namespace InitialPermutable.Swap

variable {h k l : ℕ}

theorem beyond (g : Diagram h k) (r j : ℕ) (hr : h ≤ r) : g.val r j = 0 :=
  not_not.mp fun hn => (Nat.not_lt.mpr hr) (g.property.1 _ _ hn).1

theorem match_at (a : Diagram h k) (b : Diagram h l) (he : right a = left b)
    (r : ℕ) : a.val r (2^r*k) = b.val r 0 := by
  by_cases hr : r < h
  · exact (packed h).mp he r hr
  · rw [beyond a _ _ (by omega), beyond b _ _ (by omega)]

def unionGrid (a : Diagram h k) (b : Diagram h l) : Grid := fun r j =>
  if j ≤ 2^r*k then a.val r j else b.val r (j-2^r*k)

theorem from_right (a : Diagram h k) (b : Diagram h l) (he : right a = left b)
    (r j : ℕ) : unionGrid a b r (2^r*k+j) = b.val r j := by
  rw [unionGrid]
  by_cases hz : j = 0
  · subst j
    simp [match_at a b he]
  rw [if_neg (by omega), Nat.add_sub_cancel_left]

def paste (a : Diagram h k) (b : Diagram h l) (he : right a = left b) : Diagram h (k+l) := by
  refine ⟨clip h (k+l) (unionGrid a b), clipped _ _ ?_⟩
  intro r t j _ _ hn
  by_cases hl : j < 2^r*k
  · have hs : 2^t*(2*j+1) ≤ 2^(r+t+1)*k := by
      rw [show 2^(r+t+1)*k = 2^t*(2*(2^r*k)) by rw [pow_succ, pow_add]; ring]
      exact Nat.mul_le_mul_left _ (by omega)
    rw [unionGrid, if_pos hs] at hn
    rw [unionGrid, if_pos hl.le, unionGrid, if_pos (show j+1 ≤ 2^r*k by omega)]
    exact a.property.2 r t j hn
  · obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt hl)
    rw [← shift, from_right a b he] at hn
    rw [from_right a b he, Nat.add_assoc, from_right a b he]
    exact b.property.2 r t u hn

theorem paste_pair (a : Diagram h k) (b : Diagram h l) (he : right a = left b) :
    (sliceD 0 k (paste a b he),sliceD k l (paste a b he)) = (a,b) := by
  congr 1
  · apply grid_ext
    intro r j hr hj
    rw [slice_at _ _ _ _ _ hr hj,mul_zero,zero_add]
    have hh : j ≤ 2^r*(k+l) := by rw [Nat.mul_add]; omega
    change clip _ _ (unionGrid a b) r j = _
    rw [clip, if_pos ⟨hr,hh⟩,unionGrid,if_pos hj]
  · apply grid_ext
    intro r j hr hj
    rw [slice_at _ _ _ _ _ hr hj]
    have hh : 2^r*k+j ≤ 2^r*(k+l) := by rw [Nat.mul_add]; omega
    change clip _ _ (unionGrid a b) r _ = _
    rw [clip, if_pos ⟨hr,hh⟩,from_right a b he]

theorem left_slice (g : Diagram h (k+l)) : left (sliceD 0 k g) = left g := by
  apply (packed h).mpr
  intro i hi
  simp [slice_at 0 k g i 0 hi (Nat.zero_le _)]

theorem right_slice (g : Diagram h (k+l)) : right (sliceD k l g) = right g := by
  apply (packed h).mpr
  intro i hi
  simp only [slice_at k l g i _ hi le_rfl, Nat.mul_add]

theorem matching (g : Diagram h (k+l)) : right (sliceD 0 k g) = left (sliceD k l g) := by
  apply (packed h).mpr
  intro i hi
  simp only [slice_at 0 k g i _ hi le_rfl, slice_at k l g i 0 hi (Nat.zero_le _),
    mul_zero, zero_add, add_zero]

theorem split_sum (F : Diagram h k → Diagram h l → ℕ) :
    (∑ g : Diagram h (k+l), F (sliceD 0 k g) (sliceD k l g)) =
    ∑ a, ∑ b, if right a = left b then F a b else 0 := by
  let f (p : Diagram h k × Diagram h l) := if right p.1 = left p.2 then F p.1 p.2 else 0
  refine Eq.trans ?_ (Fintype.sum_prod_type f)
  apply Fintype.sum_of_injective _ split_inj
  · rintro ⟨a,b⟩ hab
    exact if_neg fun he => hab ⟨paste a b he,paste_pair a b he⟩
  · intro g
    exact (if_pos (matching g)).symm
end InitialPermutable.Swap
