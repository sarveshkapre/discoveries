import SeventhOrder

namespace Seventh

theorem first_steps {h : ℕ} (hpos : 1 ≤ h) (hh : h < 276) :
    ordered (descent h) (term h) (term (h+1)) := by
  obtain ⟨n, rfl⟩ : ∃ n, h = n+1 := ⟨h-1, by omega⟩
  have a := List.all_eq_true.mp earlyTable n (List.mem_range.mpr (by omega))
  unfold ordered
  simp only [earlyTest] at a
  split <;> rename_i hc <;> simpa [hc] using a

theorem ray_steps {r : ℕ} (hr : r < 300) (n : ℕ) :
    ordered (high r) ((left r).value n) ((right r).value n) := by
  have a := List.all_eq_true.mp rayTable r (List.mem_range.mpr hr)
  unfold ordered
  simp only [rayTest] at a
  split
  · rename_i hc
    exact below_sound (by simpa [hc] using a) n
  · rename_i hc
    exact below_sound (by simpa [hc] using a) n

theorem tail_steps {h : ℕ} (hh : 276 ≤ h) :
    ordered (high h) (term h) (term (h+1)) := by
  let r := h % 300
  have hr : r < 300 := Nat.mod_lt _ (by decide)
  have a : high h = high r := by
    have e : r % 30 = h % 30 := by
      exact Nat.mod_mod_of_dvd h (by decide : 30 ∣ 300)
    simp only [high, e]
  have e : (h+1) % 300 = (r+1) % 300 := by omega
  have hp : ¬ h < 92 := by omega
  have hq : ¬ h+1 < 92 := by omega
  simp only [term, hp, hq, if_false, raw, a, e]
  change ordered (high r) ((row r).value (h / 300 : ℕ))
    ((row ((r + 1) % 300)).value ((h+1) / 300 : ℕ))
  by_cases small : r < 276
  · have v := ray_steps hr (h/300-1)
    have u : (↑(h/300-1 : ℕ) : ℤ) + 1 = ↑(h/300 : ℕ) := by omega
    have w : (h+1)/300 = h/300 := by omega
    simpa only [left, right, small, if_true, true_or, Row.advance_value, u, w] using v
  · have v := ray_steps hr (h/300)
    by_cases last : r = 299
    · have w : (↑((h+1)/300 : ℕ) : ℤ) = ↑(h/300 : ℕ) + 1 := by omega
      rw [w]
      simpa only [left, right, (show ¬ (299 : ℕ) < 276 by decide), if_false, last, or_true, if_true,
        Row.advance_value] using v
    · have w : (h+1)/300 = h/300 := by omega
      rw [w]
      simpa only [left, right, small, last, if_false, or_self] using v

/-- The exact sign at every positive index of the corrected table. -/
theorem every_step (h : ℕ) (hpos : 1 ≤ h) :
    ordered (descent h) (term h) (term (h+1)) := by
  by_cases he : h < 276
  · exact first_steps hpos he
  · simpa only [descent, he, if_false] using tail_steps (h := h) (by omega)

theorem decreases_iff (h : ℕ) (hpos : 1 ≤ h) :
    term (h+1) < term h ↔ descent h = true := by
  have a := every_step h hpos
  unfold ordered at a
  split at a
  · exact iff_of_true a (by assumption)
  · exact iff_of_false (not_lt.mpr (le_of_lt a)) (by assumption)

theorem no_earlier (h : ℕ) (hpos : 1 ≤ h) (bound : h < 245) :
    term h < term (h+1) := by
  have a := first_steps hpos (by omega)
  have h0 : descent h = false := by
    simp [descent, show h < 276 from by omega]
    omega
  simpa [ordered, h0] using a

theorem first_decrease : term 246 < term 245 := by
  exact (decreases_iff 245 (by decide)).mpr (by decide)

theorem ray_start_is_sharp (m : ℕ)
    (hor : ∀ h : ℕ, m ≤ h → (term (h+1) < term h ↔ high h = true)) :
    276 ≤ m := by
  by_contra! a
  obtain ⟨_, _, _, _, hstep, hhigh⟩ := boundary
  exact (not_lt.mpr hstep.le) ((hor 275 (by omega)).mpr hhigh)

#print axioms Seventh.every_step
#print axioms Seventh.decreases_iff
#print axioms Seventh.no_earlier
#print axioms Seventh.first_decrease
#print axioms Seventh.ray_start_is_sharp

end Seventh
