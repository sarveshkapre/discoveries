import RadiiBounds
import TwoSteps
namespace Ternary.Quad.Radii
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000

variable {P : Plan} {J : Type} [Fintype J] {p q : Point J} {u : Rows J}
variable {k d : ℕ} {b h : ℚ}

theorem rows_24 (hJ : Fintype.card J = 3*k+1) (u : Rows J) :
    ∃ w, ∀ i : ℕ, 0 < i → (i ≤ 2 ∨ 24 ≤ i) → ∀ c,
      |(countAt u w i c : ℚ) - avg J| < (i : ℚ) := by
  obtain ⟨p,hs,hb⟩ := Warm.reduced u
  obtain ⟨q,hf⟩ := runTwo u hs.valid hb
  have hv : stat (loss q) q ≤ 203/10 := by
    rcases hf.size with sz|sz
    · have h := total_expense hf.valid sz
      norm_num at h
      linarith
    · exact sz
  have hc : avg J = center k := by
    unfold avg center
    rw [hJ]
    push_cast
    ring
  have hex : ∀ i : ℕ, 0 < i → i ≤ 2 → ∀ c, massAt u q i c = center k := by
    intro i hi ht c
    rw [hf.first i hi ht c,hs.exactRows i hi (by omega) c,hc]
  obtain ⟨w,hw,ha,h1⟩ := prefix_two J k u q hf.valid hex (loss q)
  refine ⟨w,?_⟩
  intro i hi h' c
  rcases h' with hl|hl
  · rw [←count_id,hc]
    exact h1 i hi hl c
  by_cases far : 3380 ≤ i
  · exact safe u hs hb w (hw.trans hf.refines) hJ i far c
  have hd : |massAt u q i c - avg J| ≤ (i:ℚ)-20 := by
    by_cases small : i ≤ 400
    · simpa [twoPlan] using near_bound hs hf i hl small c
    · simpa [twoPlan] using far_bound hs hf i (not_le.mp small) (by omega) c
  exact shift_word hJ hf.valid w i c 20 hd (by linarith)

#print axioms rows_24

theorem tokushige_except (k : ℕ) (u : Fin (3*k+1) → Fin (3*k+1) → Color) :
    ∃ w, ∀ j : Fin (3*k+1), j.val < 2 ∨ 23 ≤ j.val → g (u j) w < (j.val : ℚ) + 1 := by
  let a : Rows (Fin (3*k+1)) := fun i =>
    if h : i-1 < 3*k+1 then u ⟨i-1,h⟩ else fun _ => 0
  obtain ⟨w,hw⟩ := rows_24 (k := k) (Fintype.card_fin _) a
  refine ⟨w,fun j hj => ?_⟩
  have e := (all_shifts a w (j.val+1) _).mpr (hw (j.val+1) (by omega) (by omega))
  have h : a (j.val+1) = u j := by simp [a]; intro; omega
  rw [h] at e
  push_cast at e
  exact e

/-- Inserting 21 rows after row two gives a uniform additive bound for the whole list. -/
theorem tokushige_slack (k : ℕ) (u : Fin (3*k+1) → Fin (3*k+1) → Color) :
    ∃ w, ∀ j : Fin (3*k+1),
      g (u j) w < (j.val : ℚ) + 1 + (if j.val < 2 then 0 else 21) := by
  let a : Rows (Fin (3*k+1)) := fun i =>
    if h : (if i ≤ 2 then i-1 else i-22) < 3*k+1 then
      u ⟨if i ≤ 2 then i-1 else i-22,h⟩ else fun _ => 0
  obtain ⟨w,hw⟩ := rows_24 (k := k) (Fintype.card_fin _) a
  refine ⟨w,fun j => ?_⟩
  let i := j.val+1+(if j.val < 2 then 0 else 21)
  have h : (if i ≤ 2 then i-1 else i-22) = j.val := by unfold i; split_ifs <;> omega
  have hu : a i = u j := by simp [a,h]; intro; omega
  have e := (all_shifts a w i _).mpr (hw i (by unfold i; omega)
    (by unfold i; split_ifs <;> omega))
  rw [hu] at e
  unfold i at e
  split_ifs at * <;> push_cast at e <;> simpa using e

#print axioms tokushige_except
#print axioms tokushige_slack
end
end Ternary.Quad.Radii
